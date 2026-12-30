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
lean_object* l_Lean_InternalExceptionId_getName(lean_object*);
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
lean_object* l_Lean_Linter_EnvLinter_formatLinterResults(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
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
lean_object* l_Lean_SearchPath_findWithExt(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
double lean_float_of_nat(lean_object*);
lean_object* l_Lean_Linter_EnvLinter_lintCore(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Linter_EnvLinter_getEnvLinters(lean_object*, lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
extern lean_object* l_Lean_maxRecDepth;
lean_object* l_Lean_Linter_EnvLinter_getDeclsInPackage___redArg(lean_object*, lean_object*);
extern lean_object* l_Lean_inheritedTraceOptions;
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_Kernel_enableDiag(lean_object*, uint8_t);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
uint8_t l_Lean_Kernel_isDiagnosticsEnabled(lean_object*);
uint16_t lean_uint16_land(uint16_t, uint16_t);
uint8_t lean_uint16_dec_eq(uint16_t, uint16_t);
uint8_t l_Lean_Linter_isLinterEnabledByOptions(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_Linter_CodeQuality_getPackageChecks(lean_object*, lean_object*);
lean_object* l_Lean_Linter_CodeQuality_runPackageChecks(lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Doc_DeferredCheck_run(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_getVersoModuleDoc_x3f(lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Linter_getAllCodeQualityEntries(lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_SerialMessage_toString(lean_object*, uint8_t);
lean_object* l_Lean_Linter_getAllLints(lean_object*);
lean_object* lean_enable_initializer_execution();
lean_object* l_Lean_findOLean(lean_object*);
lean_object* l_Lean_readModuleData(lean_object*);
lean_object* lean_compacted_region_free(lean_object*);
lean_object* l_Lean_importModules(lean_object*, lean_object*, uint32_t, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, uint8_t);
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
lean_object* l_IO_FS_writeFile(lean_object*, lean_object*);
lean_object* l_IO_FS_readFile(lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
lean_object* l_String_Slice_subslice_x21(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Linter_CodeQuality_instToJsonEntry_toJson(lean_object*);
lean_object* lean_array_uset_exclusive_no_dec(lean_object*, size_t, lean_object*);
lean_object* l_Lean_getSrcSearchPath();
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
LEAN_EXPORT lean_object* l_IO_eprint___at___00IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17_spec__27(lean_object*);
LEAN_EXPORT lean_object* l_IO_eprint___at___00IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17_spec__27___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17(lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__6(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_print___at___00IO_println___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__13_spec__22(lean_object*);
LEAN_EXPORT lean_object* l_IO_print___at___00IO_println___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__13_spec__22___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_println___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__13(lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__12(lean_object*, size_t, size_t, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18(lean_object*, size_t, size_t, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles___closed__0;
static lean_once_cell_t l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles___closed__1;
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles(lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_findDeclarationRangesCore_x3f___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findDeclarationRangesCore_x3f___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isRec___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isRec___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isRec___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isRec___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findDeclarationRangesCore_x3f___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___lam__0(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4(uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___redArg(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__9_spec__9___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__9_spec__9___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__9_spec__9___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__9_spec__9(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__9_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__9(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__4(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__8(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 57, .m_capacity = 57, .m_length = 56, .m_data = "warning: could not determine the command position of a `"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__2___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__2___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "` text-linter warning in `"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__2___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__2___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "`; skipping its exception"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__2___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__2___closed__2_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__2(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "` to record its text-linter exceptions"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__7___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__7___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__7(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__5(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "-- Text linter diagnostics in "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__6___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__6___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__6___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ":"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__6___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__6___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__6(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__4_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters___closed__0 = (const lean_object*)&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___lam__0(uint8_t, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg___closed__0 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg___closed__1;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg___closed__2;
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "warning: no declaration range for `"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__1___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__3(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__4(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__10(uint8_t, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__6___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__7(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__8___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__9(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks_spec__1___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_run_unsafe__1();
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_run_unsafe__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_run_unsafe__4(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_run_unsafe__4___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Options_set___at___00Lake_BuiltinLint_run_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Options_set___at___00Lake_BuiltinLint_run_spec__0___closed__0 = (const lean_object*)&l_Lean_Options_set___at___00Lake_BuiltinLint_run_spec__0___closed__0_value;
static const lean_ctor_object l_Lean_Options_set___at___00Lake_BuiltinLint_run_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Options_set___at___00Lake_BuiltinLint_run_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Options_set___at___00Lake_BuiltinLint_run_spec__0___closed__1 = (const lean_object*)&l_Lean_Options_set___at___00Lake_BuiltinLint_run_spec__0___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lake_BuiltinLint_run_spec__0(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lake_BuiltinLint_run_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_println___at___00Lake_BuiltinLint_run_spec__4(lean_object*);
LEAN_EXPORT lean_object* l_IO_println___at___00Lake_BuiltinLint_run_spec__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_BuiltinLint_run_spec__5(lean_object*, size_t, size_t, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_BuiltinLint_run_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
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
LEAN_EXPORT lean_object* l_Lake_BuiltinLint_run(lean_object*);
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
LEAN_EXPORT lean_object* l_IO_eprint___at___00IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17_spec__27(lean_object* v_s_535_){
_start:
{
lean_object* v___x_537_; lean_object* v_putStr_538_; lean_object* v___x_539_; 
v___x_537_ = lean_get_stderr();
v_putStr_538_ = lean_ctor_get(v___x_537_, 4);
lean_inc_ref(v_putStr_538_);
lean_dec_ref(v___x_537_);
v___x_539_ = lean_apply_2(v_putStr_538_, v_s_535_, lean_box(0));
return v___x_539_;
}
}
LEAN_EXPORT lean_object* l_IO_eprint___at___00IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17_spec__27___boxed(lean_object* v_s_540_, lean_object* v_a_541_){
_start:
{
lean_object* v_res_542_; 
v_res_542_ = l_IO_eprint___at___00IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17_spec__27(v_s_540_);
return v_res_542_;
}
}
LEAN_EXPORT lean_object* l_IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17(lean_object* v_s_543_){
_start:
{
uint32_t v___x_545_; lean_object* v___x_546_; lean_object* v___x_547_; 
v___x_545_ = 10;
v___x_546_ = lean_string_push(v_s_543_, v___x_545_);
v___x_547_ = l_IO_eprint___at___00IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17_spec__27(v___x_546_);
return v___x_547_;
}
}
LEAN_EXPORT lean_object* l_IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17___boxed(lean_object* v_s_548_, lean_object* v_a_549_){
_start:
{
lean_object* v_res_550_; 
v_res_550_ = l_IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17(v_s_548_);
return v_res_550_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___lam__0(lean_object* v_a_551_, lean_object* v_b_552_){
_start:
{
lean_object* v_fst_553_; lean_object* v_fst_554_; uint8_t v___x_555_; 
v_fst_553_ = lean_ctor_get(v_b_552_, 0);
v_fst_554_ = lean_ctor_get(v_a_551_, 0);
v___x_555_ = lean_nat_dec_lt(v_fst_553_, v_fst_554_);
return v___x_555_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___lam__0___boxed(lean_object* v_a_556_, lean_object* v_b_557_){
_start:
{
uint8_t v_res_558_; lean_object* v_r_559_; 
v_res_558_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___lam__0(v_a_556_, v_b_557_);
lean_dec_ref(v_b_557_);
lean_dec_ref(v_a_556_);
v_r_559_ = lean_box(v_res_558_);
return v_r_559_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14___redArg___lam__0(lean_object* v_a_560_, lean_object* v_b_561_){
_start:
{
lean_object* v_fst_562_; lean_object* v_fst_563_; uint8_t v___x_564_; 
v_fst_562_ = lean_ctor_get(v_b_561_, 0);
v_fst_563_ = lean_ctor_get(v_a_560_, 0);
v___x_564_ = lean_nat_dec_lt(v_fst_562_, v_fst_563_);
return v___x_564_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14___redArg___lam__0___boxed(lean_object* v_a_565_, lean_object* v_b_566_){
_start:
{
uint8_t v_res_567_; lean_object* v_r_568_; 
v_res_567_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14___redArg___lam__0(v_a_565_, v_b_566_);
lean_dec_ref(v_b_566_);
lean_dec_ref(v_a_565_);
v_r_568_ = lean_box(v_res_567_);
return v_r_568_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14___redArg(lean_object* v_as_569_, size_t v_lo_570_, size_t v_hi_571_, size_t v_i_572_, size_t v_k_573_){
_start:
{
uint8_t v___x_574_; 
v___x_574_ = lean_usize_dec_lt(v_k_573_, v_hi_571_);
if (v___x_574_ == 0)
{
uint8_t v___x_575_; 
v___x_575_ = lean_usize_dec_eq(v_lo_570_, v_hi_571_);
if (v___x_575_ == 0)
{
lean_object* v_as_576_; uint8_t v___x_577_; 
v_as_576_ = lean_array_uswap(v_as_569_, v_i_572_, v_hi_571_);
v___x_577_ = lean_usize_dec_le(v_hi_571_, v_i_572_);
if (v___x_577_ == 0)
{
lean_object* v___x_578_; size_t v___x_579_; size_t v___x_580_; 
v___x_578_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14___redArg(v_as_576_, v_lo_570_, v_i_572_, v_lo_570_, v_lo_570_);
v___x_579_ = ((size_t)1ULL);
v___x_580_ = lean_usize_add(v_i_572_, v___x_579_);
v_as_569_ = v___x_578_;
v_lo_570_ = v___x_580_;
v_i_572_ = v___x_580_;
v_k_573_ = v___x_580_;
goto _start;
}
else
{
return v_as_576_;
}
}
else
{
return v_as_569_;
}
}
else
{
lean_object* v___y_583_; uint8_t v___x_595_; 
v___x_595_ = lean_usize_dec_eq(v_k_573_, v_lo_570_);
if (v___x_595_ == 0)
{
v___y_583_ = v_as_569_;
goto v___jp_582_;
}
else
{
size_t v___x_596_; size_t v___x_597_; size_t v___x_598_; size_t v_mid_599_; lean_object* v___y_601_; lean_object* v___y_607_; lean_object* v___x_612_; lean_object* v___x_613_; uint8_t v___x_614_; 
v___x_596_ = lean_usize_sub(v_hi_571_, v_lo_570_);
v___x_597_ = ((size_t)1ULL);
v___x_598_ = lean_usize_shift_right(v___x_596_, v___x_597_);
v_mid_599_ = lean_usize_add(v_lo_570_, v___x_598_);
v___x_612_ = lean_array_uget_borrowed(v_as_569_, v_mid_599_);
v___x_613_ = lean_array_uget_borrowed(v_as_569_, v_lo_570_);
v___x_614_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14___redArg___lam__0(v___x_612_, v___x_613_);
if (v___x_614_ == 0)
{
v___y_607_ = v_as_569_;
goto v___jp_606_;
}
else
{
lean_object* v___x_615_; 
v___x_615_ = lean_array_uswap(v_as_569_, v_lo_570_, v_mid_599_);
v___y_607_ = v___x_615_;
goto v___jp_606_;
}
v___jp_600_:
{
lean_object* v___x_602_; lean_object* v___x_603_; uint8_t v___x_604_; 
v___x_602_ = lean_array_uget_borrowed(v___y_601_, v_mid_599_);
v___x_603_ = lean_array_uget_borrowed(v___y_601_, v_hi_571_);
v___x_604_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14___redArg___lam__0(v___x_602_, v___x_603_);
if (v___x_604_ == 0)
{
v___y_583_ = v___y_601_;
goto v___jp_582_;
}
else
{
lean_object* v___x_605_; 
v___x_605_ = lean_array_uswap(v___y_601_, v_mid_599_, v_hi_571_);
v___y_583_ = v___x_605_;
goto v___jp_582_;
}
}
v___jp_606_:
{
lean_object* v___x_608_; lean_object* v___x_609_; uint8_t v___x_610_; 
v___x_608_ = lean_array_uget_borrowed(v___y_607_, v_hi_571_);
v___x_609_ = lean_array_uget_borrowed(v___y_607_, v_lo_570_);
v___x_610_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14___redArg___lam__0(v___x_608_, v___x_609_);
if (v___x_610_ == 0)
{
v___y_601_ = v___y_607_;
goto v___jp_600_;
}
else
{
lean_object* v___x_611_; 
v___x_611_ = lean_array_uswap(v___y_607_, v_lo_570_, v_hi_571_);
v___y_601_ = v___x_611_;
goto v___jp_600_;
}
}
}
v___jp_582_:
{
lean_object* v___x_584_; lean_object* v___x_585_; uint8_t v___x_586_; 
v___x_584_ = lean_array_uget_borrowed(v___y_583_, v_k_573_);
v___x_585_ = lean_array_uget_borrowed(v___y_583_, v_hi_571_);
v___x_586_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14___redArg___lam__0(v___x_584_, v___x_585_);
if (v___x_586_ == 0)
{
size_t v___x_587_; size_t v___x_588_; 
v___x_587_ = ((size_t)1ULL);
v___x_588_ = lean_usize_add(v_k_573_, v___x_587_);
v_as_569_ = v___y_583_;
v_k_573_ = v___x_588_;
goto _start;
}
else
{
lean_object* v___x_590_; size_t v___x_591_; size_t v___x_592_; size_t v___x_593_; 
v___x_590_ = lean_array_uswap(v___y_583_, v_i_572_, v_k_573_);
v___x_591_ = ((size_t)1ULL);
v___x_592_ = lean_usize_add(v_i_572_, v___x_591_);
v___x_593_ = lean_usize_add(v_k_573_, v___x_591_);
v_as_569_ = v___x_590_;
v_i_572_ = v___x_592_;
v_k_573_ = v___x_593_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14___redArg___boxed(lean_object* v_as_616_, lean_object* v_lo_617_, lean_object* v_hi_618_, lean_object* v_i_619_, lean_object* v_k_620_){
_start:
{
size_t v_lo_boxed_621_; size_t v_hi_boxed_622_; size_t v_i_boxed_623_; size_t v_k_boxed_624_; lean_object* v_res_625_; 
v_lo_boxed_621_ = lean_unbox_usize(v_lo_617_);
lean_dec(v_lo_617_);
v_hi_boxed_622_ = lean_unbox_usize(v_hi_618_);
lean_dec(v_hi_618_);
v_i_boxed_623_ = lean_unbox_usize(v_i_619_);
lean_dec(v_i_619_);
v_k_boxed_624_ = lean_unbox_usize(v_k_620_);
lean_dec(v_k_620_);
v_res_625_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14___redArg(v_as_616_, v_lo_boxed_621_, v_hi_boxed_622_, v_i_boxed_623_, v_k_boxed_624_);
return v_res_625_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__15(lean_object* v_x_626_, lean_object* v_x_627_){
_start:
{
if (!lean_is_scalar(v_x_627_))
{
lean_object* v_key_628_; lean_object* v_value_629_; lean_object* v_tail_630_; lean_object* v___x_631_; lean_object* v___x_632_; 
v_key_628_ = lean_ctor_get(v_x_627_, 0);
v_value_629_ = lean_ctor_get(v_x_627_, 1);
v_tail_630_ = lean_ctor_get(v_x_627_, 2);
lean_inc(v_value_629_);
lean_inc(v_key_628_);
v___x_631_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_631_, 0, v_key_628_);
lean_ctor_set(v___x_631_, 1, v_value_629_);
v___x_632_ = lean_array_push(v_x_626_, v___x_631_);
v_x_626_ = v___x_632_;
v_x_627_ = v_tail_630_;
goto _start;
}
else
{
return v_x_626_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__15___boxed(lean_object* v_x_634_, lean_object* v_x_635_){
_start:
{
lean_object* v_res_636_; 
v_res_636_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__15(v_x_634_, v_x_635_);
lean_dec(v_x_635_);
return v_res_636_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__16(lean_object* v_as_637_, size_t v_i_638_, size_t v_stop_639_, lean_object* v_b_640_){
_start:
{
uint8_t v___x_641_; 
v___x_641_ = lean_usize_dec_eq(v_i_638_, v_stop_639_);
if (v___x_641_ == 0)
{
lean_object* v___x_642_; lean_object* v___x_643_; size_t v___x_644_; size_t v___x_645_; 
v___x_642_ = lean_array_uget_borrowed(v_as_637_, v_i_638_);
v___x_643_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__15(v_b_640_, v___x_642_);
v___x_644_ = ((size_t)1ULL);
v___x_645_ = lean_usize_add(v_i_638_, v___x_644_);
v_i_638_ = v___x_645_;
v_b_640_ = v___x_643_;
goto _start;
}
else
{
return v_b_640_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__16___boxed(lean_object* v_as_647_, lean_object* v_i_648_, lean_object* v_stop_649_, lean_object* v_b_650_){
_start:
{
size_t v_i_boxed_651_; size_t v_stop_boxed_652_; lean_object* v_res_653_; 
v_i_boxed_651_ = lean_unbox_usize(v_i_648_);
lean_dec(v_i_648_);
v_stop_boxed_652_ = lean_unbox_usize(v_stop_649_);
lean_dec(v_stop_649_);
v_res_653_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__16(v_as_647_, v_i_boxed_651_, v_stop_boxed_652_, v_b_650_);
lean_dec_ref(v_as_647_);
return v_res_653_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__8___redArg(lean_object* v_a_654_, lean_object* v___x_655_, lean_object* v___x_656_, lean_object* v_a_657_, lean_object* v_b_658_){
_start:
{
lean_object* v_it_660_; lean_object* v_startInclusive_661_; lean_object* v_endExclusive_662_; 
if (!lean_is_scalar(v_a_657_))
{
lean_object* v_currPos_666_; lean_object* v_searcher_667_; lean_object* v___x_669_; uint8_t v_isShared_670_; uint8_t v_isSharedCheck_690_; 
v_currPos_666_ = lean_ctor_get(v_a_657_, 0);
v_searcher_667_ = lean_ctor_get(v_a_657_, 1);
v_isSharedCheck_690_ = !lean_is_exclusive(v_a_657_);
if (v_isSharedCheck_690_ == 0)
{
v___x_669_ = v_a_657_;
v_isShared_670_ = v_isSharedCheck_690_;
goto v_resetjp_668_;
}
else
{
lean_inc(v_searcher_667_);
lean_inc(v_currPos_666_);
lean_dec(v_a_657_);
v___x_669_ = lean_box(0);
v_isShared_670_ = v_isSharedCheck_690_;
goto v_resetjp_668_;
}
v_resetjp_668_:
{
uint8_t v_decide_671_; 
v_decide_671_ = lean_nat_dec_eq(v_searcher_667_, v___x_656_);
if (v_decide_671_ == 0)
{
uint32_t v___x_672_; uint32_t v___x_673_; uint8_t v___x_674_; 
v___x_672_ = 10;
v___x_673_ = lean_string_utf8_get_fast(v_a_654_, v_searcher_667_);
v___x_674_ = lean_uint32_dec_eq(v___x_673_, v___x_672_);
if (v___x_674_ == 0)
{
lean_object* v___x_675_; lean_object* v___x_677_; 
v___x_675_ = lean_string_utf8_next_fast(v_a_654_, v_searcher_667_);
lean_dec(v_searcher_667_);
if (v_isShared_670_ == 0)
{
lean_ctor_set(v___x_669_, 1, v___x_675_);
v___x_677_ = v___x_669_;
goto v_reusejp_676_;
}
else
{
lean_object* v_reuseFailAlloc_679_; 
v_reuseFailAlloc_679_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_679_, 0, v_currPos_666_);
lean_ctor_set(v_reuseFailAlloc_679_, 1, v___x_675_);
v___x_677_ = v_reuseFailAlloc_679_;
goto v_reusejp_676_;
}
v_reusejp_676_:
{
v_a_657_ = v___x_677_;
goto _start;
}
}
else
{
lean_object* v___x_680_; lean_object* v___x_681_; lean_object* v___x_682_; lean_object* v_slice_683_; lean_object* v_nextIt_685_; 
v___x_680_ = lean_string_utf8_next_fast(v_a_654_, v_searcher_667_);
v___x_681_ = lean_nat_sub(v___x_680_, v_searcher_667_);
v___x_682_ = lean_nat_add(v_searcher_667_, v___x_681_);
lean_dec(v___x_681_);
v_slice_683_ = l_String_Slice_subslice_x21(v___x_655_, v_currPos_666_, v_searcher_667_);
lean_inc(v___x_682_);
if (v_isShared_670_ == 0)
{
lean_ctor_set(v___x_669_, 1, v___x_682_);
lean_ctor_set(v___x_669_, 0, v___x_682_);
v_nextIt_685_ = v___x_669_;
goto v_reusejp_684_;
}
else
{
lean_object* v_reuseFailAlloc_688_; 
v_reuseFailAlloc_688_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_688_, 0, v___x_682_);
lean_ctor_set(v_reuseFailAlloc_688_, 1, v___x_682_);
v_nextIt_685_ = v_reuseFailAlloc_688_;
goto v_reusejp_684_;
}
v_reusejp_684_:
{
lean_object* v_startInclusive_686_; lean_object* v_endExclusive_687_; 
v_startInclusive_686_ = lean_ctor_get(v_slice_683_, 0);
lean_inc(v_startInclusive_686_);
v_endExclusive_687_ = lean_ctor_get(v_slice_683_, 1);
lean_inc(v_endExclusive_687_);
lean_dec_ref(v_slice_683_);
v_it_660_ = v_nextIt_685_;
v_startInclusive_661_ = v_startInclusive_686_;
v_endExclusive_662_ = v_endExclusive_687_;
goto v___jp_659_;
}
}
}
else
{
lean_object* v___x_689_; 
lean_del_object(v___x_669_);
lean_dec(v_searcher_667_);
v___x_689_ = lean_box(1);
lean_inc(v___x_656_);
v_it_660_ = v___x_689_;
v_startInclusive_661_ = v_currPos_666_;
v_endExclusive_662_ = v___x_656_;
goto v___jp_659_;
}
}
}
else
{
lean_dec(v___x_656_);
lean_dec_ref(v_a_654_);
return v_b_658_;
}
v___jp_659_:
{
lean_object* v___x_663_; lean_object* v___x_664_; 
lean_inc_ref(v_a_654_);
v___x_663_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_663_, 0, v_a_654_);
lean_ctor_set(v___x_663_, 1, v_startInclusive_661_);
lean_ctor_set(v___x_663_, 2, v_endExclusive_662_);
v___x_664_ = lean_array_push(v_b_658_, v___x_663_);
v_a_657_ = v_it_660_;
v_b_658_ = v___x_664_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__8___redArg___boxed(lean_object* v_a_691_, lean_object* v___x_692_, lean_object* v___x_693_, lean_object* v_a_694_, lean_object* v_b_695_){
_start:
{
lean_object* v_res_696_; 
v_res_696_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__8___redArg(v_a_691_, v___x_692_, v___x_693_, v_a_694_, v_b_695_);
lean_dec_ref(v___x_692_);
return v_res_696_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__9(size_t v_sz_697_, size_t v_i_698_, lean_object* v_bs_699_){
_start:
{
uint8_t v___x_700_; 
v___x_700_ = lean_usize_dec_lt(v_i_698_, v_sz_697_);
if (v___x_700_ == 0)
{
return v_bs_699_;
}
else
{
lean_object* v_v_701_; lean_object* v___x_702_; lean_object* v_bs_x27_703_; lean_object* v___x_704_; size_t v___x_705_; size_t v___x_706_; lean_object* v___x_707_; 
v_v_701_ = lean_array_uget(v_bs_699_, v_i_698_);
v___x_702_ = lean_unsigned_to_nat(0u);
v_bs_x27_703_ = lean_array_uset(v_bs_699_, v_i_698_, v___x_702_);
v___x_704_ = l_String_Slice_toString(v_v_701_);
lean_dec(v_v_701_);
v___x_705_ = ((size_t)1ULL);
v___x_706_ = lean_usize_add(v_i_698_, v___x_705_);
v___x_707_ = lean_array_uset(v_bs_x27_703_, v_i_698_, v___x_704_);
v_i_698_ = v___x_706_;
v_bs_699_ = v___x_707_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__9___boxed(lean_object* v_sz_709_, lean_object* v_i_710_, lean_object* v_bs_711_){
_start:
{
size_t v_sz_boxed_712_; size_t v_i_boxed_713_; lean_object* v_res_714_; 
v_sz_boxed_712_ = lean_unbox_usize(v_sz_709_);
lean_dec(v_sz_709_);
v_i_boxed_713_ = lean_unbox_usize(v_i_710_);
lean_dec(v_i_710_);
v_res_714_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__9(v_sz_boxed_712_, v_i_boxed_713_, v_bs_711_);
return v_res_714_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__12_spec__15_spec__33___redArg(lean_object* v_x_715_, lean_object* v_x_716_){
_start:
{
if (!lean_is_scalar(v_x_716_))
{
lean_object* v_key_717_; lean_object* v_value_718_; lean_object* v_tail_719_; lean_object* v___x_721_; uint8_t v_isShared_722_; uint8_t v_isSharedCheck_742_; 
v_key_717_ = lean_ctor_get(v_x_716_, 0);
v_value_718_ = lean_ctor_get(v_x_716_, 1);
v_tail_719_ = lean_ctor_get(v_x_716_, 2);
v_isSharedCheck_742_ = !lean_is_exclusive(v_x_716_);
if (v_isSharedCheck_742_ == 0)
{
v___x_721_ = v_x_716_;
v_isShared_722_ = v_isSharedCheck_742_;
goto v_resetjp_720_;
}
else
{
lean_inc(v_tail_719_);
lean_inc(v_value_718_);
lean_inc(v_key_717_);
lean_dec(v_x_716_);
v___x_721_ = lean_box(0);
v_isShared_722_ = v_isSharedCheck_742_;
goto v_resetjp_720_;
}
v_resetjp_720_:
{
lean_object* v___x_723_; uint64_t v___x_724_; uint64_t v___x_725_; uint64_t v___x_726_; uint64_t v_fold_727_; uint64_t v___x_728_; uint64_t v___x_729_; uint64_t v___x_730_; size_t v___x_731_; size_t v___x_732_; size_t v___x_733_; size_t v___x_734_; size_t v___x_735_; lean_object* v___x_736_; lean_object* v___x_738_; 
v___x_723_ = lean_array_get_size(v_x_715_);
v___x_724_ = lean_uint64_of_nat(v_key_717_);
v___x_725_ = 32ULL;
v___x_726_ = lean_uint64_shift_right(v___x_724_, v___x_725_);
v_fold_727_ = lean_uint64_xor(v___x_724_, v___x_726_);
v___x_728_ = 16ULL;
v___x_729_ = lean_uint64_shift_right(v_fold_727_, v___x_728_);
v___x_730_ = lean_uint64_xor(v_fold_727_, v___x_729_);
v___x_731_ = lean_uint64_to_usize(v___x_730_);
v___x_732_ = lean_usize_of_nat(v___x_723_);
v___x_733_ = ((size_t)1ULL);
v___x_734_ = lean_usize_sub(v___x_732_, v___x_733_);
v___x_735_ = lean_usize_land(v___x_731_, v___x_734_);
v___x_736_ = lean_array_uget_borrowed(v_x_715_, v___x_735_);
lean_inc(v___x_736_);
if (v_isShared_722_ == 0)
{
lean_ctor_set(v___x_721_, 2, v___x_736_);
v___x_738_ = v___x_721_;
goto v_reusejp_737_;
}
else
{
lean_object* v_reuseFailAlloc_741_; 
v_reuseFailAlloc_741_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_741_, 0, v_key_717_);
lean_ctor_set(v_reuseFailAlloc_741_, 1, v_value_718_);
lean_ctor_set(v_reuseFailAlloc_741_, 2, v___x_736_);
v___x_738_ = v_reuseFailAlloc_741_;
goto v_reusejp_737_;
}
v_reusejp_737_:
{
lean_object* v___x_739_; 
v___x_739_ = lean_array_uset(v_x_715_, v___x_735_, v___x_738_);
v_x_715_ = v___x_739_;
v_x_716_ = v_tail_719_;
goto _start;
}
}
}
else
{
return v_x_715_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__12_spec__15___redArg(lean_object* v_i_743_, lean_object* v_source_744_, lean_object* v_target_745_){
_start:
{
lean_object* v___x_746_; uint8_t v___x_747_; 
v___x_746_ = lean_array_get_size(v_source_744_);
v___x_747_ = lean_nat_dec_lt(v_i_743_, v___x_746_);
if (v___x_747_ == 0)
{
lean_dec_ref(v_source_744_);
lean_dec(v_i_743_);
return v_target_745_;
}
else
{
lean_object* v_xs_748_; lean_object* v_es_749_; lean_object* v___x_750_; lean_object* v_source_751_; lean_object* v_target_752_; lean_object* v___x_753_; lean_object* v___x_754_; 
v_xs_748_ = lean_ensure_exclusive_array(v_source_744_);
v_es_749_ = lean_array_fget_borrowed(v_xs_748_, v_i_743_);
v___x_750_ = lean_box(0);
v_source_751_ = lean_array_fset_exclusive_no_dec(v_xs_748_, v_i_743_, v___x_750_);
v_target_752_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__12_spec__15_spec__33___redArg(v_target_745_, v_es_749_);
v___x_753_ = lean_unsigned_to_nat(1u);
v___x_754_ = lean_nat_add(v_i_743_, v___x_753_);
lean_dec(v_i_743_);
v_i_743_ = v___x_754_;
v_source_744_ = v_source_751_;
v_target_745_ = v_target_752_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__12___redArg(lean_object* v_data_756_){
_start:
{
lean_object* v___x_757_; lean_object* v___x_758_; lean_object* v_nbuckets_759_; lean_object* v___x_760_; lean_object* v___x_761_; lean_object* v___x_762_; lean_object* v___x_763_; lean_object* v___x_764_; 
v___x_757_ = lean_array_get_size(v_data_756_);
v___x_758_ = lean_unsigned_to_nat(2u);
v_nbuckets_759_ = lean_nat_mul(v___x_757_, v___x_758_);
v___x_760_ = lean_unsigned_to_nat(0u);
v___x_761_ = lean_box(0);
v___x_762_ = lean_mk_array(v_nbuckets_759_, v___x_761_);
v___x_763_ = lean_array_propagate_mark(v_data_756_, v___x_762_);
v___x_764_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__12_spec__15___redArg(v___x_760_, v_data_756_, v___x_763_);
return v___x_764_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__11___redArg(lean_object* v_a_765_, lean_object* v_x_766_){
_start:
{
if (!lean_is_scalar(v_x_766_))
{
lean_object* v_key_768_; lean_object* v_tail_769_; uint8_t v___x_770_; 
v_key_768_ = lean_ctor_get(v_x_766_, 0);
v_tail_769_ = lean_ctor_get(v_x_766_, 2);
v___x_770_ = lean_nat_dec_eq(v_key_768_, v_a_765_);
if (v___x_770_ == 0)
{
v_x_766_ = v_tail_769_;
goto _start;
}
else
{
return v___x_770_;
}
}
else
{
uint8_t v___x_767_; 
v___x_767_ = 0;
return v___x_767_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__11___redArg___boxed(lean_object* v_a_772_, lean_object* v_x_773_){
_start:
{
uint8_t v_res_774_; lean_object* v_r_775_; 
v_res_774_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__11___redArg(v_a_772_, v_x_773_);
lean_dec(v_x_773_);
lean_dec(v_a_772_);
v_r_775_ = lean_box(v_res_774_);
return v_r_775_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__13___redArg(lean_object* v_a_776_, lean_object* v_b_777_, lean_object* v_x_778_){
_start:
{
if (!lean_is_scalar(v_x_778_))
{
lean_object* v_key_779_; lean_object* v_value_780_; lean_object* v_tail_781_; lean_object* v___x_783_; uint8_t v_isShared_784_; uint8_t v_isSharedCheck_793_; 
v_key_779_ = lean_ctor_get(v_x_778_, 0);
v_value_780_ = lean_ctor_get(v_x_778_, 1);
v_tail_781_ = lean_ctor_get(v_x_778_, 2);
v_isSharedCheck_793_ = !lean_is_exclusive(v_x_778_);
if (v_isSharedCheck_793_ == 0)
{
v___x_783_ = v_x_778_;
v_isShared_784_ = v_isSharedCheck_793_;
goto v_resetjp_782_;
}
else
{
lean_inc(v_tail_781_);
lean_inc(v_value_780_);
lean_inc(v_key_779_);
lean_dec(v_x_778_);
v___x_783_ = lean_box(0);
v_isShared_784_ = v_isSharedCheck_793_;
goto v_resetjp_782_;
}
v_resetjp_782_:
{
uint8_t v___x_785_; 
v___x_785_ = lean_nat_dec_eq(v_key_779_, v_a_776_);
if (v___x_785_ == 0)
{
lean_object* v___x_786_; lean_object* v___x_788_; 
v___x_786_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__13___redArg(v_a_776_, v_b_777_, v_tail_781_);
if (v_isShared_784_ == 0)
{
lean_ctor_set(v___x_783_, 2, v___x_786_);
v___x_788_ = v___x_783_;
goto v_reusejp_787_;
}
else
{
lean_object* v_reuseFailAlloc_789_; 
v_reuseFailAlloc_789_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_789_, 0, v_key_779_);
lean_ctor_set(v_reuseFailAlloc_789_, 1, v_value_780_);
lean_ctor_set(v_reuseFailAlloc_789_, 2, v___x_786_);
v___x_788_ = v_reuseFailAlloc_789_;
goto v_reusejp_787_;
}
v_reusejp_787_:
{
return v___x_788_;
}
}
else
{
lean_object* v___x_791_; 
lean_dec(v_value_780_);
lean_dec(v_key_779_);
if (v_isShared_784_ == 0)
{
lean_ctor_set(v___x_783_, 1, v_b_777_);
lean_ctor_set(v___x_783_, 0, v_a_776_);
v___x_791_ = v___x_783_;
goto v_reusejp_790_;
}
else
{
lean_object* v_reuseFailAlloc_792_; 
v_reuseFailAlloc_792_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_792_, 0, v_a_776_);
lean_ctor_set(v_reuseFailAlloc_792_, 1, v_b_777_);
lean_ctor_set(v_reuseFailAlloc_792_, 2, v_tail_781_);
v___x_791_ = v_reuseFailAlloc_792_;
goto v_reusejp_790_;
}
v_reusejp_790_:
{
return v___x_791_;
}
}
}
}
else
{
lean_dec(v_b_777_);
lean_dec(v_a_776_);
return v_x_778_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5___redArg(lean_object* v_m_794_, lean_object* v_a_795_, lean_object* v_b_796_){
_start:
{
lean_object* v_size_797_; lean_object* v_buckets_798_; lean_object* v___x_800_; uint8_t v_isShared_801_; uint8_t v_isSharedCheck_841_; 
v_size_797_ = lean_ctor_get(v_m_794_, 0);
v_buckets_798_ = lean_ctor_get(v_m_794_, 1);
v_isSharedCheck_841_ = !lean_is_exclusive(v_m_794_);
if (v_isSharedCheck_841_ == 0)
{
v___x_800_ = v_m_794_;
v_isShared_801_ = v_isSharedCheck_841_;
goto v_resetjp_799_;
}
else
{
lean_inc(v_buckets_798_);
lean_inc(v_size_797_);
lean_dec(v_m_794_);
v___x_800_ = lean_box(0);
v_isShared_801_ = v_isSharedCheck_841_;
goto v_resetjp_799_;
}
v_resetjp_799_:
{
lean_object* v___x_802_; uint64_t v___x_803_; uint64_t v___x_804_; uint64_t v___x_805_; uint64_t v_fold_806_; uint64_t v___x_807_; uint64_t v___x_808_; uint64_t v___x_809_; size_t v___x_810_; size_t v___x_811_; size_t v___x_812_; size_t v___x_813_; size_t v___x_814_; lean_object* v_bkt_815_; uint8_t v___x_816_; 
v___x_802_ = lean_array_get_size(v_buckets_798_);
v___x_803_ = lean_uint64_of_nat(v_a_795_);
v___x_804_ = 32ULL;
v___x_805_ = lean_uint64_shift_right(v___x_803_, v___x_804_);
v_fold_806_ = lean_uint64_xor(v___x_803_, v___x_805_);
v___x_807_ = 16ULL;
v___x_808_ = lean_uint64_shift_right(v_fold_806_, v___x_807_);
v___x_809_ = lean_uint64_xor(v_fold_806_, v___x_808_);
v___x_810_ = lean_uint64_to_usize(v___x_809_);
v___x_811_ = lean_usize_of_nat(v___x_802_);
v___x_812_ = ((size_t)1ULL);
v___x_813_ = lean_usize_sub(v___x_811_, v___x_812_);
v___x_814_ = lean_usize_land(v___x_810_, v___x_813_);
v_bkt_815_ = lean_array_uget_borrowed(v_buckets_798_, v___x_814_);
v___x_816_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__11___redArg(v_a_795_, v_bkt_815_);
if (v___x_816_ == 0)
{
lean_object* v___x_817_; lean_object* v_size_x27_818_; lean_object* v___x_819_; lean_object* v_buckets_x27_820_; lean_object* v___x_821_; lean_object* v___x_822_; lean_object* v___x_823_; lean_object* v___x_824_; lean_object* v___x_825_; uint8_t v___x_826_; 
v___x_817_ = lean_unsigned_to_nat(1u);
v_size_x27_818_ = lean_nat_add(v_size_797_, v___x_817_);
lean_dec(v_size_797_);
lean_inc(v_bkt_815_);
v___x_819_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_819_, 0, v_a_795_);
lean_ctor_set(v___x_819_, 1, v_b_796_);
lean_ctor_set(v___x_819_, 2, v_bkt_815_);
v_buckets_x27_820_ = lean_array_uset(v_buckets_798_, v___x_814_, v___x_819_);
v___x_821_ = lean_unsigned_to_nat(4u);
v___x_822_ = lean_nat_mul(v_size_x27_818_, v___x_821_);
v___x_823_ = lean_unsigned_to_nat(3u);
v___x_824_ = lean_nat_div(v___x_822_, v___x_823_);
lean_dec(v___x_822_);
v___x_825_ = lean_array_get_size(v_buckets_x27_820_);
v___x_826_ = lean_nat_dec_le(v___x_824_, v___x_825_);
lean_dec(v___x_824_);
if (v___x_826_ == 0)
{
lean_object* v_val_827_; lean_object* v___x_829_; 
v_val_827_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__12___redArg(v_buckets_x27_820_);
if (v_isShared_801_ == 0)
{
lean_ctor_set(v___x_800_, 1, v_val_827_);
lean_ctor_set(v___x_800_, 0, v_size_x27_818_);
v___x_829_ = v___x_800_;
goto v_reusejp_828_;
}
else
{
lean_object* v_reuseFailAlloc_830_; 
v_reuseFailAlloc_830_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_830_, 0, v_size_x27_818_);
lean_ctor_set(v_reuseFailAlloc_830_, 1, v_val_827_);
v___x_829_ = v_reuseFailAlloc_830_;
goto v_reusejp_828_;
}
v_reusejp_828_:
{
return v___x_829_;
}
}
else
{
lean_object* v___x_832_; 
if (v_isShared_801_ == 0)
{
lean_ctor_set(v___x_800_, 1, v_buckets_x27_820_);
lean_ctor_set(v___x_800_, 0, v_size_x27_818_);
v___x_832_ = v___x_800_;
goto v_reusejp_831_;
}
else
{
lean_object* v_reuseFailAlloc_833_; 
v_reuseFailAlloc_833_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_833_, 0, v_size_x27_818_);
lean_ctor_set(v_reuseFailAlloc_833_, 1, v_buckets_x27_820_);
v___x_832_ = v_reuseFailAlloc_833_;
goto v_reusejp_831_;
}
v_reusejp_831_:
{
return v___x_832_;
}
}
}
else
{
lean_object* v___x_834_; lean_object* v_buckets_x27_835_; lean_object* v___x_836_; lean_object* v___x_837_; lean_object* v___x_839_; 
lean_inc(v_bkt_815_);
v___x_834_ = lean_box(0);
v_buckets_x27_835_ = lean_array_uset(v_buckets_798_, v___x_814_, v___x_834_);
v___x_836_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__13___redArg(v_a_795_, v_b_796_, v_bkt_815_);
v___x_837_ = lean_array_uset(v_buckets_x27_835_, v___x_814_, v___x_836_);
if (v_isShared_801_ == 0)
{
lean_ctor_set(v___x_800_, 1, v___x_837_);
v___x_839_ = v___x_800_;
goto v_reusejp_838_;
}
else
{
lean_object* v_reuseFailAlloc_840_; 
v_reuseFailAlloc_840_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_840_, 0, v_size_797_);
lean_ctor_set(v_reuseFailAlloc_840_, 1, v___x_837_);
v___x_839_ = v_reuseFailAlloc_840_;
goto v_reusejp_838_;
}
v_reusejp_838_:
{
return v___x_839_;
}
}
}
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__4_spec__9(lean_object* v_a_842_, lean_object* v_as_843_, size_t v_i_844_, size_t v_stop_845_){
_start:
{
uint8_t v___x_846_; 
v___x_846_ = lean_usize_dec_eq(v_i_844_, v_stop_845_);
if (v___x_846_ == 0)
{
lean_object* v___x_847_; uint8_t v___x_848_; 
v___x_847_ = lean_array_uget_borrowed(v_as_843_, v_i_844_);
v___x_848_ = lean_name_eq(v_a_842_, v___x_847_);
if (v___x_848_ == 0)
{
size_t v___x_849_; size_t v___x_850_; 
v___x_849_ = ((size_t)1ULL);
v___x_850_ = lean_usize_add(v_i_844_, v___x_849_);
v_i_844_ = v___x_850_;
goto _start;
}
else
{
return v___x_848_;
}
}
else
{
uint8_t v___x_852_; 
v___x_852_ = 0;
return v___x_852_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__4_spec__9___boxed(lean_object* v_a_853_, lean_object* v_as_854_, lean_object* v_i_855_, lean_object* v_stop_856_){
_start:
{
size_t v_i_boxed_857_; size_t v_stop_boxed_858_; uint8_t v_res_859_; lean_object* v_r_860_; 
v_i_boxed_857_ = lean_unbox_usize(v_i_855_);
lean_dec(v_i_855_);
v_stop_boxed_858_ = lean_unbox_usize(v_stop_856_);
lean_dec(v_stop_856_);
v_res_859_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__4_spec__9(v_a_853_, v_as_854_, v_i_boxed_857_, v_stop_boxed_858_);
lean_dec_ref(v_as_854_);
lean_dec(v_a_853_);
v_r_860_ = lean_box(v_res_859_);
return v_r_860_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__4(lean_object* v_as_861_, lean_object* v_a_862_){
_start:
{
lean_object* v___x_863_; lean_object* v___x_864_; uint8_t v___x_865_; 
v___x_863_ = lean_unsigned_to_nat(0u);
v___x_864_ = lean_array_get_size(v_as_861_);
v___x_865_ = lean_nat_dec_lt(v___x_863_, v___x_864_);
if (v___x_865_ == 0)
{
return v___x_865_;
}
else
{
size_t v___x_866_; size_t v___x_867_; uint8_t v___x_868_; 
v___x_866_ = ((size_t)0ULL);
v___x_867_ = lean_usize_of_nat(v___x_864_);
v___x_868_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__4_spec__9(v_a_862_, v_as_861_, v___x_866_, v___x_867_);
return v___x_868_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__4___boxed(lean_object* v_as_869_, lean_object* v_a_870_){
_start:
{
uint8_t v_res_871_; lean_object* v_r_872_; 
v_res_871_ = l_Array_contains___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__4(v_as_869_, v_a_870_);
lean_dec(v_a_870_);
lean_dec_ref(v_as_869_);
v_r_872_ = lean_box(v_res_871_);
return v_r_872_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__3_spec__7___redArg(lean_object* v_a_873_, lean_object* v_fallback_874_, lean_object* v_x_875_){
_start:
{
if (!lean_is_scalar(v_x_875_))
{
lean_object* v_key_876_; lean_object* v_value_877_; lean_object* v_tail_878_; uint8_t v___x_879_; 
v_key_876_ = lean_ctor_get(v_x_875_, 0);
v_value_877_ = lean_ctor_get(v_x_875_, 1);
v_tail_878_ = lean_ctor_get(v_x_875_, 2);
v___x_879_ = lean_nat_dec_eq(v_key_876_, v_a_873_);
if (v___x_879_ == 0)
{
v_x_875_ = v_tail_878_;
goto _start;
}
else
{
lean_inc(v_value_877_);
return v_value_877_;
}
}
else
{
lean_inc(v_fallback_874_);
return v_fallback_874_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__3_spec__7___redArg___boxed(lean_object* v_a_881_, lean_object* v_fallback_882_, lean_object* v_x_883_){
_start:
{
lean_object* v_res_884_; 
v_res_884_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__3_spec__7___redArg(v_a_881_, v_fallback_882_, v_x_883_);
lean_dec(v_x_883_);
lean_dec(v_fallback_882_);
lean_dec(v_a_881_);
return v_res_884_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__3___redArg(lean_object* v_m_885_, lean_object* v_a_886_, lean_object* v_fallback_887_){
_start:
{
lean_object* v_buckets_888_; lean_object* v___x_889_; uint64_t v___x_890_; uint64_t v___x_891_; uint64_t v___x_892_; uint64_t v_fold_893_; uint64_t v___x_894_; uint64_t v___x_895_; uint64_t v___x_896_; size_t v___x_897_; size_t v___x_898_; size_t v___x_899_; size_t v___x_900_; size_t v___x_901_; lean_object* v___x_902_; lean_object* v___x_903_; 
v_buckets_888_ = lean_ctor_get(v_m_885_, 1);
v___x_889_ = lean_array_get_size(v_buckets_888_);
v___x_890_ = lean_uint64_of_nat(v_a_886_);
v___x_891_ = 32ULL;
v___x_892_ = lean_uint64_shift_right(v___x_890_, v___x_891_);
v_fold_893_ = lean_uint64_xor(v___x_890_, v___x_892_);
v___x_894_ = 16ULL;
v___x_895_ = lean_uint64_shift_right(v_fold_893_, v___x_894_);
v___x_896_ = lean_uint64_xor(v_fold_893_, v___x_895_);
v___x_897_ = lean_uint64_to_usize(v___x_896_);
v___x_898_ = lean_usize_of_nat(v___x_889_);
v___x_899_ = ((size_t)1ULL);
v___x_900_ = lean_usize_sub(v___x_898_, v___x_899_);
v___x_901_ = lean_usize_land(v___x_897_, v___x_900_);
v___x_902_ = lean_array_uget_borrowed(v_buckets_888_, v___x_901_);
v___x_903_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__3_spec__7___redArg(v_a_886_, v_fallback_887_, v___x_902_);
return v___x_903_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__3___redArg___boxed(lean_object* v_m_904_, lean_object* v_a_905_, lean_object* v_fallback_906_){
_start:
{
lean_object* v_res_907_; 
v_res_907_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__3___redArg(v_m_904_, v_a_905_, v_fallback_906_);
lean_dec(v_fallback_906_);
lean_dec(v_a_905_);
lean_dec_ref(v_m_904_);
return v_res_907_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__6(lean_object* v_as_910_, size_t v_sz_911_, size_t v_i_912_, lean_object* v_b_913_){
_start:
{
lean_object* v_a_916_; uint8_t v___x_920_; 
v___x_920_ = lean_usize_dec_lt(v_i_912_, v_sz_911_);
if (v___x_920_ == 0)
{
lean_object* v___x_921_; 
v___x_921_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_921_, 0, v_b_913_);
return v___x_921_;
}
else
{
lean_object* v_a_922_; lean_object* v_fst_923_; lean_object* v_snd_924_; lean_object* v___x_925_; lean_object* v___x_926_; uint8_t v___x_927_; 
v_a_922_ = lean_array_uget_borrowed(v_as_910_, v_i_912_);
v_fst_923_ = lean_ctor_get(v_a_922_, 0);
v_snd_924_ = lean_ctor_get(v_a_922_, 1);
v___x_925_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__6___closed__0));
v___x_926_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__3___redArg(v_b_913_, v_fst_923_, v___x_925_);
v___x_927_ = l_Array_contains___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__4(v___x_926_, v_snd_924_);
if (v___x_927_ == 0)
{
lean_object* v___x_928_; lean_object* v___x_929_; 
lean_inc(v_snd_924_);
v___x_928_ = lean_array_push(v___x_926_, v_snd_924_);
lean_inc(v_fst_923_);
v___x_929_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5___redArg(v_b_913_, v_fst_923_, v___x_928_);
v_a_916_ = v___x_929_;
goto v___jp_915_;
}
else
{
lean_dec(v___x_926_);
v_a_916_ = v_b_913_;
goto v___jp_915_;
}
}
v___jp_915_:
{
size_t v___x_917_; size_t v___x_918_; 
v___x_917_ = ((size_t)1ULL);
v___x_918_ = lean_usize_add(v_i_912_, v___x_917_);
v_i_912_ = v___x_918_;
v_b_913_ = v_a_916_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__6___boxed(lean_object* v_as_930_, lean_object* v_sz_931_, lean_object* v_i_932_, lean_object* v_b_933_, lean_object* v___y_934_){
_start:
{
size_t v_sz_boxed_935_; size_t v_i_boxed_936_; lean_object* v_res_937_; 
v_sz_boxed_935_ = lean_unbox_usize(v_sz_931_);
lean_dec(v_sz_931_);
v_i_boxed_936_ = lean_unbox_usize(v_i_932_);
lean_dec(v_i_932_);
v_res_937_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__6(v_as_930_, v_sz_boxed_935_, v_i_boxed_936_, v_b_933_);
lean_dec_ref(v_as_930_);
return v_res_937_;
}
}
LEAN_EXPORT lean_object* l_IO_print___at___00IO_println___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__13_spec__22(lean_object* v_s_938_){
_start:
{
lean_object* v___x_940_; lean_object* v_putStr_941_; lean_object* v___x_942_; 
v___x_940_ = lean_get_stdout();
v_putStr_941_ = lean_ctor_get(v___x_940_, 4);
lean_inc_ref(v_putStr_941_);
lean_dec_ref(v___x_940_);
v___x_942_ = lean_apply_2(v_putStr_941_, v_s_938_, lean_box(0));
return v___x_942_;
}
}
LEAN_EXPORT lean_object* l_IO_print___at___00IO_println___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__13_spec__22___boxed(lean_object* v_s_943_, lean_object* v_a_944_){
_start:
{
lean_object* v_res_945_; 
v_res_945_ = l_IO_print___at___00IO_println___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__13_spec__22(v_s_943_);
return v_res_945_;
}
}
LEAN_EXPORT lean_object* l_IO_println___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__13(lean_object* v_s_946_){
_start:
{
uint32_t v___x_948_; lean_object* v___x_949_; lean_object* v___x_950_; 
v___x_948_ = 10;
v___x_949_ = lean_string_push(v_s_946_, v___x_948_);
v___x_950_ = l_IO_print___at___00IO_println___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__13_spec__22(v___x_949_);
return v___x_950_;
}
}
LEAN_EXPORT lean_object* l_IO_println___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__13___boxed(lean_object* v_s_951_, lean_object* v_a_952_){
_start:
{
lean_object* v_res_953_; 
v_res_953_ = l_IO_println___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__13(v_s_951_);
return v_res_953_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__12___lam__0(uint8_t v___x_954_, lean_object* v_a_955_, lean_object* v_b_956_){
_start:
{
lean_object* v___x_957_; lean_object* v___x_958_; uint8_t v___x_959_; 
v___x_957_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_a_955_, v___x_954_);
v___x_958_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_b_956_, v___x_954_);
v___x_959_ = lean_string_dec_lt(v___x_957_, v___x_958_);
lean_dec_ref(v___x_958_);
lean_dec_ref(v___x_957_);
return v___x_959_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__12___lam__0___boxed(lean_object* v___x_960_, lean_object* v_a_961_, lean_object* v_b_962_){
_start:
{
uint8_t v___x_10551__boxed_963_; uint8_t v_res_964_; lean_object* v_r_965_; 
v___x_10551__boxed_963_ = lean_unbox(v___x_960_);
v_res_964_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__12___lam__0(v___x_10551__boxed_963_, v_a_961_, v_b_962_);
v_r_965_ = lean_box(v_res_964_);
return v_r_965_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__10(lean_object* v___x_968_, lean_object* v___x_969_, lean_object* v___x_970_, size_t v_sz_971_, size_t v_i_972_, lean_object* v_bs_973_){
_start:
{
uint8_t v___x_974_; 
v___x_974_ = lean_usize_dec_lt(v_i_972_, v_sz_971_);
if (v___x_974_ == 0)
{
lean_dec_ref(v___x_968_);
return v_bs_973_;
}
else
{
uint8_t v___x_975_; lean_object* v_v_976_; lean_object* v___x_977_; lean_object* v_bs_x27_978_; lean_object* v___x_979_; lean_object* v___x_980_; lean_object* v___x_981_; lean_object* v___x_982_; lean_object* v___x_983_; lean_object* v___x_984_; lean_object* v___x_985_; lean_object* v___x_986_; size_t v___x_987_; size_t v___x_988_; lean_object* v___x_989_; 
v___x_975_ = lean_nat_dec_lt(v___x_969_, v___x_970_);
v_v_976_ = lean_array_uget(v_bs_973_, v_i_972_);
v___x_977_ = lean_unsigned_to_nat(0u);
v_bs_x27_978_ = lean_array_uset(v_bs_973_, v_i_972_, v___x_977_);
v___x_979_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__10___closed__0));
lean_inc_ref(v___x_968_);
v___x_980_ = lean_string_append(v___x_968_, v___x_979_);
v___x_981_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_v_976_, v___x_975_);
v___x_982_ = lean_string_append(v___x_980_, v___x_981_);
lean_dec_ref(v___x_981_);
v___x_983_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__10___closed__1));
v___x_984_ = lean_string_append(v___x_982_, v___x_983_);
v___x_985_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordedMarker___closed__0));
v___x_986_ = lean_string_append(v___x_984_, v___x_985_);
v___x_987_ = ((size_t)1ULL);
v___x_988_ = lean_usize_add(v_i_972_, v___x_987_);
v___x_989_ = lean_array_uset(v_bs_x27_978_, v_i_972_, v___x_986_);
v_i_972_ = v___x_988_;
v_bs_973_ = v___x_989_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__10___boxed(lean_object* v___x_991_, lean_object* v___x_992_, lean_object* v___x_993_, lean_object* v_sz_994_, lean_object* v_i_995_, lean_object* v_bs_996_){
_start:
{
size_t v_sz_boxed_997_; size_t v_i_boxed_998_; lean_object* v_res_999_; 
v_sz_boxed_997_ = lean_unbox_usize(v_sz_994_);
lean_dec(v_sz_994_);
v_i_boxed_998_ = lean_unbox_usize(v_i_995_);
lean_dec(v_i_995_);
v_res_999_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__10(v___x_991_, v___x_992_, v___x_993_, v_sz_boxed_997_, v_i_boxed_998_, v_bs_996_);
lean_dec(v___x_993_);
lean_dec(v___x_992_);
return v_res_999_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11___redArg___lam__0(uint8_t v___x_1000_, lean_object* v_a_1001_, lean_object* v_b_1002_){
_start:
{
lean_object* v___x_1003_; lean_object* v___x_1004_; uint8_t v___x_1005_; 
v___x_1003_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_a_1001_, v___x_1000_);
v___x_1004_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_b_1002_, v___x_1000_);
v___x_1005_ = lean_string_dec_lt(v___x_1003_, v___x_1004_);
lean_dec_ref(v___x_1004_);
lean_dec_ref(v___x_1003_);
return v___x_1005_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11___redArg___lam__0___boxed(lean_object* v___x_1006_, lean_object* v_a_1007_, lean_object* v_b_1008_){
_start:
{
uint8_t v___x_10606__boxed_1009_; uint8_t v_res_1010_; lean_object* v_r_1011_; 
v___x_10606__boxed_1009_ = lean_unbox(v___x_1006_);
v_res_1010_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11___redArg___lam__0(v___x_10606__boxed_1009_, v_a_1007_, v_b_1008_);
v_r_1011_ = lean_box(v_res_1010_);
return v_r_1011_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11___redArg(lean_object* v___x_1012_, lean_object* v___x_1013_, lean_object* v_as_1014_, size_t v_lo_1015_, size_t v_hi_1016_, size_t v_i_1017_, size_t v_k_1018_){
_start:
{
uint8_t v___x_1019_; 
v___x_1019_ = lean_usize_dec_lt(v_k_1018_, v_hi_1016_);
if (v___x_1019_ == 0)
{
uint8_t v___x_1020_; 
v___x_1020_ = lean_usize_dec_eq(v_lo_1015_, v_hi_1016_);
if (v___x_1020_ == 0)
{
lean_object* v_as_1021_; uint8_t v___x_1022_; 
v_as_1021_ = lean_array_uswap(v_as_1014_, v_i_1017_, v_hi_1016_);
v___x_1022_ = lean_usize_dec_le(v_hi_1016_, v_i_1017_);
if (v___x_1022_ == 0)
{
lean_object* v___x_1023_; size_t v___x_1024_; size_t v___x_1025_; 
v___x_1023_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11___redArg(v___x_1012_, v___x_1013_, v_as_1021_, v_lo_1015_, v_i_1017_, v_lo_1015_, v_lo_1015_);
v___x_1024_ = ((size_t)1ULL);
v___x_1025_ = lean_usize_add(v_i_1017_, v___x_1024_);
v_as_1014_ = v___x_1023_;
v_lo_1015_ = v___x_1025_;
v_i_1017_ = v___x_1025_;
v_k_1018_ = v___x_1025_;
goto _start;
}
else
{
return v_as_1021_;
}
}
else
{
return v_as_1014_;
}
}
else
{
uint8_t v___x_1027_; lean_object* v___y_1029_; uint8_t v___x_1041_; 
v___x_1027_ = lean_nat_dec_lt(v___x_1012_, v___x_1013_);
v___x_1041_ = lean_usize_dec_eq(v_k_1018_, v_lo_1015_);
if (v___x_1041_ == 0)
{
v___y_1029_ = v_as_1014_;
goto v___jp_1028_;
}
else
{
size_t v___x_1042_; size_t v___x_1043_; size_t v___x_1044_; size_t v_mid_1045_; lean_object* v___y_1047_; lean_object* v___y_1053_; lean_object* v___x_1058_; lean_object* v___x_1059_; uint8_t v___x_1060_; 
v___x_1042_ = lean_usize_sub(v_hi_1016_, v_lo_1015_);
v___x_1043_ = ((size_t)1ULL);
v___x_1044_ = lean_usize_shift_right(v___x_1042_, v___x_1043_);
v_mid_1045_ = lean_usize_add(v_lo_1015_, v___x_1044_);
v___x_1058_ = lean_array_uget_borrowed(v_as_1014_, v_mid_1045_);
v___x_1059_ = lean_array_uget_borrowed(v_as_1014_, v_lo_1015_);
lean_inc(v___x_1059_);
lean_inc(v___x_1058_);
v___x_1060_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11___redArg___lam__0(v___x_1027_, v___x_1058_, v___x_1059_);
if (v___x_1060_ == 0)
{
v___y_1053_ = v_as_1014_;
goto v___jp_1052_;
}
else
{
lean_object* v___x_1061_; 
v___x_1061_ = lean_array_uswap(v_as_1014_, v_lo_1015_, v_mid_1045_);
v___y_1053_ = v___x_1061_;
goto v___jp_1052_;
}
v___jp_1046_:
{
lean_object* v___x_1048_; lean_object* v___x_1049_; uint8_t v___x_1050_; 
v___x_1048_ = lean_array_uget_borrowed(v___y_1047_, v_mid_1045_);
v___x_1049_ = lean_array_uget_borrowed(v___y_1047_, v_hi_1016_);
lean_inc(v___x_1049_);
lean_inc(v___x_1048_);
v___x_1050_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11___redArg___lam__0(v___x_1027_, v___x_1048_, v___x_1049_);
if (v___x_1050_ == 0)
{
v___y_1029_ = v___y_1047_;
goto v___jp_1028_;
}
else
{
lean_object* v___x_1051_; 
v___x_1051_ = lean_array_uswap(v___y_1047_, v_mid_1045_, v_hi_1016_);
v___y_1029_ = v___x_1051_;
goto v___jp_1028_;
}
}
v___jp_1052_:
{
lean_object* v___x_1054_; lean_object* v___x_1055_; uint8_t v___x_1056_; 
v___x_1054_ = lean_array_uget_borrowed(v___y_1053_, v_hi_1016_);
v___x_1055_ = lean_array_uget_borrowed(v___y_1053_, v_lo_1015_);
lean_inc(v___x_1055_);
lean_inc(v___x_1054_);
v___x_1056_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11___redArg___lam__0(v___x_1027_, v___x_1054_, v___x_1055_);
if (v___x_1056_ == 0)
{
v___y_1047_ = v___y_1053_;
goto v___jp_1046_;
}
else
{
lean_object* v___x_1057_; 
v___x_1057_ = lean_array_uswap(v___y_1053_, v_lo_1015_, v_hi_1016_);
v___y_1047_ = v___x_1057_;
goto v___jp_1046_;
}
}
}
v___jp_1028_:
{
lean_object* v___x_1030_; lean_object* v___x_1031_; uint8_t v___x_1032_; 
v___x_1030_ = lean_array_uget_borrowed(v___y_1029_, v_k_1018_);
v___x_1031_ = lean_array_uget_borrowed(v___y_1029_, v_hi_1016_);
lean_inc(v___x_1031_);
lean_inc(v___x_1030_);
v___x_1032_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11___redArg___lam__0(v___x_1027_, v___x_1030_, v___x_1031_);
if (v___x_1032_ == 0)
{
size_t v___x_1033_; size_t v___x_1034_; 
v___x_1033_ = ((size_t)1ULL);
v___x_1034_ = lean_usize_add(v_k_1018_, v___x_1033_);
v_as_1014_ = v___y_1029_;
v_k_1018_ = v___x_1034_;
goto _start;
}
else
{
lean_object* v___x_1036_; size_t v___x_1037_; size_t v___x_1038_; size_t v___x_1039_; 
v___x_1036_ = lean_array_uswap(v___y_1029_, v_i_1017_, v_k_1018_);
v___x_1037_ = ((size_t)1ULL);
v___x_1038_ = lean_usize_add(v_i_1017_, v___x_1037_);
v___x_1039_ = lean_usize_add(v_k_1018_, v___x_1037_);
v_as_1014_ = v___x_1036_;
v_i_1017_ = v___x_1038_;
v_k_1018_ = v___x_1039_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11___redArg___boxed(lean_object* v___x_1062_, lean_object* v___x_1063_, lean_object* v_as_1064_, lean_object* v_lo_1065_, lean_object* v_hi_1066_, lean_object* v_i_1067_, lean_object* v_k_1068_){
_start:
{
size_t v_lo_boxed_1069_; size_t v_hi_boxed_1070_; size_t v_i_boxed_1071_; size_t v_k_boxed_1072_; lean_object* v_res_1073_; 
v_lo_boxed_1069_ = lean_unbox_usize(v_lo_1065_);
lean_dec(v_lo_1065_);
v_hi_boxed_1070_ = lean_unbox_usize(v_hi_1066_);
lean_dec(v_hi_1066_);
v_i_boxed_1071_ = lean_unbox_usize(v_i_1067_);
lean_dec(v_i_1067_);
v_k_boxed_1072_ = lean_unbox_usize(v_k_1068_);
lean_dec(v_k_1068_);
v_res_1073_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11___redArg(v___x_1062_, v___x_1063_, v_as_1064_, v_lo_boxed_1069_, v_hi_boxed_1070_, v_i_boxed_1071_, v_k_boxed_1072_);
lean_dec(v___x_1063_);
lean_dec(v___x_1062_);
return v_res_1073_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__12(lean_object* v_as_1074_, size_t v_sz_1075_, size_t v_i_1076_, lean_object* v_b_1077_){
_start:
{
lean_object* v_a_1080_; uint8_t v___x_1084_; 
v___x_1084_ = lean_usize_dec_lt(v_i_1076_, v_sz_1075_);
if (v___x_1084_ == 0)
{
lean_object* v___x_1085_; 
v___x_1085_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1085_, 0, v_b_1077_);
return v___x_1085_;
}
else
{
lean_object* v_a_1086_; lean_object* v_fst_1087_; lean_object* v_snd_1088_; lean_object* v_fst_1089_; lean_object* v_snd_1090_; lean_object* v___x_1092_; uint8_t v_isShared_1093_; uint8_t v_isSharedCheck_1137_; 
v_a_1086_ = lean_array_uget_borrowed(v_as_1074_, v_i_1076_);
v_fst_1087_ = lean_ctor_get(v_a_1086_, 0);
v_snd_1088_ = lean_ctor_get(v_a_1086_, 1);
v_fst_1089_ = lean_ctor_get(v_b_1077_, 0);
v_snd_1090_ = lean_ctor_get(v_b_1077_, 1);
v_isSharedCheck_1137_ = !lean_is_exclusive(v_b_1077_);
if (v_isSharedCheck_1137_ == 0)
{
v___x_1092_ = v_b_1077_;
v_isShared_1093_ = v_isSharedCheck_1137_;
goto v_resetjp_1091_;
}
else
{
lean_inc(v_snd_1090_);
lean_inc(v_fst_1089_);
lean_dec(v_b_1077_);
v___x_1092_ = lean_box(0);
v_isShared_1093_ = v_isSharedCheck_1137_;
goto v_resetjp_1091_;
}
v_resetjp_1091_:
{
lean_object* v___x_1094_; lean_object* v___x_1095_; lean_object* v___x_1096_; uint8_t v___x_1097_; 
v___x_1094_ = lean_unsigned_to_nat(1u);
v___x_1095_ = lean_nat_sub(v_fst_1087_, v___x_1094_);
v___x_1096_ = lean_array_get_size(v_fst_1089_);
v___x_1097_ = lean_nat_dec_lt(v___x_1095_, v___x_1096_);
if (v___x_1097_ == 0)
{
lean_object* v___x_1099_; 
lean_dec(v___x_1095_);
if (v_isShared_1093_ == 0)
{
v___x_1099_ = v___x_1092_;
goto v_reusejp_1098_;
}
else
{
lean_object* v_reuseFailAlloc_1100_; 
v_reuseFailAlloc_1100_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1100_, 0, v_fst_1089_);
lean_ctor_set(v_reuseFailAlloc_1100_, 1, v_snd_1090_);
v___x_1099_ = v_reuseFailAlloc_1100_;
goto v_reusejp_1098_;
}
v_reusejp_1098_:
{
v_a_1080_ = v___x_1099_;
goto v___jp_1079_;
}
}
else
{
lean_object* v___x_1101_; lean_object* v___x_1102_; lean_object* v___x_1103_; lean_object* v___y_1105_; lean_object* v___x_1118_; uint8_t v___x_1119_; 
v___x_1101_ = lean_unsigned_to_nat(0u);
v___x_1102_ = lean_array_fget_borrowed(v_fst_1089_, v___x_1095_);
v___x_1103_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_leadingWhitespace(v___x_1102_);
v___x_1118_ = lean_array_get_size(v_snd_1088_);
v___x_1119_ = lean_nat_dec_eq(v___x_1118_, v___x_1101_);
if (v___x_1119_ == 0)
{
lean_object* v___x_1120_; lean_object* v___f_1121_; lean_object* v___y_1123_; lean_object* v___y_1124_; lean_object* v___x_1132_; lean_object* v___y_1134_; uint8_t v___x_1136_; 
v___x_1120_ = lean_box(v___x_1097_);
v___f_1121_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__12___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1121_, 0, v___x_1120_);
v___x_1132_ = lean_nat_sub(v___x_1118_, v___x_1094_);
v___x_1136_ = lean_nat_dec_le(v___x_1101_, v___x_1132_);
if (v___x_1136_ == 0)
{
lean_inc(v___x_1132_);
v___y_1134_ = v___x_1132_;
goto v___jp_1133_;
}
else
{
v___y_1134_ = v___x_1101_;
goto v___jp_1133_;
}
v___jp_1122_:
{
size_t v___x_1125_; lean_object* v___x_1126_; uint8_t v___x_1127_; 
v___x_1125_ = lean_usize_of_nat(v___x_1118_);
v___x_1126_ = lean_usize_to_nat(v___x_1125_);
v___x_1127_ = lean_nat_dec_eq(v___x_1126_, v___x_1118_);
lean_dec(v___x_1126_);
if (v___x_1127_ == 0)
{
lean_object* v___x_1128_; 
lean_inc(v_snd_1088_);
v___x_1128_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_1121_, v___x_1118_, v_snd_1088_, v___y_1123_, v___y_1124_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_1124_);
v___y_1105_ = v___x_1128_;
goto v___jp_1104_;
}
else
{
size_t v_lo_1129_; size_t v_hi_1130_; lean_object* v___x_1131_; 
lean_dec_ref(v___f_1121_);
v_lo_1129_ = lean_usize_of_nat(v___y_1123_);
lean_dec(v___y_1123_);
v_hi_1130_ = lean_usize_of_nat(v___y_1124_);
lean_dec(v___y_1124_);
lean_inc(v_snd_1088_);
v___x_1131_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11___redArg(v___x_1095_, v___x_1096_, v_snd_1088_, v_lo_1129_, v_hi_1130_, v_lo_1129_, v_lo_1129_);
v___y_1105_ = v___x_1131_;
goto v___jp_1104_;
}
}
v___jp_1133_:
{
uint8_t v___x_1135_; 
v___x_1135_ = lean_nat_dec_le(v___y_1134_, v___x_1132_);
if (v___x_1135_ == 0)
{
lean_dec(v___x_1132_);
lean_inc(v___y_1134_);
v___y_1123_ = v___y_1134_;
v___y_1124_ = v___y_1134_;
goto v___jp_1122_;
}
else
{
v___y_1123_ = v___y_1134_;
v___y_1124_ = v___x_1132_;
goto v___jp_1122_;
}
}
}
else
{
lean_inc(v_snd_1088_);
v___y_1105_ = v_snd_1088_;
goto v___jp_1104_;
}
v___jp_1104_:
{
size_t v_sz_1106_; size_t v___x_1107_; lean_object* v___x_1108_; lean_object* v___x_1109_; lean_object* v___x_1110_; lean_object* v___x_1111_; lean_object* v___x_1112_; lean_object* v___x_1113_; lean_object* v___x_1114_; lean_object* v___x_1116_; 
v_sz_1106_ = lean_array_size(v___y_1105_);
v___x_1107_ = ((size_t)0ULL);
v___x_1108_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__10(v___x_1103_, v___x_1095_, v___x_1096_, v_sz_1106_, v___x_1107_, v___y_1105_);
lean_inc(v___x_1095_);
v___x_1109_ = l_Array_extract___redArg(v_fst_1089_, v___x_1101_, v___x_1095_);
v___x_1110_ = l_Array_append___redArg(v___x_1109_, v___x_1108_);
v___x_1111_ = l_Array_extract___redArg(v_fst_1089_, v___x_1095_, v___x_1096_);
lean_dec(v_fst_1089_);
v___x_1112_ = l_Array_append___redArg(v___x_1110_, v___x_1111_);
lean_dec_ref(v___x_1111_);
v___x_1113_ = lean_array_get_size(v___x_1108_);
lean_dec_ref(v___x_1108_);
v___x_1114_ = lean_nat_add(v_snd_1090_, v___x_1113_);
lean_dec(v_snd_1090_);
if (v_isShared_1093_ == 0)
{
lean_ctor_set(v___x_1092_, 1, v___x_1114_);
lean_ctor_set(v___x_1092_, 0, v___x_1112_);
v___x_1116_ = v___x_1092_;
goto v_reusejp_1115_;
}
else
{
lean_object* v_reuseFailAlloc_1117_; 
v_reuseFailAlloc_1117_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1117_, 0, v___x_1112_);
lean_ctor_set(v_reuseFailAlloc_1117_, 1, v___x_1114_);
v___x_1116_ = v_reuseFailAlloc_1117_;
goto v_reusejp_1115_;
}
v_reusejp_1115_:
{
v_a_1080_ = v___x_1116_;
goto v___jp_1079_;
}
}
}
}
}
v___jp_1079_:
{
size_t v___x_1081_; size_t v___x_1082_; 
v___x_1081_ = ((size_t)1ULL);
v___x_1082_ = lean_usize_add(v_i_1076_, v___x_1081_);
v_i_1076_ = v___x_1082_;
v_b_1077_ = v_a_1080_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__12___boxed(lean_object* v_as_1138_, lean_object* v_sz_1139_, lean_object* v_i_1140_, lean_object* v_b_1141_, lean_object* v___y_1142_){
_start:
{
size_t v_sz_boxed_1143_; size_t v_i_boxed_1144_; lean_object* v_res_1145_; 
v_sz_boxed_1143_ = lean_unbox_usize(v_sz_1139_);
lean_dec(v_sz_1139_);
v_i_boxed_1144_ = lean_unbox_usize(v_i_1140_);
lean_dec(v_i_1140_);
v_res_1145_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__12(v_as_1138_, v_sz_boxed_1143_, v_i_boxed_1144_, v_b_1141_);
lean_dec_ref(v_as_1138_);
return v_res_1145_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__3(void){
_start:
{
lean_object* v___x_1149_; lean_object* v___x_1150_; lean_object* v___x_1151_; 
v___x_1149_ = lean_box(0);
v___x_1150_ = lean_unsigned_to_nat(16u);
v___x_1151_ = lean_mk_array(v___x_1150_, v___x_1149_);
return v___x_1151_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__4(void){
_start:
{
lean_object* v___x_1152_; lean_object* v___x_1153_; lean_object* v___x_1154_; 
v___x_1152_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__3);
v___x_1153_ = lean_unsigned_to_nat(0u);
v___x_1154_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1154_, 0, v___x_1153_);
lean_ctor_set(v___x_1154_, 1, v___x_1152_);
return v___x_1154_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18(lean_object* v_as_1163_, size_t v_sz_1164_, size_t v_i_1165_, lean_object* v_b_1166_){
_start:
{
lean_object* v_a_1169_; uint8_t v___x_1173_; 
v___x_1173_ = lean_usize_dec_lt(v_i_1165_, v_sz_1164_);
if (v___x_1173_ == 0)
{
lean_object* v___x_1174_; 
v___x_1174_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1174_, 0, v_b_1166_);
return v___x_1174_;
}
else
{
lean_object* v_a_1175_; lean_object* v_snd_1176_; lean_object* v_fst_1177_; lean_object* v_snd_1178_; lean_object* v___x_1180_; uint8_t v_isShared_1181_; uint8_t v_isSharedCheck_1292_; 
v_a_1175_ = lean_array_uget_borrowed(v_as_1163_, v_i_1165_);
v_snd_1176_ = lean_ctor_get(v_a_1175_, 1);
lean_inc(v_snd_1176_);
v_fst_1177_ = lean_ctor_get(v_snd_1176_, 0);
v_snd_1178_ = lean_ctor_get(v_snd_1176_, 1);
v_isSharedCheck_1292_ = !lean_is_exclusive(v_snd_1176_);
if (v_isSharedCheck_1292_ == 0)
{
v___x_1180_ = v_snd_1176_;
v_isShared_1181_ = v_isSharedCheck_1292_;
goto v_resetjp_1179_;
}
else
{
lean_inc(v_snd_1178_);
lean_inc(v_fst_1177_);
lean_dec(v_snd_1176_);
v___x_1180_ = lean_box(0);
v_isShared_1181_ = v_isSharedCheck_1292_;
goto v_resetjp_1179_;
}
v_resetjp_1179_:
{
lean_object* v___f_1182_; lean_object* v___x_1183_; lean_object* v___y_1185_; lean_object* v___y_1186_; lean_object* v___y_1187_; lean_object* v___x_1197_; lean_object* v___x_1198_; size_t v_sz_1199_; size_t v___x_1200_; lean_object* v___x_1201_; 
v___f_1182_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__0));
v___x_1183_ = lean_box(0);
v___x_1197_ = lean_unsigned_to_nat(0u);
v___x_1198_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__4, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__4_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__4);
v_sz_1199_ = lean_array_size(v_snd_1178_);
v___x_1200_ = ((size_t)0ULL);
v___x_1201_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__6(v_snd_1178_, v_sz_1199_, v___x_1200_, v___x_1198_);
if (lean_ptr_tag(v___x_1201_) == 0)
{
lean_object* v_a_1202_; lean_object* v___x_1203_; 
v_a_1202_ = lean_ctor_get(v___x_1201_, 0);
lean_inc(v_a_1202_);
lean_dec_ref_known(v___x_1201_, 1);
v___x_1203_ = l_IO_FS_readFile(v_fst_1177_);
if (lean_ptr_tag(v___x_1203_) == 0)
{
lean_object* v_a_1204_; lean_object* v___x_1205_; lean_object* v___x_1206_; lean_object* v_size_1207_; lean_object* v_buckets_1208_; lean_object* v___x_1209_; lean_object* v___x_1210_; lean_object* v___x_1211_; size_t v_sz_1212_; lean_object* v___x_1213_; lean_object* v___y_1215_; lean_object* v___y_1216_; lean_object* v___y_1243_; lean_object* v___y_1244_; lean_object* v___y_1245_; lean_object* v___y_1246_; lean_object* v___y_1247_; lean_object* v___y_1256_; lean_object* v___y_1257_; lean_object* v___y_1258_; lean_object* v___y_1259_; lean_object* v___y_1260_; lean_object* v___y_1263_; lean_object* v___x_1269_; lean_object* v___x_1270_; uint8_t v___x_1271_; 
lean_dec(v_snd_1178_);
v_a_1204_ = lean_ctor_get(v___x_1203_, 0);
lean_inc_n(v_a_1204_, 2);
lean_dec_ref_known(v___x_1203_, 1);
v___x_1205_ = lean_string_utf8_byte_size(v_a_1204_);
v___x_1206_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1206_, 0, v_a_1204_);
lean_ctor_set(v___x_1206_, 1, v___x_1197_);
lean_ctor_set(v___x_1206_, 2, v___x_1205_);
v_size_1207_ = lean_ctor_get(v_a_1202_, 0);
lean_inc(v_size_1207_);
v_buckets_1208_ = lean_ctor_get(v_a_1202_, 1);
lean_inc_ref(v_buckets_1208_);
lean_dec(v_a_1202_);
v___x_1209_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__7___closed__0, &l_String_Slice_splitToSubslice___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__7___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__7___closed__0);
v___x_1210_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__5));
v___x_1211_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__8___redArg(v_a_1204_, v___x_1206_, v___x_1205_, v___x_1209_, v___x_1210_);
lean_dec_ref_known(v___x_1206_, 3);
v_sz_1212_ = lean_array_size(v___x_1211_);
v___x_1213_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__9(v_sz_1212_, v___x_1200_, v___x_1211_);
v___x_1269_ = lean_mk_empty_array_with_capacity(v_size_1207_);
lean_dec(v_size_1207_);
v___x_1270_ = lean_array_get_size(v_buckets_1208_);
v___x_1271_ = lean_nat_dec_lt(v___x_1197_, v___x_1270_);
if (v___x_1271_ == 0)
{
lean_dec_ref(v_buckets_1208_);
v___y_1263_ = v___x_1269_;
goto v___jp_1262_;
}
else
{
size_t v___x_1272_; lean_object* v___x_1273_; 
v___x_1272_ = lean_usize_of_nat(v___x_1270_);
v___x_1273_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__16(v_buckets_1208_, v___x_1200_, v___x_1272_, v___x_1269_);
lean_dec_ref(v_buckets_1208_);
v___y_1263_ = v___x_1273_;
goto v___jp_1262_;
}
v___jp_1214_:
{
lean_object* v___x_1218_; 
if (v_isShared_1181_ == 0)
{
lean_ctor_set(v___x_1180_, 1, v___x_1197_);
lean_ctor_set(v___x_1180_, 0, v___x_1213_);
v___x_1218_ = v___x_1180_;
goto v_reusejp_1217_;
}
else
{
lean_object* v_reuseFailAlloc_1241_; 
v_reuseFailAlloc_1241_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1241_, 0, v___x_1213_);
lean_ctor_set(v_reuseFailAlloc_1241_, 1, v___x_1197_);
v___x_1218_ = v_reuseFailAlloc_1241_;
goto v_reusejp_1217_;
}
v_reusejp_1217_:
{
size_t v_sz_1219_; lean_object* v___x_1220_; 
v_sz_1219_ = lean_array_size(v___y_1216_);
v___x_1220_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__12(v___y_1216_, v_sz_1219_, v___x_1200_, v___x_1218_);
lean_dec_ref(v___y_1216_);
if (lean_ptr_tag(v___x_1220_) == 0)
{
lean_object* v_a_1221_; lean_object* v_fst_1222_; lean_object* v_snd_1223_; uint8_t v___x_1224_; 
v_a_1221_ = lean_ctor_get(v___x_1220_, 0);
lean_inc(v_a_1221_);
lean_dec_ref_known(v___x_1220_, 1);
v_fst_1222_ = lean_ctor_get(v_a_1221_, 0);
lean_inc(v_fst_1222_);
v_snd_1223_ = lean_ctor_get(v_a_1221_, 1);
lean_inc(v_snd_1223_);
lean_dec(v_a_1221_);
v___x_1224_ = lean_nat_dec_lt(v___x_1197_, v_snd_1223_);
if (v___x_1224_ == 0)
{
lean_dec(v_snd_1223_);
lean_dec(v_fst_1222_);
lean_dec(v_fst_1177_);
v_a_1169_ = v___x_1183_;
goto v___jp_1168_;
}
else
{
lean_object* v___x_1225_; lean_object* v___x_1226_; lean_object* v___x_1227_; lean_object* v___x_1228_; lean_object* v___x_1229_; uint8_t v___x_1230_; 
v___x_1225_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__6));
v___x_1226_ = l_Nat_reprFast(v_snd_1223_);
v___x_1227_ = lean_string_append(v___x_1225_, v___x_1226_);
lean_dec_ref(v___x_1226_);
v___x_1228_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__7));
v___x_1229_ = lean_string_append(v___x_1227_, v___x_1228_);
v___x_1230_ = lean_nat_dec_eq(v_snd_1223_, v___y_1215_);
lean_dec(v_snd_1223_);
if (v___x_1230_ == 0)
{
lean_object* v___x_1231_; 
v___x_1231_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__8));
v___y_1185_ = v_fst_1222_;
v___y_1186_ = v___x_1229_;
v___y_1187_ = v___x_1231_;
goto v___jp_1184_;
}
else
{
lean_object* v___x_1232_; 
v___x_1232_ = ((lean_object*)(l_Lake_BuiltinLint_instInhabitedExceptionRecord_default___closed__0));
v___y_1185_ = v_fst_1222_;
v___y_1186_ = v___x_1229_;
v___y_1187_ = v___x_1232_;
goto v___jp_1184_;
}
}
}
else
{
lean_object* v_a_1233_; lean_object* v___x_1235_; uint8_t v_isShared_1236_; uint8_t v_isSharedCheck_1240_; 
lean_dec(v_fst_1177_);
v_a_1233_ = lean_ctor_get(v___x_1220_, 0);
v_isSharedCheck_1240_ = !lean_is_exclusive(v___x_1220_);
if (v_isSharedCheck_1240_ == 0)
{
v___x_1235_ = v___x_1220_;
v_isShared_1236_ = v_isSharedCheck_1240_;
goto v_resetjp_1234_;
}
else
{
lean_inc(v_a_1233_);
lean_dec(v___x_1220_);
v___x_1235_ = lean_box(0);
v_isShared_1236_ = v_isSharedCheck_1240_;
goto v_resetjp_1234_;
}
v_resetjp_1234_:
{
lean_object* v___x_1238_; 
if (v_isShared_1236_ == 0)
{
v___x_1238_ = v___x_1235_;
goto v_reusejp_1237_;
}
else
{
lean_object* v_reuseFailAlloc_1239_; 
v_reuseFailAlloc_1239_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1239_, 0, v_a_1233_);
v___x_1238_ = v_reuseFailAlloc_1239_;
goto v_reusejp_1237_;
}
v_reusejp_1237_:
{
return v___x_1238_;
}
}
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
v___x_1251_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_1182_, v___y_1246_, v___y_1244_, v___y_1245_, v___y_1247_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_1247_);
lean_dec(v___y_1246_);
v___y_1215_ = v___y_1243_;
v___y_1216_ = v___x_1251_;
goto v___jp_1214_;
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
v___y_1215_ = v___y_1243_;
v___y_1216_ = v___x_1254_;
goto v___jp_1214_;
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
v___x_1266_ = lean_nat_dec_eq(v___x_1265_, v___x_1197_);
if (v___x_1266_ == 0)
{
lean_object* v___x_1267_; uint8_t v___x_1268_; 
v___x_1267_ = lean_nat_sub(v___x_1265_, v___x_1264_);
v___x_1268_ = lean_nat_dec_le(v___x_1197_, v___x_1267_);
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
v___y_1260_ = v___x_1197_;
goto v___jp_1255_;
}
}
else
{
v___y_1215_ = v___x_1264_;
v___y_1216_ = v___y_1263_;
goto v___jp_1214_;
}
}
}
else
{
lean_object* v___x_1274_; lean_object* v___x_1275_; lean_object* v___x_1276_; lean_object* v___x_1277_; lean_object* v___x_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; lean_object* v___x_1282_; lean_object* v___x_1283_; 
lean_dec_ref_known(v___x_1203_, 1);
lean_dec(v_a_1202_);
lean_del_object(v___x_1180_);
v___x_1274_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__9));
v___x_1275_ = lean_string_append(v___x_1274_, v_fst_1177_);
lean_dec(v_fst_1177_);
v___x_1276_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__10));
v___x_1277_ = lean_string_append(v___x_1275_, v___x_1276_);
v___x_1278_ = lean_array_get_size(v_snd_1178_);
lean_dec(v_snd_1178_);
v___x_1279_ = l_Nat_reprFast(v___x_1278_);
v___x_1280_ = lean_string_append(v___x_1277_, v___x_1279_);
lean_dec_ref(v___x_1279_);
v___x_1281_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__11));
v___x_1282_ = lean_string_append(v___x_1280_, v___x_1281_);
v___x_1283_ = l_IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17(v___x_1282_);
if (lean_ptr_tag(v___x_1283_) == 0)
{
lean_dec_ref_known(v___x_1283_, 1);
v_a_1169_ = v___x_1183_;
goto v___jp_1168_;
}
else
{
return v___x_1283_;
}
}
}
else
{
lean_object* v_a_1284_; lean_object* v___x_1286_; uint8_t v_isShared_1287_; uint8_t v_isSharedCheck_1291_; 
lean_del_object(v___x_1180_);
lean_dec(v_snd_1178_);
lean_dec(v_fst_1177_);
v_a_1284_ = lean_ctor_get(v___x_1201_, 0);
v_isSharedCheck_1291_ = !lean_is_exclusive(v___x_1201_);
if (v_isSharedCheck_1291_ == 0)
{
v___x_1286_ = v___x_1201_;
v_isShared_1287_ = v_isSharedCheck_1291_;
goto v_resetjp_1285_;
}
else
{
lean_inc(v_a_1284_);
lean_dec(v___x_1201_);
v___x_1286_ = lean_box(0);
v_isShared_1287_ = v_isSharedCheck_1291_;
goto v_resetjp_1285_;
}
v_resetjp_1285_:
{
lean_object* v___x_1289_; 
if (v_isShared_1287_ == 0)
{
v___x_1289_ = v___x_1286_;
goto v_reusejp_1288_;
}
else
{
lean_object* v_reuseFailAlloc_1290_; 
v_reuseFailAlloc_1290_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1290_, 0, v_a_1284_);
v___x_1289_ = v_reuseFailAlloc_1290_;
goto v_reusejp_1288_;
}
v_reusejp_1288_:
{
return v___x_1289_;
}
}
}
v___jp_1184_:
{
lean_object* v___x_1188_; lean_object* v___x_1189_; lean_object* v___x_1190_; lean_object* v___x_1191_; lean_object* v___x_1192_; 
v___x_1188_ = lean_string_append(v___y_1186_, v___y_1187_);
v___x_1189_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__1));
v___x_1190_ = lean_string_append(v___x_1188_, v___x_1189_);
v___x_1191_ = lean_string_append(v___x_1190_, v_fst_1177_);
v___x_1192_ = l_IO_println___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__13(v___x_1191_);
if (lean_ptr_tag(v___x_1192_) == 0)
{
lean_object* v___x_1193_; lean_object* v___x_1194_; lean_object* v___x_1195_; lean_object* v___x_1196_; 
lean_dec_ref_known(v___x_1192_, 1);
v___x_1193_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__2));
v___x_1194_ = lean_array_to_list(v___y_1185_);
v___x_1195_ = l_String_intercalate(v___x_1193_, v___x_1194_);
v___x_1196_ = l_IO_FS_writeFile(v_fst_1177_, v___x_1195_);
lean_dec_ref(v___x_1195_);
lean_dec(v_fst_1177_);
if (lean_ptr_tag(v___x_1196_) == 0)
{
lean_dec_ref_known(v___x_1196_, 1);
v_a_1169_ = v___x_1183_;
goto v___jp_1168_;
}
else
{
return v___x_1196_;
}
}
else
{
lean_dec(v___y_1185_);
lean_dec(v_fst_1177_);
return v___x_1192_;
}
}
}
}
v___jp_1168_:
{
size_t v___x_1170_; size_t v___x_1171_; 
v___x_1170_ = ((size_t)1ULL);
v___x_1171_ = lean_usize_add(v_i_1165_, v___x_1170_);
v_i_1165_ = v___x_1171_;
v_b_1166_ = v_a_1169_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___boxed(lean_object* v_as_1293_, lean_object* v_sz_1294_, lean_object* v_i_1295_, lean_object* v_b_1296_, lean_object* v___y_1297_){
_start:
{
size_t v_sz_boxed_1298_; size_t v_i_boxed_1299_; lean_object* v_res_1300_; 
v_sz_boxed_1298_ = lean_unbox_usize(v_sz_1294_);
lean_dec(v_sz_1294_);
v_i_boxed_1299_ = lean_unbox_usize(v_i_1295_);
lean_dec(v_i_1295_);
v_res_1300_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18(v_as_1293_, v_sz_boxed_1298_, v_i_boxed_1299_, v_b_1296_);
lean_dec_ref(v_as_1293_);
return v_res_1300_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__2___redArg(lean_object* v_a_1301_, lean_object* v_x_1302_){
_start:
{
if (!lean_is_scalar(v_x_1302_))
{
lean_object* v_key_1304_; lean_object* v_tail_1305_; uint8_t v___x_1306_; 
v_key_1304_ = lean_ctor_get(v_x_1302_, 0);
v_tail_1305_ = lean_ctor_get(v_x_1302_, 2);
v___x_1306_ = lean_string_dec_eq(v_key_1304_, v_a_1301_);
if (v___x_1306_ == 0)
{
v_x_1302_ = v_tail_1305_;
goto _start;
}
else
{
return v___x_1306_;
}
}
else
{
uint8_t v___x_1303_; 
v___x_1303_ = 0;
return v___x_1303_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__2___redArg___boxed(lean_object* v_a_1308_, lean_object* v_x_1309_){
_start:
{
uint8_t v_res_1310_; lean_object* v_r_1311_; 
v_res_1310_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__2___redArg(v_a_1308_, v_x_1309_);
lean_dec(v_x_1309_);
lean_dec_ref(v_a_1308_);
v_r_1311_ = lean_box(v_res_1310_);
return v_r_1311_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__4___redArg(lean_object* v_a_1312_, lean_object* v_b_1313_, lean_object* v_x_1314_){
_start:
{
if (!lean_is_scalar(v_x_1314_))
{
lean_object* v_key_1315_; lean_object* v_value_1316_; lean_object* v_tail_1317_; lean_object* v___x_1319_; uint8_t v_isShared_1320_; uint8_t v_isSharedCheck_1329_; 
v_key_1315_ = lean_ctor_get(v_x_1314_, 0);
v_value_1316_ = lean_ctor_get(v_x_1314_, 1);
v_tail_1317_ = lean_ctor_get(v_x_1314_, 2);
v_isSharedCheck_1329_ = !lean_is_exclusive(v_x_1314_);
if (v_isSharedCheck_1329_ == 0)
{
v___x_1319_ = v_x_1314_;
v_isShared_1320_ = v_isSharedCheck_1329_;
goto v_resetjp_1318_;
}
else
{
lean_inc(v_tail_1317_);
lean_inc(v_value_1316_);
lean_inc(v_key_1315_);
lean_dec(v_x_1314_);
v___x_1319_ = lean_box(0);
v_isShared_1320_ = v_isSharedCheck_1329_;
goto v_resetjp_1318_;
}
v_resetjp_1318_:
{
uint8_t v___x_1321_; 
v___x_1321_ = lean_string_dec_eq(v_key_1315_, v_a_1312_);
if (v___x_1321_ == 0)
{
lean_object* v___x_1322_; lean_object* v___x_1324_; 
v___x_1322_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__4___redArg(v_a_1312_, v_b_1313_, v_tail_1317_);
if (v_isShared_1320_ == 0)
{
lean_ctor_set(v___x_1319_, 2, v___x_1322_);
v___x_1324_ = v___x_1319_;
goto v_reusejp_1323_;
}
else
{
lean_object* v_reuseFailAlloc_1325_; 
v_reuseFailAlloc_1325_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1325_, 0, v_key_1315_);
lean_ctor_set(v_reuseFailAlloc_1325_, 1, v_value_1316_);
lean_ctor_set(v_reuseFailAlloc_1325_, 2, v___x_1322_);
v___x_1324_ = v_reuseFailAlloc_1325_;
goto v_reusejp_1323_;
}
v_reusejp_1323_:
{
return v___x_1324_;
}
}
else
{
lean_object* v___x_1327_; 
lean_dec(v_value_1316_);
lean_dec(v_key_1315_);
if (v_isShared_1320_ == 0)
{
lean_ctor_set(v___x_1319_, 1, v_b_1313_);
lean_ctor_set(v___x_1319_, 0, v_a_1312_);
v___x_1327_ = v___x_1319_;
goto v_reusejp_1326_;
}
else
{
lean_object* v_reuseFailAlloc_1328_; 
v_reuseFailAlloc_1328_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1328_, 0, v_a_1312_);
lean_ctor_set(v_reuseFailAlloc_1328_, 1, v_b_1313_);
lean_ctor_set(v_reuseFailAlloc_1328_, 2, v_tail_1317_);
v___x_1327_ = v_reuseFailAlloc_1328_;
goto v_reusejp_1326_;
}
v_reusejp_1326_:
{
return v___x_1327_;
}
}
}
}
else
{
lean_dec(v_b_1313_);
lean_dec_ref(v_a_1312_);
return v_x_1314_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__3_spec__5_spec__26___redArg(lean_object* v_x_1330_, lean_object* v_x_1331_){
_start:
{
if (!lean_is_scalar(v_x_1331_))
{
lean_object* v_key_1332_; lean_object* v_value_1333_; lean_object* v_tail_1334_; lean_object* v___x_1336_; uint8_t v_isShared_1337_; uint8_t v_isSharedCheck_1357_; 
v_key_1332_ = lean_ctor_get(v_x_1331_, 0);
v_value_1333_ = lean_ctor_get(v_x_1331_, 1);
v_tail_1334_ = lean_ctor_get(v_x_1331_, 2);
v_isSharedCheck_1357_ = !lean_is_exclusive(v_x_1331_);
if (v_isSharedCheck_1357_ == 0)
{
v___x_1336_ = v_x_1331_;
v_isShared_1337_ = v_isSharedCheck_1357_;
goto v_resetjp_1335_;
}
else
{
lean_inc(v_tail_1334_);
lean_inc(v_value_1333_);
lean_inc(v_key_1332_);
lean_dec(v_x_1331_);
v___x_1336_ = lean_box(0);
v_isShared_1337_ = v_isSharedCheck_1357_;
goto v_resetjp_1335_;
}
v_resetjp_1335_:
{
lean_object* v___x_1338_; uint64_t v___x_1339_; uint64_t v___x_1340_; uint64_t v___x_1341_; uint64_t v_fold_1342_; uint64_t v___x_1343_; uint64_t v___x_1344_; uint64_t v___x_1345_; size_t v___x_1346_; size_t v___x_1347_; size_t v___x_1348_; size_t v___x_1349_; size_t v___x_1350_; lean_object* v___x_1351_; lean_object* v___x_1353_; 
v___x_1338_ = lean_array_get_size(v_x_1330_);
v___x_1339_ = lean_string_hash(v_key_1332_);
v___x_1340_ = 32ULL;
v___x_1341_ = lean_uint64_shift_right(v___x_1339_, v___x_1340_);
v_fold_1342_ = lean_uint64_xor(v___x_1339_, v___x_1341_);
v___x_1343_ = 16ULL;
v___x_1344_ = lean_uint64_shift_right(v_fold_1342_, v___x_1343_);
v___x_1345_ = lean_uint64_xor(v_fold_1342_, v___x_1344_);
v___x_1346_ = lean_uint64_to_usize(v___x_1345_);
v___x_1347_ = lean_usize_of_nat(v___x_1338_);
v___x_1348_ = ((size_t)1ULL);
v___x_1349_ = lean_usize_sub(v___x_1347_, v___x_1348_);
v___x_1350_ = lean_usize_land(v___x_1346_, v___x_1349_);
v___x_1351_ = lean_array_uget_borrowed(v_x_1330_, v___x_1350_);
lean_inc(v___x_1351_);
if (v_isShared_1337_ == 0)
{
lean_ctor_set(v___x_1336_, 2, v___x_1351_);
v___x_1353_ = v___x_1336_;
goto v_reusejp_1352_;
}
else
{
lean_object* v_reuseFailAlloc_1356_; 
v_reuseFailAlloc_1356_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1356_, 0, v_key_1332_);
lean_ctor_set(v_reuseFailAlloc_1356_, 1, v_value_1333_);
lean_ctor_set(v_reuseFailAlloc_1356_, 2, v___x_1351_);
v___x_1353_ = v_reuseFailAlloc_1356_;
goto v_reusejp_1352_;
}
v_reusejp_1352_:
{
lean_object* v___x_1354_; 
v___x_1354_ = lean_array_uset(v_x_1330_, v___x_1350_, v___x_1353_);
v_x_1330_ = v___x_1354_;
v_x_1331_ = v_tail_1334_;
goto _start;
}
}
}
else
{
return v_x_1330_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__3_spec__5___redArg(lean_object* v_i_1358_, lean_object* v_source_1359_, lean_object* v_target_1360_){
_start:
{
lean_object* v___x_1361_; uint8_t v___x_1362_; 
v___x_1361_ = lean_array_get_size(v_source_1359_);
v___x_1362_ = lean_nat_dec_lt(v_i_1358_, v___x_1361_);
if (v___x_1362_ == 0)
{
lean_dec_ref(v_source_1359_);
lean_dec(v_i_1358_);
return v_target_1360_;
}
else
{
lean_object* v_xs_1363_; lean_object* v_es_1364_; lean_object* v___x_1365_; lean_object* v_source_1366_; lean_object* v_target_1367_; lean_object* v___x_1368_; lean_object* v___x_1369_; 
v_xs_1363_ = lean_ensure_exclusive_array(v_source_1359_);
v_es_1364_ = lean_array_fget_borrowed(v_xs_1363_, v_i_1358_);
v___x_1365_ = lean_box(0);
v_source_1366_ = lean_array_fset_exclusive_no_dec(v_xs_1363_, v_i_1358_, v___x_1365_);
v_target_1367_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__3_spec__5_spec__26___redArg(v_target_1360_, v_es_1364_);
v___x_1368_ = lean_unsigned_to_nat(1u);
v___x_1369_ = lean_nat_add(v_i_1358_, v___x_1368_);
lean_dec(v_i_1358_);
v_i_1358_ = v___x_1369_;
v_source_1359_ = v_source_1366_;
v_target_1360_ = v_target_1367_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__3___redArg(lean_object* v_data_1371_){
_start:
{
lean_object* v___x_1372_; lean_object* v___x_1373_; lean_object* v_nbuckets_1374_; lean_object* v___x_1375_; lean_object* v___x_1376_; lean_object* v___x_1377_; lean_object* v___x_1378_; lean_object* v___x_1379_; 
v___x_1372_ = lean_array_get_size(v_data_1371_);
v___x_1373_ = lean_unsigned_to_nat(2u);
v_nbuckets_1374_ = lean_nat_mul(v___x_1372_, v___x_1373_);
v___x_1375_ = lean_unsigned_to_nat(0u);
v___x_1376_ = lean_box(0);
v___x_1377_ = lean_mk_array(v_nbuckets_1374_, v___x_1376_);
v___x_1378_ = lean_array_propagate_mark(v_data_1371_, v___x_1377_);
v___x_1379_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__3_spec__5___redArg(v___x_1375_, v_data_1371_, v___x_1378_);
return v___x_1379_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1___redArg(lean_object* v_m_1380_, lean_object* v_a_1381_, lean_object* v_b_1382_){
_start:
{
lean_object* v_size_1383_; lean_object* v_buckets_1384_; lean_object* v___x_1386_; uint8_t v_isShared_1387_; uint8_t v_isSharedCheck_1427_; 
v_size_1383_ = lean_ctor_get(v_m_1380_, 0);
v_buckets_1384_ = lean_ctor_get(v_m_1380_, 1);
v_isSharedCheck_1427_ = !lean_is_exclusive(v_m_1380_);
if (v_isSharedCheck_1427_ == 0)
{
v___x_1386_ = v_m_1380_;
v_isShared_1387_ = v_isSharedCheck_1427_;
goto v_resetjp_1385_;
}
else
{
lean_inc(v_buckets_1384_);
lean_inc(v_size_1383_);
lean_dec(v_m_1380_);
v___x_1386_ = lean_box(0);
v_isShared_1387_ = v_isSharedCheck_1427_;
goto v_resetjp_1385_;
}
v_resetjp_1385_:
{
lean_object* v___x_1388_; uint64_t v___x_1389_; uint64_t v___x_1390_; uint64_t v___x_1391_; uint64_t v_fold_1392_; uint64_t v___x_1393_; uint64_t v___x_1394_; uint64_t v___x_1395_; size_t v___x_1396_; size_t v___x_1397_; size_t v___x_1398_; size_t v___x_1399_; size_t v___x_1400_; lean_object* v_bkt_1401_; uint8_t v___x_1402_; 
v___x_1388_ = lean_array_get_size(v_buckets_1384_);
v___x_1389_ = lean_string_hash(v_a_1381_);
v___x_1390_ = 32ULL;
v___x_1391_ = lean_uint64_shift_right(v___x_1389_, v___x_1390_);
v_fold_1392_ = lean_uint64_xor(v___x_1389_, v___x_1391_);
v___x_1393_ = 16ULL;
v___x_1394_ = lean_uint64_shift_right(v_fold_1392_, v___x_1393_);
v___x_1395_ = lean_uint64_xor(v_fold_1392_, v___x_1394_);
v___x_1396_ = lean_uint64_to_usize(v___x_1395_);
v___x_1397_ = lean_usize_of_nat(v___x_1388_);
v___x_1398_ = ((size_t)1ULL);
v___x_1399_ = lean_usize_sub(v___x_1397_, v___x_1398_);
v___x_1400_ = lean_usize_land(v___x_1396_, v___x_1399_);
v_bkt_1401_ = lean_array_uget_borrowed(v_buckets_1384_, v___x_1400_);
v___x_1402_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__2___redArg(v_a_1381_, v_bkt_1401_);
if (v___x_1402_ == 0)
{
lean_object* v___x_1403_; lean_object* v_size_x27_1404_; lean_object* v___x_1405_; lean_object* v_buckets_x27_1406_; lean_object* v___x_1407_; lean_object* v___x_1408_; lean_object* v___x_1409_; lean_object* v___x_1410_; lean_object* v___x_1411_; uint8_t v___x_1412_; 
v___x_1403_ = lean_unsigned_to_nat(1u);
v_size_x27_1404_ = lean_nat_add(v_size_1383_, v___x_1403_);
lean_dec(v_size_1383_);
lean_inc(v_bkt_1401_);
v___x_1405_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1405_, 0, v_a_1381_);
lean_ctor_set(v___x_1405_, 1, v_b_1382_);
lean_ctor_set(v___x_1405_, 2, v_bkt_1401_);
v_buckets_x27_1406_ = lean_array_uset(v_buckets_1384_, v___x_1400_, v___x_1405_);
v___x_1407_ = lean_unsigned_to_nat(4u);
v___x_1408_ = lean_nat_mul(v_size_x27_1404_, v___x_1407_);
v___x_1409_ = lean_unsigned_to_nat(3u);
v___x_1410_ = lean_nat_div(v___x_1408_, v___x_1409_);
lean_dec(v___x_1408_);
v___x_1411_ = lean_array_get_size(v_buckets_x27_1406_);
v___x_1412_ = lean_nat_dec_le(v___x_1410_, v___x_1411_);
lean_dec(v___x_1410_);
if (v___x_1412_ == 0)
{
lean_object* v_val_1413_; lean_object* v___x_1415_; 
v_val_1413_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__3___redArg(v_buckets_x27_1406_);
if (v_isShared_1387_ == 0)
{
lean_ctor_set(v___x_1386_, 1, v_val_1413_);
lean_ctor_set(v___x_1386_, 0, v_size_x27_1404_);
v___x_1415_ = v___x_1386_;
goto v_reusejp_1414_;
}
else
{
lean_object* v_reuseFailAlloc_1416_; 
v_reuseFailAlloc_1416_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1416_, 0, v_size_x27_1404_);
lean_ctor_set(v_reuseFailAlloc_1416_, 1, v_val_1413_);
v___x_1415_ = v_reuseFailAlloc_1416_;
goto v_reusejp_1414_;
}
v_reusejp_1414_:
{
return v___x_1415_;
}
}
else
{
lean_object* v___x_1418_; 
if (v_isShared_1387_ == 0)
{
lean_ctor_set(v___x_1386_, 1, v_buckets_x27_1406_);
lean_ctor_set(v___x_1386_, 0, v_size_x27_1404_);
v___x_1418_ = v___x_1386_;
goto v_reusejp_1417_;
}
else
{
lean_object* v_reuseFailAlloc_1419_; 
v_reuseFailAlloc_1419_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1419_, 0, v_size_x27_1404_);
lean_ctor_set(v_reuseFailAlloc_1419_, 1, v_buckets_x27_1406_);
v___x_1418_ = v_reuseFailAlloc_1419_;
goto v_reusejp_1417_;
}
v_reusejp_1417_:
{
return v___x_1418_;
}
}
}
else
{
lean_object* v___x_1420_; lean_object* v_buckets_x27_1421_; lean_object* v___x_1422_; lean_object* v___x_1423_; lean_object* v___x_1425_; 
lean_inc(v_bkt_1401_);
v___x_1420_ = lean_box(0);
v_buckets_x27_1421_ = lean_array_uset(v_buckets_1384_, v___x_1400_, v___x_1420_);
v___x_1422_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__4___redArg(v_a_1381_, v_b_1382_, v_bkt_1401_);
v___x_1423_ = lean_array_uset(v_buckets_x27_1421_, v___x_1400_, v___x_1422_);
if (v_isShared_1387_ == 0)
{
lean_ctor_set(v___x_1386_, 1, v___x_1423_);
v___x_1425_ = v___x_1386_;
goto v_reusejp_1424_;
}
else
{
lean_object* v_reuseFailAlloc_1426_; 
v_reuseFailAlloc_1426_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1426_, 0, v_size_1383_);
lean_ctor_set(v_reuseFailAlloc_1426_, 1, v___x_1423_);
v___x_1425_ = v_reuseFailAlloc_1426_;
goto v_reusejp_1424_;
}
v_reusejp_1424_:
{
return v___x_1425_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__0_spec__0___redArg(lean_object* v_a_1428_, lean_object* v_fallback_1429_, lean_object* v_x_1430_){
_start:
{
if (!lean_is_scalar(v_x_1430_))
{
lean_object* v_key_1431_; lean_object* v_value_1432_; lean_object* v_tail_1433_; uint8_t v___x_1434_; 
v_key_1431_ = lean_ctor_get(v_x_1430_, 0);
v_value_1432_ = lean_ctor_get(v_x_1430_, 1);
v_tail_1433_ = lean_ctor_get(v_x_1430_, 2);
v___x_1434_ = lean_string_dec_eq(v_key_1431_, v_a_1428_);
if (v___x_1434_ == 0)
{
v_x_1430_ = v_tail_1433_;
goto _start;
}
else
{
lean_inc(v_value_1432_);
return v_value_1432_;
}
}
else
{
lean_inc(v_fallback_1429_);
return v_fallback_1429_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__0_spec__0___redArg___boxed(lean_object* v_a_1436_, lean_object* v_fallback_1437_, lean_object* v_x_1438_){
_start:
{
lean_object* v_res_1439_; 
v_res_1439_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__0_spec__0___redArg(v_a_1436_, v_fallback_1437_, v_x_1438_);
lean_dec(v_x_1438_);
lean_dec(v_fallback_1437_);
lean_dec_ref(v_a_1436_);
return v_res_1439_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__0___redArg(lean_object* v_m_1440_, lean_object* v_a_1441_, lean_object* v_fallback_1442_){
_start:
{
lean_object* v_buckets_1443_; lean_object* v___x_1444_; uint64_t v___x_1445_; uint64_t v___x_1446_; uint64_t v___x_1447_; uint64_t v_fold_1448_; uint64_t v___x_1449_; uint64_t v___x_1450_; uint64_t v___x_1451_; size_t v___x_1452_; size_t v___x_1453_; size_t v___x_1454_; size_t v___x_1455_; size_t v___x_1456_; lean_object* v___x_1457_; lean_object* v___x_1458_; 
v_buckets_1443_ = lean_ctor_get(v_m_1440_, 1);
v___x_1444_ = lean_array_get_size(v_buckets_1443_);
v___x_1445_ = lean_string_hash(v_a_1441_);
v___x_1446_ = 32ULL;
v___x_1447_ = lean_uint64_shift_right(v___x_1445_, v___x_1446_);
v_fold_1448_ = lean_uint64_xor(v___x_1445_, v___x_1447_);
v___x_1449_ = 16ULL;
v___x_1450_ = lean_uint64_shift_right(v_fold_1448_, v___x_1449_);
v___x_1451_ = lean_uint64_xor(v_fold_1448_, v___x_1450_);
v___x_1452_ = lean_uint64_to_usize(v___x_1451_);
v___x_1453_ = lean_usize_of_nat(v___x_1444_);
v___x_1454_ = ((size_t)1ULL);
v___x_1455_ = lean_usize_sub(v___x_1453_, v___x_1454_);
v___x_1456_ = lean_usize_land(v___x_1452_, v___x_1455_);
v___x_1457_ = lean_array_uget_borrowed(v_buckets_1443_, v___x_1456_);
v___x_1458_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__0_spec__0___redArg(v_a_1441_, v_fallback_1442_, v___x_1457_);
return v___x_1458_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__0___redArg___boxed(lean_object* v_m_1459_, lean_object* v_a_1460_, lean_object* v_fallback_1461_){
_start:
{
lean_object* v_res_1462_; 
v_res_1462_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__0___redArg(v_m_1459_, v_a_1460_, v_fallback_1461_);
lean_dec(v_fallback_1461_);
lean_dec_ref(v_a_1460_);
lean_dec_ref(v_m_1459_);
return v_res_1462_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__2(lean_object* v_as_1465_, size_t v_sz_1466_, size_t v_i_1467_, lean_object* v_b_1468_){
_start:
{
uint8_t v___x_1470_; 
v___x_1470_ = lean_usize_dec_lt(v_i_1467_, v_sz_1466_);
if (v___x_1470_ == 0)
{
lean_object* v___x_1471_; 
v___x_1471_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1471_, 0, v_b_1468_);
return v___x_1471_;
}
else
{
lean_object* v_a_1472_; lean_object* v_file_1473_; lean_object* v_pos_1474_; lean_object* v_option_1475_; lean_object* v___x_1476_; lean_object* v___x_1477_; lean_object* v___x_1478_; lean_object* v_fst_1479_; lean_object* v_snd_1480_; lean_object* v___x_1482_; uint8_t v_isShared_1483_; uint8_t v_isSharedCheck_1501_; 
v_a_1472_ = lean_array_uget_borrowed(v_as_1465_, v_i_1467_);
v_file_1473_ = lean_ctor_get(v_a_1472_, 0);
v_pos_1474_ = lean_ctor_get(v_a_1472_, 1);
lean_inc_ref(v_pos_1474_);
v_option_1475_ = lean_ctor_get(v_a_1472_, 2);
v___x_1476_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__2___closed__0));
lean_inc_ref(v_file_1473_);
v___x_1477_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1477_, 0, v_file_1473_);
lean_ctor_set(v___x_1477_, 1, v___x_1476_);
v___x_1478_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__0___redArg(v_b_1468_, v_file_1473_, v___x_1477_);
lean_dec_ref_known(v___x_1477_, 2);
v_fst_1479_ = lean_ctor_get(v___x_1478_, 0);
v_snd_1480_ = lean_ctor_get(v___x_1478_, 1);
v_isSharedCheck_1501_ = !lean_is_exclusive(v___x_1478_);
if (v_isSharedCheck_1501_ == 0)
{
v___x_1482_ = v___x_1478_;
v_isShared_1483_ = v_isSharedCheck_1501_;
goto v_resetjp_1481_;
}
else
{
lean_inc(v_snd_1480_);
lean_inc(v_fst_1479_);
lean_dec(v___x_1478_);
v___x_1482_ = lean_box(0);
v_isShared_1483_ = v_isSharedCheck_1501_;
goto v_resetjp_1481_;
}
v_resetjp_1481_:
{
lean_object* v_line_1484_; lean_object* v___x_1486_; uint8_t v_isShared_1487_; uint8_t v_isSharedCheck_1499_; 
v_line_1484_ = lean_ctor_get(v_pos_1474_, 0);
v_isSharedCheck_1499_ = !lean_is_exclusive(v_pos_1474_);
if (v_isSharedCheck_1499_ == 0)
{
lean_object* v_unused_1500_; 
v_unused_1500_ = lean_ctor_get(v_pos_1474_, 1);
lean_dec(v_unused_1500_);
v___x_1486_ = v_pos_1474_;
v_isShared_1487_ = v_isSharedCheck_1499_;
goto v_resetjp_1485_;
}
else
{
lean_inc(v_line_1484_);
lean_dec(v_pos_1474_);
v___x_1486_ = lean_box(0);
v_isShared_1487_ = v_isSharedCheck_1499_;
goto v_resetjp_1485_;
}
v_resetjp_1485_:
{
lean_object* v___x_1489_; 
lean_inc(v_option_1475_);
if (v_isShared_1483_ == 0)
{
lean_ctor_set(v___x_1482_, 1, v_option_1475_);
lean_ctor_set(v___x_1482_, 0, v_line_1484_);
v___x_1489_ = v___x_1482_;
goto v_reusejp_1488_;
}
else
{
lean_object* v_reuseFailAlloc_1498_; 
v_reuseFailAlloc_1498_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1498_, 0, v_line_1484_);
lean_ctor_set(v_reuseFailAlloc_1498_, 1, v_option_1475_);
v___x_1489_ = v_reuseFailAlloc_1498_;
goto v_reusejp_1488_;
}
v_reusejp_1488_:
{
lean_object* v___x_1490_; lean_object* v___x_1492_; 
v___x_1490_ = lean_array_push(v_snd_1480_, v___x_1489_);
if (v_isShared_1487_ == 0)
{
lean_ctor_set(v___x_1486_, 1, v___x_1490_);
lean_ctor_set(v___x_1486_, 0, v_fst_1479_);
v___x_1492_ = v___x_1486_;
goto v_reusejp_1491_;
}
else
{
lean_object* v_reuseFailAlloc_1497_; 
v_reuseFailAlloc_1497_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1497_, 0, v_fst_1479_);
lean_ctor_set(v_reuseFailAlloc_1497_, 1, v___x_1490_);
v___x_1492_ = v_reuseFailAlloc_1497_;
goto v_reusejp_1491_;
}
v_reusejp_1491_:
{
lean_object* v___x_1493_; size_t v___x_1494_; size_t v___x_1495_; 
lean_inc_ref(v_file_1473_);
v___x_1493_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1___redArg(v_b_1468_, v_file_1473_, v___x_1492_);
v___x_1494_ = ((size_t)1ULL);
v___x_1495_ = lean_usize_add(v_i_1467_, v___x_1494_);
v_i_1467_ = v___x_1495_;
v_b_1468_ = v___x_1493_;
goto _start;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__2___boxed(lean_object* v_as_1502_, lean_object* v_sz_1503_, lean_object* v_i_1504_, lean_object* v_b_1505_, lean_object* v___y_1506_){
_start:
{
size_t v_sz_boxed_1507_; size_t v_i_boxed_1508_; lean_object* v_res_1509_; 
v_sz_boxed_1507_ = lean_unbox_usize(v_sz_1503_);
lean_dec(v_sz_1503_);
v_i_boxed_1508_ = lean_unbox_usize(v_i_1504_);
lean_dec(v_i_1504_);
v_res_1509_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__2(v_as_1502_, v_sz_boxed_1507_, v_i_boxed_1508_, v_b_1505_);
lean_dec_ref(v_as_1502_);
return v_res_1509_;
}
}
static lean_object* _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles___closed__0(void){
_start:
{
lean_object* v___x_1510_; lean_object* v___x_1511_; lean_object* v___x_1512_; 
v___x_1510_ = lean_box(0);
v___x_1511_ = lean_unsigned_to_nat(16u);
v___x_1512_ = lean_mk_array(v___x_1511_, v___x_1510_);
return v___x_1512_;
}
}
static lean_object* _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles___closed__1(void){
_start:
{
lean_object* v___x_1513_; lean_object* v___x_1514_; lean_object* v_byFile_1515_; 
v___x_1513_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles___closed__0, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles___closed__0_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles___closed__0);
v___x_1514_ = lean_unsigned_to_nat(0u);
v_byFile_1515_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_byFile_1515_, 0, v___x_1514_);
lean_ctor_set(v_byFile_1515_, 1, v___x_1513_);
return v_byFile_1515_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles(lean_object* v_records_1516_){
_start:
{
lean_object* v___x_1518_; lean_object* v_byFile_1519_; size_t v_sz_1520_; size_t v___x_1521_; lean_object* v___x_1522_; 
v___x_1518_ = lean_unsigned_to_nat(0u);
v_byFile_1519_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles___closed__1, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles___closed__1_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles___closed__1);
v_sz_1520_ = lean_array_size(v_records_1516_);
v___x_1521_ = ((size_t)0ULL);
v___x_1522_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__2(v_records_1516_, v_sz_1520_, v___x_1521_, v_byFile_1519_);
if (lean_ptr_tag(v___x_1522_) == 0)
{
lean_object* v_a_1523_; lean_object* v___y_1525_; lean_object* v_size_1537_; lean_object* v_buckets_1538_; lean_object* v___x_1539_; lean_object* v___x_1540_; uint8_t v___x_1541_; 
v_a_1523_ = lean_ctor_get(v___x_1522_, 0);
lean_inc(v_a_1523_);
lean_dec_ref_known(v___x_1522_, 1);
v_size_1537_ = lean_ctor_get(v_a_1523_, 0);
lean_inc(v_size_1537_);
v_buckets_1538_ = lean_ctor_get(v_a_1523_, 1);
lean_inc_ref(v_buckets_1538_);
lean_dec(v_a_1523_);
v___x_1539_ = lean_mk_empty_array_with_capacity(v_size_1537_);
lean_dec(v_size_1537_);
v___x_1540_ = lean_array_get_size(v_buckets_1538_);
v___x_1541_ = lean_nat_dec_lt(v___x_1518_, v___x_1540_);
if (v___x_1541_ == 0)
{
lean_dec_ref(v_buckets_1538_);
v___y_1525_ = v___x_1539_;
goto v___jp_1524_;
}
else
{
size_t v___x_1542_; lean_object* v___x_1543_; 
v___x_1542_ = lean_usize_of_nat(v___x_1540_);
v___x_1543_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__20(v_buckets_1538_, v___x_1521_, v___x_1542_, v___x_1539_);
lean_dec_ref(v_buckets_1538_);
v___y_1525_ = v___x_1543_;
goto v___jp_1524_;
}
v___jp_1524_:
{
lean_object* v___x_1526_; size_t v_sz_1527_; lean_object* v___x_1528_; 
v___x_1526_ = lean_box(0);
v_sz_1527_ = lean_array_size(v___y_1525_);
v___x_1528_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18(v___y_1525_, v_sz_1527_, v___x_1521_, v___x_1526_);
lean_dec_ref(v___y_1525_);
if (lean_ptr_tag(v___x_1528_) == 0)
{
lean_object* v___x_1530_; uint8_t v_isShared_1531_; uint8_t v_isSharedCheck_1535_; 
v_isSharedCheck_1535_ = !lean_is_exclusive(v___x_1528_);
if (v_isSharedCheck_1535_ == 0)
{
lean_object* v_unused_1536_; 
v_unused_1536_ = lean_ctor_get(v___x_1528_, 0);
lean_dec(v_unused_1536_);
v___x_1530_ = v___x_1528_;
v_isShared_1531_ = v_isSharedCheck_1535_;
goto v_resetjp_1529_;
}
else
{
lean_dec(v___x_1528_);
v___x_1530_ = lean_box(0);
v_isShared_1531_ = v_isSharedCheck_1535_;
goto v_resetjp_1529_;
}
v_resetjp_1529_:
{
lean_object* v___x_1533_; 
if (v_isShared_1531_ == 0)
{
lean_ctor_set(v___x_1530_, 0, v___x_1526_);
v___x_1533_ = v___x_1530_;
goto v_reusejp_1532_;
}
else
{
lean_object* v_reuseFailAlloc_1534_; 
v_reuseFailAlloc_1534_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1534_, 0, v___x_1526_);
v___x_1533_ = v_reuseFailAlloc_1534_;
goto v_reusejp_1532_;
}
v_reusejp_1532_:
{
return v___x_1533_;
}
}
}
else
{
return v___x_1528_;
}
}
}
else
{
lean_object* v_a_1544_; lean_object* v___x_1546_; uint8_t v_isShared_1547_; uint8_t v_isSharedCheck_1551_; 
v_a_1544_ = lean_ctor_get(v___x_1522_, 0);
v_isSharedCheck_1551_ = !lean_is_exclusive(v___x_1522_);
if (v_isSharedCheck_1551_ == 0)
{
v___x_1546_ = v___x_1522_;
v_isShared_1547_ = v_isSharedCheck_1551_;
goto v_resetjp_1545_;
}
else
{
lean_inc(v_a_1544_);
lean_dec(v___x_1522_);
v___x_1546_ = lean_box(0);
v_isShared_1547_ = v_isSharedCheck_1551_;
goto v_resetjp_1545_;
}
v_resetjp_1545_:
{
lean_object* v___x_1549_; 
if (v_isShared_1547_ == 0)
{
v___x_1549_ = v___x_1546_;
goto v_reusejp_1548_;
}
else
{
lean_object* v_reuseFailAlloc_1550_; 
v_reuseFailAlloc_1550_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1550_, 0, v_a_1544_);
v___x_1549_ = v_reuseFailAlloc_1550_;
goto v_reusejp_1548_;
}
v_reusejp_1548_:
{
return v___x_1549_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles___boxed(lean_object* v_records_1552_, lean_object* v_a_1553_){
_start:
{
lean_object* v_res_1554_; 
v_res_1554_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles(v_records_1552_);
lean_dec_ref(v_records_1552_);
return v_res_1554_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__0(lean_object* v_00_u03b2_1555_, lean_object* v_m_1556_, lean_object* v_a_1557_, lean_object* v_fallback_1558_){
_start:
{
lean_object* v___x_1559_; 
v___x_1559_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__0___redArg(v_m_1556_, v_a_1557_, v_fallback_1558_);
return v___x_1559_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__0___boxed(lean_object* v_00_u03b2_1560_, lean_object* v_m_1561_, lean_object* v_a_1562_, lean_object* v_fallback_1563_){
_start:
{
lean_object* v_res_1564_; 
v_res_1564_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__0(v_00_u03b2_1560_, v_m_1561_, v_a_1562_, v_fallback_1563_);
lean_dec(v_fallback_1563_);
lean_dec_ref(v_a_1562_);
lean_dec_ref(v_m_1561_);
return v_res_1564_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1(lean_object* v_00_u03b2_1565_, lean_object* v_m_1566_, lean_object* v_a_1567_, lean_object* v_b_1568_){
_start:
{
lean_object* v___x_1569_; 
v___x_1569_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1___redArg(v_m_1566_, v_a_1567_, v_b_1568_);
return v___x_1569_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__3(lean_object* v_00_u03b2_1570_, lean_object* v_m_1571_, lean_object* v_a_1572_, lean_object* v_fallback_1573_){
_start:
{
lean_object* v___x_1574_; 
v___x_1574_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__3___redArg(v_m_1571_, v_a_1572_, v_fallback_1573_);
return v___x_1574_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__3___boxed(lean_object* v_00_u03b2_1575_, lean_object* v_m_1576_, lean_object* v_a_1577_, lean_object* v_fallback_1578_){
_start:
{
lean_object* v_res_1579_; 
v_res_1579_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__3(v_00_u03b2_1575_, v_m_1576_, v_a_1577_, v_fallback_1578_);
lean_dec(v_fallback_1578_);
lean_dec(v_a_1577_);
lean_dec_ref(v_m_1576_);
return v_res_1579_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5(lean_object* v_00_u03b2_1580_, lean_object* v_m_1581_, lean_object* v_a_1582_, lean_object* v_b_1583_){
_start:
{
lean_object* v___x_1584_; 
v___x_1584_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5___redArg(v_m_1581_, v_a_1582_, v_b_1583_);
return v___x_1584_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__8(lean_object* v_a_1585_, lean_object* v___x_1586_, lean_object* v___x_1587_, lean_object* v_inst_1588_, lean_object* v_R_1589_, lean_object* v_a_1590_, lean_object* v_b_1591_){
_start:
{
lean_object* v___x_1592_; 
v___x_1592_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__8___redArg(v_a_1585_, v___x_1586_, v___x_1587_, v_a_1590_, v_b_1591_);
return v___x_1592_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__8___boxed(lean_object* v_a_1593_, lean_object* v___x_1594_, lean_object* v___x_1595_, lean_object* v_inst_1596_, lean_object* v_R_1597_, lean_object* v_a_1598_, lean_object* v_b_1599_){
_start:
{
lean_object* v_res_1600_; 
v_res_1600_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__8(v_a_1593_, v___x_1594_, v___x_1595_, v_inst_1596_, v_R_1597_, v_a_1598_, v_b_1599_);
lean_dec_ref(v___x_1594_);
return v_res_1600_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11(lean_object* v___x_1601_, lean_object* v___x_1602_, lean_object* v_n_1603_, lean_object* v_as_1604_, size_t v_lo_1605_, size_t v_hi_1606_, size_t v_i_1607_, size_t v_k_1608_, lean_object* v_hli_1609_, lean_object* v_hik_1610_, lean_object* v_hkh_1611_, lean_object* v_hhn_1612_){
_start:
{
lean_object* v___x_1613_; 
v___x_1613_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11___redArg(v___x_1601_, v___x_1602_, v_as_1604_, v_lo_1605_, v_hi_1606_, v_i_1607_, v_k_1608_);
return v___x_1613_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11___boxed(lean_object* v___x_1614_, lean_object* v___x_1615_, lean_object* v_n_1616_, lean_object* v_as_1617_, lean_object* v_lo_1618_, lean_object* v_hi_1619_, lean_object* v_i_1620_, lean_object* v_k_1621_, lean_object* v_hli_1622_, lean_object* v_hik_1623_, lean_object* v_hkh_1624_, lean_object* v_hhn_1625_){
_start:
{
size_t v_lo_boxed_1626_; size_t v_hi_boxed_1627_; size_t v_i_boxed_1628_; size_t v_k_boxed_1629_; lean_object* v_res_1630_; 
v_lo_boxed_1626_ = lean_unbox_usize(v_lo_1618_);
lean_dec(v_lo_1618_);
v_hi_boxed_1627_ = lean_unbox_usize(v_hi_1619_);
lean_dec(v_hi_1619_);
v_i_boxed_1628_ = lean_unbox_usize(v_i_1620_);
lean_dec(v_i_1620_);
v_k_boxed_1629_ = lean_unbox_usize(v_k_1621_);
lean_dec(v_k_1621_);
v_res_1630_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11(v___x_1614_, v___x_1615_, v_n_1616_, v_as_1617_, v_lo_boxed_1626_, v_hi_boxed_1627_, v_i_boxed_1628_, v_k_boxed_1629_, v_hli_1622_, v_hik_1623_, v_hkh_1624_, v_hhn_1625_);
lean_dec(v_n_1616_);
lean_dec(v___x_1615_);
lean_dec(v___x_1614_);
return v_res_1630_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14(lean_object* v_n_1631_, lean_object* v_as_1632_, size_t v_lo_1633_, size_t v_hi_1634_, size_t v_i_1635_, size_t v_k_1636_, lean_object* v_hli_1637_, lean_object* v_hik_1638_, lean_object* v_hkh_1639_, lean_object* v_hhn_1640_){
_start:
{
lean_object* v___x_1641_; 
v___x_1641_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14___redArg(v_as_1632_, v_lo_1633_, v_hi_1634_, v_i_1635_, v_k_1636_);
return v___x_1641_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14___boxed(lean_object* v_n_1642_, lean_object* v_as_1643_, lean_object* v_lo_1644_, lean_object* v_hi_1645_, lean_object* v_i_1646_, lean_object* v_k_1647_, lean_object* v_hli_1648_, lean_object* v_hik_1649_, lean_object* v_hkh_1650_, lean_object* v_hhn_1651_){
_start:
{
size_t v_lo_boxed_1652_; size_t v_hi_boxed_1653_; size_t v_i_boxed_1654_; size_t v_k_boxed_1655_; lean_object* v_res_1656_; 
v_lo_boxed_1652_ = lean_unbox_usize(v_lo_1644_);
lean_dec(v_lo_1644_);
v_hi_boxed_1653_ = lean_unbox_usize(v_hi_1645_);
lean_dec(v_hi_1645_);
v_i_boxed_1654_ = lean_unbox_usize(v_i_1646_);
lean_dec(v_i_1646_);
v_k_boxed_1655_ = lean_unbox_usize(v_k_1647_);
lean_dec(v_k_1647_);
v_res_1656_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14(v_n_1642_, v_as_1643_, v_lo_boxed_1652_, v_hi_boxed_1653_, v_i_boxed_1654_, v_k_boxed_1655_, v_hli_1648_, v_hik_1649_, v_hkh_1650_, v_hhn_1651_);
lean_dec(v_n_1642_);
return v_res_1656_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__0_spec__0(lean_object* v_00_u03b2_1657_, lean_object* v_a_1658_, lean_object* v_fallback_1659_, lean_object* v_x_1660_){
_start:
{
lean_object* v___x_1661_; 
v___x_1661_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__0_spec__0___redArg(v_a_1658_, v_fallback_1659_, v_x_1660_);
return v___x_1661_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1662_, lean_object* v_a_1663_, lean_object* v_fallback_1664_, lean_object* v_x_1665_){
_start:
{
lean_object* v_res_1666_; 
v_res_1666_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__0_spec__0(v_00_u03b2_1662_, v_a_1663_, v_fallback_1664_, v_x_1665_);
lean_dec(v_x_1665_);
lean_dec(v_fallback_1664_);
lean_dec_ref(v_a_1663_);
return v_res_1666_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__2(lean_object* v_00_u03b2_1667_, lean_object* v_a_1668_, lean_object* v_x_1669_){
_start:
{
uint8_t v___x_1670_; 
v___x_1670_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__2___redArg(v_a_1668_, v_x_1669_);
return v___x_1670_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__2___boxed(lean_object* v_00_u03b2_1671_, lean_object* v_a_1672_, lean_object* v_x_1673_){
_start:
{
uint8_t v_res_1674_; lean_object* v_r_1675_; 
v_res_1674_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__2(v_00_u03b2_1671_, v_a_1672_, v_x_1673_);
lean_dec(v_x_1673_);
lean_dec_ref(v_a_1672_);
v_r_1675_ = lean_box(v_res_1674_);
return v_r_1675_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__3(lean_object* v_00_u03b2_1676_, lean_object* v_data_1677_){
_start:
{
lean_object* v___x_1678_; 
v___x_1678_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__3___redArg(v_data_1677_);
return v___x_1678_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__4(lean_object* v_00_u03b2_1679_, lean_object* v_a_1680_, lean_object* v_b_1681_, lean_object* v_x_1682_){
_start:
{
lean_object* v___x_1683_; 
v___x_1683_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__4___redArg(v_a_1680_, v_b_1681_, v_x_1682_);
return v___x_1683_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__3_spec__7(lean_object* v_00_u03b2_1684_, lean_object* v_a_1685_, lean_object* v_fallback_1686_, lean_object* v_x_1687_){
_start:
{
lean_object* v___x_1688_; 
v___x_1688_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__3_spec__7___redArg(v_a_1685_, v_fallback_1686_, v_x_1687_);
return v___x_1688_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__3_spec__7___boxed(lean_object* v_00_u03b2_1689_, lean_object* v_a_1690_, lean_object* v_fallback_1691_, lean_object* v_x_1692_){
_start:
{
lean_object* v_res_1693_; 
v_res_1693_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__3_spec__7(v_00_u03b2_1689_, v_a_1690_, v_fallback_1691_, v_x_1692_);
lean_dec(v_x_1692_);
lean_dec(v_fallback_1691_);
lean_dec(v_a_1690_);
return v_res_1693_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__11(lean_object* v_00_u03b2_1694_, lean_object* v_a_1695_, lean_object* v_x_1696_){
_start:
{
uint8_t v___x_1697_; 
v___x_1697_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__11___redArg(v_a_1695_, v_x_1696_);
return v___x_1697_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__11___boxed(lean_object* v_00_u03b2_1698_, lean_object* v_a_1699_, lean_object* v_x_1700_){
_start:
{
uint8_t v_res_1701_; lean_object* v_r_1702_; 
v_res_1701_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__11(v_00_u03b2_1698_, v_a_1699_, v_x_1700_);
lean_dec(v_x_1700_);
lean_dec(v_a_1699_);
v_r_1702_ = lean_box(v_res_1701_);
return v_r_1702_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__12(lean_object* v_00_u03b2_1703_, lean_object* v_data_1704_){
_start:
{
lean_object* v___x_1705_; 
v___x_1705_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__12___redArg(v_data_1704_);
return v___x_1705_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__13(lean_object* v_00_u03b2_1706_, lean_object* v_a_1707_, lean_object* v_b_1708_, lean_object* v_x_1709_){
_start:
{
lean_object* v___x_1710_; 
v___x_1710_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__13___redArg(v_a_1707_, v_b_1708_, v_x_1709_);
return v___x_1710_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__3_spec__5(lean_object* v_00_u03b2_1711_, lean_object* v_i_1712_, lean_object* v_source_1713_, lean_object* v_target_1714_){
_start:
{
lean_object* v___x_1715_; 
v___x_1715_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__3_spec__5___redArg(v_i_1712_, v_source_1713_, v_target_1714_);
return v___x_1715_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__12_spec__15(lean_object* v_00_u03b2_1716_, lean_object* v_i_1717_, lean_object* v_source_1718_, lean_object* v_target_1719_){
_start:
{
lean_object* v___x_1720_; 
v___x_1720_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__12_spec__15___redArg(v_i_1717_, v_source_1718_, v_target_1719_);
return v___x_1720_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__3_spec__5_spec__26(lean_object* v_00_u03b2_1721_, lean_object* v_x_1722_, lean_object* v_x_1723_){
_start:
{
lean_object* v___x_1724_; 
v___x_1724_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__3_spec__5_spec__26___redArg(v_x_1722_, v_x_1723_);
return v___x_1724_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__12_spec__15_spec__33(lean_object* v_00_u03b2_1725_, lean_object* v_x_1726_, lean_object* v_x_1727_){
_start:
{
lean_object* v___x_1728_; 
v___x_1728_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__12_spec__15_spec__33___redArg(v_x_1726_, v_x_1727_);
return v___x_1728_;
}
}
LEAN_EXPORT lean_object* l_Lean_findDeclarationRangesCore_x3f___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__1___redArg(lean_object* v_declName_1729_, lean_object* v___y_1730_){
_start:
{
lean_object* v___x_1732_; lean_object* v_env_1733_; lean_object* v___x_1734_; lean_object* v_env_1735_; lean_object* v___x_1736_; lean_object* v_toEnvExtension_1737_; lean_object* v_asyncMode_1738_; uint8_t v___x_1739_; lean_object* v___x_1740_; 
v___x_1732_ = lean_st_ref_get(v___y_1730_);
v_env_1733_ = lean_ctor_get(v___x_1732_, 0);
lean_inc_ref(v_env_1733_);
lean_dec(v___x_1732_);
v___x_1734_ = lean_st_ref_get(v___y_1730_);
v_env_1735_ = lean_ctor_get(v___x_1734_, 0);
lean_inc_ref(v_env_1735_);
lean_dec(v___x_1734_);
v___x_1736_ = l_Lean_declRangeExt;
v_toEnvExtension_1737_ = lean_ctor_get(v___x_1736_, 0);
v_asyncMode_1738_ = lean_ctor_get(v_toEnvExtension_1737_, 2);
v___x_1739_ = 0;
lean_inc(v_declName_1729_);
v___x_1740_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v___x_1736_, v_env_1733_, v_declName_1729_, v_asyncMode_1738_, v___x_1739_);
lean_dec_ref(v_env_1733_);
if (!lean_is_scalar(v___x_1740_))
{
lean_object* v___x_1744_; 
lean_dec_ref(v_env_1735_);
lean_dec(v_declName_1729_);
v___x_1744_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1744_, 0, v___x_1740_);
return v___x_1744_;
}
else
{
uint8_t v___x_1741_; lean_object* v___x_1742_; lean_object* v___x_1743_; 
v___x_1741_ = 1;
v___x_1742_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v___x_1736_, v_env_1735_, v_declName_1729_, v_asyncMode_1738_, v___x_1741_);
lean_dec_ref(v_env_1735_);
v___x_1743_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1743_, 0, v___x_1742_);
return v___x_1743_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_findDeclarationRangesCore_x3f___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__1___redArg___boxed(lean_object* v_declName_1745_, lean_object* v___y_1746_, lean_object* v___y_1747_){
_start:
{
lean_object* v_res_1748_; 
v_res_1748_ = l_Lean_findDeclarationRangesCore_x3f___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__1___redArg(v_declName_1745_, v___y_1746_);
lean_dec(v___y_1746_);
return v_res_1748_;
}
}
LEAN_EXPORT lean_object* l_Lean_isRec___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__0___redArg(lean_object* v_declName_1749_, lean_object* v___y_1750_){
_start:
{
lean_object* v___x_1752_; lean_object* v_env_1753_; uint8_t v___x_1754_; lean_object* v___x_1755_; lean_object* v___x_1756_; 
v___x_1752_ = lean_st_ref_get(v___y_1750_);
v_env_1753_ = lean_ctor_get(v___x_1752_, 0);
lean_inc_ref(v_env_1753_);
lean_dec(v___x_1752_);
v___x_1754_ = l_Lean_isRecCore(v_env_1753_, v_declName_1749_);
lean_dec_ref(v_env_1753_);
v___x_1755_ = lean_box(v___x_1754_);
v___x_1756_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1756_, 0, v___x_1755_);
return v___x_1756_;
}
}
LEAN_EXPORT lean_object* l_Lean_isRec___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_declName_1757_, lean_object* v___y_1758_, lean_object* v___y_1759_){
_start:
{
lean_object* v_res_1760_; 
v_res_1760_ = l_Lean_isRec___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__0___redArg(v_declName_1757_, v___y_1758_);
lean_dec(v___y_1758_);
lean_dec(v_declName_1757_);
return v_res_1760_;
}
}
LEAN_EXPORT lean_object* l_Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0(lean_object* v_declName_1761_, lean_object* v___y_1762_, lean_object* v___y_1763_){
_start:
{
lean_object* v_ranges_1766_; lean_object* v___x_1772_; lean_object* v_env_1773_; lean_object* v___x_1774_; lean_object* v_a_1775_; uint8_t v___x_1780_; 
v___x_1772_ = lean_st_ref_get(v___y_1763_);
v_env_1773_ = lean_ctor_get(v___x_1772_, 0);
lean_inc_ref(v_env_1773_);
lean_dec(v___x_1772_);
v___x_1774_ = l_Lean_isRec___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__0___redArg(v_declName_1761_, v___y_1763_);
v_a_1775_ = lean_ctor_get(v___x_1774_, 0);
lean_inc(v_a_1775_);
lean_dec_ref(v___x_1774_);
lean_inc(v_declName_1761_);
v___x_1780_ = l_Lean_isAuxRecursor(v_env_1773_, v_declName_1761_);
if (v___x_1780_ == 0)
{
uint8_t v___x_1781_; 
lean_inc(v_declName_1761_);
v___x_1781_ = l_Lean_isNoConfusion(v_env_1773_, v_declName_1761_);
lean_dec_ref(v_env_1773_);
if (v___x_1781_ == 0)
{
uint8_t v___x_1782_; 
v___x_1782_ = lean_unbox(v_a_1775_);
lean_dec(v_a_1775_);
if (v___x_1782_ == 0)
{
lean_object* v___x_1783_; lean_object* v_a_1784_; 
lean_inc(v_declName_1761_);
v___x_1783_ = l_Lean_findDeclarationRangesCore_x3f___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__1___redArg(v_declName_1761_, v___y_1763_);
v_a_1784_ = lean_ctor_get(v___x_1783_, 0);
lean_inc(v_a_1784_);
lean_dec_ref(v___x_1783_);
v_ranges_1766_ = v_a_1784_;
goto v___jp_1765_;
}
else
{
goto v___jp_1776_;
}
}
else
{
lean_dec(v_a_1775_);
goto v___jp_1776_;
}
}
else
{
lean_dec(v_a_1775_);
lean_dec_ref(v_env_1773_);
goto v___jp_1776_;
}
v___jp_1765_:
{
if (!lean_is_scalar(v_ranges_1766_))
{
lean_object* v___x_1771_; 
lean_dec(v_declName_1761_);
v___x_1771_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1771_, 0, v_ranges_1766_);
return v___x_1771_;
}
else
{
lean_object* v___x_1767_; lean_object* v___x_1768_; lean_object* v___x_1769_; lean_object* v___x_1770_; 
v___x_1767_ = l_Lean_builtinDeclRanges;
v___x_1768_ = lean_st_ref_get(v___x_1767_);
v___x_1769_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___x_1768_, v_declName_1761_);
lean_dec(v_declName_1761_);
lean_dec(v___x_1768_);
v___x_1770_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1770_, 0, v___x_1769_);
return v___x_1770_;
}
}
v___jp_1776_:
{
lean_object* v___x_1777_; lean_object* v___x_1778_; lean_object* v_a_1779_; 
v___x_1777_ = l_Lean_Name_getPrefix(v_declName_1761_);
v___x_1778_ = l_Lean_findDeclarationRangesCore_x3f___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__1___redArg(v___x_1777_, v___y_1763_);
v_a_1779_ = lean_ctor_get(v___x_1778_, 0);
lean_inc(v_a_1779_);
lean_dec_ref(v___x_1778_);
v_ranges_1766_ = v_a_1779_;
goto v___jp_1765_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0___boxed(lean_object* v_declName_1785_, lean_object* v___y_1786_, lean_object* v___y_1787_, lean_object* v___y_1788_){
_start:
{
lean_object* v_res_1789_; 
v_res_1789_ = l_Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0(v_declName_1785_, v___y_1786_, v___y_1787_);
lean_dec(v___y_1787_);
lean_dec_ref(v___y_1786_);
return v_res_1789_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f(lean_object* v_failMod_1790_, lean_object* v_site_1791_, lean_object* v_a_1792_, lean_object* v_a_1793_){
_start:
{
if (lean_ptr_tag(v_site_1791_) == 0)
{
lean_object* v_name_1795_; lean_object* v___x_1796_; 
v_name_1795_ = lean_ctor_get(v_site_1791_, 0);
lean_inc(v_name_1795_);
lean_dec_ref_known(v_site_1791_, 1);
v___x_1796_ = l_Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0(v_name_1795_, v_a_1792_, v_a_1793_);
if (lean_ptr_tag(v___x_1796_) == 0)
{
lean_object* v_a_1797_; lean_object* v___x_1799_; uint8_t v_isShared_1800_; uint8_t v_isSharedCheck_1818_; 
v_a_1797_ = lean_ctor_get(v___x_1796_, 0);
v_isSharedCheck_1818_ = !lean_is_exclusive(v___x_1796_);
if (v_isSharedCheck_1818_ == 0)
{
v___x_1799_ = v___x_1796_;
v_isShared_1800_ = v_isSharedCheck_1818_;
goto v_resetjp_1798_;
}
else
{
lean_inc(v_a_1797_);
lean_dec(v___x_1796_);
v___x_1799_ = lean_box(0);
v_isShared_1800_ = v_isSharedCheck_1818_;
goto v_resetjp_1798_;
}
v_resetjp_1798_:
{
if (!lean_is_scalar(v_a_1797_))
{
lean_object* v_val_1805_; lean_object* v___x_1807_; uint8_t v_isShared_1808_; uint8_t v_isSharedCheck_1817_; 
v_val_1805_ = lean_ctor_get(v_a_1797_, 0);
v_isSharedCheck_1817_ = !lean_is_exclusive(v_a_1797_);
if (v_isSharedCheck_1817_ == 0)
{
v___x_1807_ = v_a_1797_;
v_isShared_1808_ = v_isSharedCheck_1817_;
goto v_resetjp_1806_;
}
else
{
lean_inc(v_val_1805_);
lean_dec(v_a_1797_);
v___x_1807_ = lean_box(0);
v_isShared_1808_ = v_isSharedCheck_1817_;
goto v_resetjp_1806_;
}
v_resetjp_1806_:
{
lean_object* v_range_1809_; lean_object* v_pos_1810_; lean_object* v___x_1812_; 
v_range_1809_ = lean_ctor_get(v_val_1805_, 0);
lean_inc_ref(v_range_1809_);
lean_dec(v_val_1805_);
v_pos_1810_ = lean_ctor_get(v_range_1809_, 0);
lean_inc_ref(v_pos_1810_);
lean_dec_ref(v_range_1809_);
if (v_isShared_1808_ == 0)
{
lean_ctor_set(v___x_1807_, 0, v_pos_1810_);
v___x_1812_ = v___x_1807_;
goto v_reusejp_1811_;
}
else
{
lean_object* v_reuseFailAlloc_1816_; 
v_reuseFailAlloc_1816_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1816_, 0, v_pos_1810_);
v___x_1812_ = v_reuseFailAlloc_1816_;
goto v_reusejp_1811_;
}
v_reusejp_1811_:
{
lean_object* v___x_1814_; 
if (v_isShared_1800_ == 0)
{
lean_ctor_set(v___x_1799_, 0, v___x_1812_);
v___x_1814_ = v___x_1799_;
goto v_reusejp_1813_;
}
else
{
lean_object* v_reuseFailAlloc_1815_; 
v_reuseFailAlloc_1815_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1815_, 0, v___x_1812_);
v___x_1814_ = v_reuseFailAlloc_1815_;
goto v_reusejp_1813_;
}
v_reusejp_1813_:
{
return v___x_1814_;
}
}
}
}
else
{
lean_object* v___x_1801_; lean_object* v___x_1803_; 
v___x_1801_ = lean_box(0);
if (v_isShared_1800_ == 0)
{
lean_ctor_set(v___x_1799_, 0, v___x_1801_);
v___x_1803_ = v___x_1799_;
goto v_reusejp_1802_;
}
else
{
lean_object* v_reuseFailAlloc_1804_; 
v_reuseFailAlloc_1804_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1804_, 0, v___x_1801_);
v___x_1803_ = v_reuseFailAlloc_1804_;
goto v_reusejp_1802_;
}
v_reusejp_1802_:
{
return v___x_1803_;
}
}
}
}
else
{
lean_object* v_a_1819_; lean_object* v___x_1821_; uint8_t v_isShared_1822_; uint8_t v_isSharedCheck_1826_; 
v_a_1819_ = lean_ctor_get(v___x_1796_, 0);
v_isSharedCheck_1826_ = !lean_is_exclusive(v___x_1796_);
if (v_isSharedCheck_1826_ == 0)
{
v___x_1821_ = v___x_1796_;
v_isShared_1822_ = v_isSharedCheck_1826_;
goto v_resetjp_1820_;
}
else
{
lean_inc(v_a_1819_);
lean_dec(v___x_1796_);
v___x_1821_ = lean_box(0);
v_isShared_1822_ = v_isSharedCheck_1826_;
goto v_resetjp_1820_;
}
v_resetjp_1820_:
{
lean_object* v___x_1824_; 
if (v_isShared_1822_ == 0)
{
v___x_1824_ = v___x_1821_;
goto v_reusejp_1823_;
}
else
{
lean_object* v_reuseFailAlloc_1825_; 
v_reuseFailAlloc_1825_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1825_, 0, v_a_1819_);
v___x_1824_ = v_reuseFailAlloc_1825_;
goto v_reusejp_1823_;
}
v_reusejp_1823_:
{
return v___x_1824_;
}
}
}
}
else
{
lean_object* v_n_1827_; lean_object* v___x_1829_; uint8_t v_isShared_1830_; uint8_t v_isSharedCheck_1858_; 
v_n_1827_ = lean_ctor_get(v_site_1791_, 0);
v_isSharedCheck_1858_ = !lean_is_exclusive(v_site_1791_);
if (v_isSharedCheck_1858_ == 0)
{
v___x_1829_ = v_site_1791_;
v_isShared_1830_ = v_isSharedCheck_1858_;
goto v_resetjp_1828_;
}
else
{
lean_inc(v_n_1827_);
lean_dec(v_site_1791_);
v___x_1829_ = lean_box(0);
v_isShared_1830_ = v_isSharedCheck_1858_;
goto v_resetjp_1828_;
}
v_resetjp_1828_:
{
lean_object* v___x_1831_; lean_object* v_env_1832_; lean_object* v___x_1833_; 
v___x_1831_ = lean_st_ref_get(v_a_1793_);
v_env_1832_ = lean_ctor_get(v___x_1831_, 0);
lean_inc_ref(v_env_1832_);
lean_dec(v___x_1831_);
v___x_1833_ = l_Lean_getVersoModuleDoc_x3f(v_env_1832_, v_failMod_1790_);
lean_dec_ref(v_env_1832_);
if (lean_obj_tag(v___x_1833_) == 1)
{
lean_object* v_val_1834_; lean_object* v___x_1836_; uint8_t v_isShared_1837_; uint8_t v_isSharedCheck_1853_; 
v_val_1834_ = lean_ctor_get(v___x_1833_, 0);
v_isSharedCheck_1853_ = !lean_is_exclusive(v___x_1833_);
if (v_isSharedCheck_1853_ == 0)
{
v___x_1836_ = v___x_1833_;
v_isShared_1837_ = v_isSharedCheck_1853_;
goto v_resetjp_1835_;
}
else
{
lean_inc(v_val_1834_);
lean_dec(v___x_1833_);
v___x_1836_ = lean_box(0);
v_isShared_1837_ = v_isSharedCheck_1853_;
goto v_resetjp_1835_;
}
v_resetjp_1835_:
{
lean_object* v___x_1838_; uint8_t v___x_1839_; 
v___x_1838_ = lean_array_get_size(v_val_1834_);
v___x_1839_ = lean_nat_dec_lt(v_n_1827_, v___x_1838_);
if (v___x_1839_ == 0)
{
lean_object* v___x_1840_; lean_object* v___x_1842_; 
lean_del_object(v___x_1836_);
lean_dec(v_val_1834_);
lean_dec(v_n_1827_);
v___x_1840_ = lean_box(0);
if (v_isShared_1830_ == 0)
{
lean_ctor_set_tag(v___x_1829_, 0);
lean_ctor_set(v___x_1829_, 0, v___x_1840_);
v___x_1842_ = v___x_1829_;
goto v_reusejp_1841_;
}
else
{
lean_object* v_reuseFailAlloc_1843_; 
v_reuseFailAlloc_1843_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1843_, 0, v___x_1840_);
v___x_1842_ = v_reuseFailAlloc_1843_;
goto v_reusejp_1841_;
}
v_reusejp_1841_:
{
return v___x_1842_;
}
}
else
{
lean_object* v___x_1844_; lean_object* v_declarationRange_1845_; lean_object* v_pos_1846_; lean_object* v___x_1848_; 
v___x_1844_ = lean_array_fget(v_val_1834_, v_n_1827_);
lean_dec(v_n_1827_);
lean_dec(v_val_1834_);
v_declarationRange_1845_ = lean_ctor_get(v___x_1844_, 2);
lean_inc_ref(v_declarationRange_1845_);
lean_dec(v___x_1844_);
v_pos_1846_ = lean_ctor_get(v_declarationRange_1845_, 0);
lean_inc_ref(v_pos_1846_);
lean_dec_ref(v_declarationRange_1845_);
if (v_isShared_1837_ == 0)
{
lean_ctor_set(v___x_1836_, 0, v_pos_1846_);
v___x_1848_ = v___x_1836_;
goto v_reusejp_1847_;
}
else
{
lean_object* v_reuseFailAlloc_1852_; 
v_reuseFailAlloc_1852_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1852_, 0, v_pos_1846_);
v___x_1848_ = v_reuseFailAlloc_1852_;
goto v_reusejp_1847_;
}
v_reusejp_1847_:
{
lean_object* v___x_1850_; 
if (v_isShared_1830_ == 0)
{
lean_ctor_set_tag(v___x_1829_, 0);
lean_ctor_set(v___x_1829_, 0, v___x_1848_);
v___x_1850_ = v___x_1829_;
goto v_reusejp_1849_;
}
else
{
lean_object* v_reuseFailAlloc_1851_; 
v_reuseFailAlloc_1851_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1851_, 0, v___x_1848_);
v___x_1850_ = v_reuseFailAlloc_1851_;
goto v_reusejp_1849_;
}
v_reusejp_1849_:
{
return v___x_1850_;
}
}
}
}
}
else
{
lean_object* v___x_1854_; lean_object* v___x_1856_; 
lean_dec(v___x_1833_);
lean_dec(v_n_1827_);
v___x_1854_ = lean_box(0);
if (v_isShared_1830_ == 0)
{
lean_ctor_set_tag(v___x_1829_, 0);
lean_ctor_set(v___x_1829_, 0, v___x_1854_);
v___x_1856_ = v___x_1829_;
goto v_reusejp_1855_;
}
else
{
lean_object* v_reuseFailAlloc_1857_; 
v_reuseFailAlloc_1857_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1857_, 0, v___x_1854_);
v___x_1856_ = v_reuseFailAlloc_1857_;
goto v_reusejp_1855_;
}
v_reusejp_1855_:
{
return v___x_1856_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f___boxed(lean_object* v_failMod_1859_, lean_object* v_site_1860_, lean_object* v_a_1861_, lean_object* v_a_1862_, lean_object* v_a_1863_){
_start:
{
lean_object* v_res_1864_; 
v_res_1864_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f(v_failMod_1859_, v_site_1860_, v_a_1861_, v_a_1862_);
lean_dec(v_a_1862_);
lean_dec_ref(v_a_1861_);
lean_dec(v_failMod_1859_);
return v_res_1864_;
}
}
LEAN_EXPORT lean_object* l_Lean_isRec___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__0(lean_object* v_declName_1865_, lean_object* v___y_1866_, lean_object* v___y_1867_){
_start:
{
lean_object* v___x_1869_; 
v___x_1869_ = l_Lean_isRec___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__0___redArg(v_declName_1865_, v___y_1867_);
return v___x_1869_;
}
}
LEAN_EXPORT lean_object* l_Lean_isRec___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__0___boxed(lean_object* v_declName_1870_, lean_object* v___y_1871_, lean_object* v___y_1872_, lean_object* v___y_1873_){
_start:
{
lean_object* v_res_1874_; 
v_res_1874_ = l_Lean_isRec___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__0(v_declName_1870_, v___y_1871_, v___y_1872_);
lean_dec(v___y_1872_);
lean_dec_ref(v___y_1871_);
lean_dec(v_declName_1870_);
return v_res_1874_;
}
}
LEAN_EXPORT lean_object* l_Lean_findDeclarationRangesCore_x3f___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__1(lean_object* v_declName_1875_, lean_object* v___y_1876_, lean_object* v___y_1877_){
_start:
{
lean_object* v___x_1879_; 
v___x_1879_ = l_Lean_findDeclarationRangesCore_x3f___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__1___redArg(v_declName_1875_, v___y_1877_);
return v___x_1879_;
}
}
LEAN_EXPORT lean_object* l_Lean_findDeclarationRangesCore_x3f___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__1___boxed(lean_object* v_declName_1880_, lean_object* v___y_1881_, lean_object* v___y_1882_, lean_object* v___y_1883_){
_start:
{
lean_object* v_res_1884_; 
v_res_1884_ = l_Lean_findDeclarationRangesCore_x3f___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__1(v_declName_1880_, v___y_1881_, v___y_1882_);
lean_dec(v___y_1882_);
lean_dec_ref(v___y_1881_);
return v_res_1884_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_describeSite(lean_object* v_x_1888_){
_start:
{
if (lean_ptr_tag(v_x_1888_) == 0)
{
lean_object* v_name_1889_; lean_object* v___x_1890_; uint8_t v___x_1891_; lean_object* v___x_1892_; lean_object* v___x_1893_; lean_object* v___x_1894_; lean_object* v___x_1895_; 
v_name_1889_ = lean_ctor_get(v_x_1888_, 0);
lean_inc(v_name_1889_);
lean_dec_ref_known(v_x_1888_, 1);
v___x_1890_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_describeSite___closed__0));
v___x_1891_ = 1;
v___x_1892_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1889_, v___x_1891_);
v___x_1893_ = lean_string_append(v___x_1890_, v___x_1892_);
lean_dec_ref(v___x_1892_);
v___x_1894_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_describeSite___closed__1));
v___x_1895_ = lean_string_append(v___x_1893_, v___x_1894_);
return v___x_1895_;
}
else
{
lean_object* v_n_1896_; lean_object* v___x_1897_; lean_object* v___x_1898_; lean_object* v___x_1899_; lean_object* v___x_1900_; lean_object* v___x_1901_; 
v_n_1896_ = lean_ctor_get(v_x_1888_, 0);
lean_inc(v_n_1896_);
lean_dec_ref_known(v_x_1888_, 1);
v___x_1897_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_describeSite___closed__2));
v___x_1898_ = lean_unsigned_to_nat(1u);
v___x_1899_ = lean_nat_add(v_n_1896_, v___x_1898_);
lean_dec(v_n_1896_);
v___x_1900_ = l_Nat_reprFast(v___x_1899_);
lean_dec(v___x_1899_);
v___x_1901_ = lean_string_append(v___x_1897_, v___x_1900_);
lean_dec_ref(v___x_1900_);
return v___x_1901_;
}
}
}
static lean_object* _init_l_Lean_Options_toLinterOptions___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_1902_; lean_object* v___x_1903_; 
v___x_1902_ = l_Lean_Linter_instInhabitedLinterSetsState_default;
v___x_1903_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_1902_);
return v___x_1903_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__0___redArg(lean_object* v_o_1904_, lean_object* v___y_1905_){
_start:
{
lean_object* v___x_1907_; lean_object* v_env_1908_; lean_object* v___x_1909_; lean_object* v_toEnvExtension_1910_; lean_object* v_asyncMode_1911_; lean_object* v___x_1912_; uint8_t v___x_1913_; lean_object* v___x_1914_; lean_object* v___x_1915_; lean_object* v_state_1916_; lean_object* v_merged_1917_; lean_object* v___x_1919_; uint8_t v_isShared_1920_; uint8_t v_isSharedCheck_1925_; 
v___x_1907_ = lean_st_ref_get(v___y_1905_);
v_env_1908_ = lean_ctor_get(v___x_1907_, 0);
lean_inc_ref(v_env_1908_);
lean_dec(v___x_1907_);
v___x_1909_ = l_Lean_Linter_linterSetsExt;
v_toEnvExtension_1910_ = lean_ctor_get(v___x_1909_, 0);
v_asyncMode_1911_ = lean_ctor_get(v_toEnvExtension_1910_, 2);
v___x_1912_ = lean_box(0);
v___x_1913_ = 0;
v___x_1914_ = lean_obj_once(&l_Lean_Options_toLinterOptions___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__0___redArg___closed__0, &l_Lean_Options_toLinterOptions___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__0___redArg___closed__0_once, _init_l_Lean_Options_toLinterOptions___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__0___redArg___closed__0);
v___x_1915_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1914_, v_toEnvExtension_1910_, v_env_1908_, v_asyncMode_1911_, v___x_1912_, v___x_1913_);
lean_dec_ref(v_env_1908_);
v_state_1916_ = lean_ctor_get(v___x_1915_, 1);
lean_inc(v_state_1916_);
lean_dec(v___x_1915_);
v_merged_1917_ = lean_ctor_get(v_state_1916_, 0);
v_isSharedCheck_1925_ = !lean_is_exclusive(v_state_1916_);
if (v_isSharedCheck_1925_ == 0)
{
lean_object* v_unused_1926_; 
v_unused_1926_ = lean_ctor_get(v_state_1916_, 1);
lean_dec(v_unused_1926_);
v___x_1919_ = v_state_1916_;
v_isShared_1920_ = v_isSharedCheck_1925_;
goto v_resetjp_1918_;
}
else
{
lean_inc(v_merged_1917_);
lean_dec(v_state_1916_);
v___x_1919_ = lean_box(0);
v_isShared_1920_ = v_isSharedCheck_1925_;
goto v_resetjp_1918_;
}
v_resetjp_1918_:
{
lean_object* v___x_1922_; 
if (v_isShared_1920_ == 0)
{
lean_ctor_set(v___x_1919_, 1, v_merged_1917_);
lean_ctor_set(v___x_1919_, 0, v_o_1904_);
v___x_1922_ = v___x_1919_;
goto v_reusejp_1921_;
}
else
{
lean_object* v_reuseFailAlloc_1924_; 
v_reuseFailAlloc_1924_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1924_, 0, v_o_1904_);
lean_ctor_set(v_reuseFailAlloc_1924_, 1, v_merged_1917_);
v___x_1922_ = v_reuseFailAlloc_1924_;
goto v_reusejp_1921_;
}
v_reusejp_1921_:
{
lean_object* v___x_1923_; 
v___x_1923_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1923_, 0, v___x_1922_);
return v___x_1923_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__0___redArg___boxed(lean_object* v_o_1927_, lean_object* v___y_1928_, lean_object* v___y_1929_){
_start:
{
lean_object* v_res_1930_; 
v_res_1930_ = l_Lean_Options_toLinterOptions___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__0___redArg(v_o_1927_, v___y_1928_);
lean_dec(v___y_1928_);
return v_res_1930_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__0(lean_object* v_o_1931_, lean_object* v___y_1932_, lean_object* v___y_1933_){
_start:
{
lean_object* v___x_1935_; 
v___x_1935_ = l_Lean_Options_toLinterOptions___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__0___redArg(v_o_1931_, v___y_1933_);
return v___x_1935_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__0___boxed(lean_object* v_o_1936_, lean_object* v___y_1937_, lean_object* v___y_1938_, lean_object* v___y_1939_){
_start:
{
lean_object* v_res_1940_; 
v_res_1940_ = l_Lean_Options_toLinterOptions___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__0(v_o_1936_, v___y_1937_, v___y_1938_);
lean_dec(v___y_1938_);
lean_dec_ref(v___y_1937_);
return v_res_1940_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__2(lean_object* v_opts_1941_, lean_object* v_opt_1942_){
_start:
{
lean_object* v_name_1943_; lean_object* v_defValue_1944_; lean_object* v_map_1945_; lean_object* v___x_1946_; 
v_name_1943_ = lean_ctor_get(v_opt_1942_, 0);
v_defValue_1944_ = lean_ctor_get(v_opt_1942_, 1);
v_map_1945_ = lean_ctor_get(v_opts_1941_, 0);
v___x_1946_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1945_, v_name_1943_);
if (!lean_is_scalar(v___x_1946_))
{
lean_object* v_val_1947_; 
v_val_1947_ = lean_ctor_get(v___x_1946_, 0);
lean_inc(v_val_1947_);
lean_dec_ref_known(v___x_1946_, 1);
if (lean_obj_tag(v_val_1947_) == 3)
{
lean_object* v_v_1948_; 
v_v_1948_ = lean_ctor_get(v_val_1947_, 0);
lean_inc(v_v_1948_);
lean_dec_ref_known(v_val_1947_, 1);
return v_v_1948_;
}
else
{
lean_dec(v_val_1947_);
lean_inc(v_defValue_1944_);
return v_defValue_1944_;
}
}
else
{
lean_inc(v_defValue_1944_);
return v_defValue_1944_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__2___boxed(lean_object* v_opts_1949_, lean_object* v_opt_1950_){
_start:
{
lean_object* v_res_1951_; 
v_res_1951_ = l_Lean_Option_get___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__2(v_opts_1949_, v_opt_1950_);
lean_dec_ref(v_opt_1950_);
lean_dec_ref(v_opts_1949_);
return v_res_1951_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___lam__0(lean_object* v_c_1952_, lean_object* v___y_1953_, lean_object* v___y_1954_){
_start:
{
lean_object* v_options_1956_; lean_object* v___x_1957_; lean_object* v_a_1958_; lean_object* v___x_1960_; uint8_t v_isShared_1961_; uint8_t v_isSharedCheck_1968_; 
v_options_1956_ = lean_ctor_get(v_c_1952_, 6);
lean_inc_ref(v_options_1956_);
lean_dec_ref(v_c_1952_);
v___x_1957_ = l_Lean_Options_toLinterOptions___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__0___redArg(v_options_1956_, v___y_1954_);
v_a_1958_ = lean_ctor_get(v___x_1957_, 0);
v_isSharedCheck_1968_ = !lean_is_exclusive(v___x_1957_);
if (v_isSharedCheck_1968_ == 0)
{
v___x_1960_ = v___x_1957_;
v_isShared_1961_ = v_isSharedCheck_1968_;
goto v_resetjp_1959_;
}
else
{
lean_inc(v_a_1958_);
lean_dec(v___x_1957_);
v___x_1960_ = lean_box(0);
v_isShared_1961_ = v_isSharedCheck_1968_;
goto v_resetjp_1959_;
}
v_resetjp_1959_:
{
lean_object* v___x_1962_; uint8_t v___x_1963_; lean_object* v___x_1964_; lean_object* v___x_1966_; 
v___x_1962_ = l_Lean_linter_doc_deferred;
v___x_1963_ = l_Lean_Linter_getLinterValue(v___x_1962_, v_a_1958_);
lean_dec(v_a_1958_);
v___x_1964_ = lean_box(v___x_1963_);
if (v_isShared_1961_ == 0)
{
lean_ctor_set(v___x_1960_, 0, v___x_1964_);
v___x_1966_ = v___x_1960_;
goto v_reusejp_1965_;
}
else
{
lean_object* v_reuseFailAlloc_1967_; 
v_reuseFailAlloc_1967_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1967_, 0, v___x_1964_);
v___x_1966_ = v_reuseFailAlloc_1967_;
goto v_reusejp_1965_;
}
v_reusejp_1965_:
{
return v___x_1966_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___lam__0___boxed(lean_object* v_c_1969_, lean_object* v___y_1970_, lean_object* v___y_1971_, lean_object* v___y_1972_){
_start:
{
lean_object* v_res_1973_; 
v_res_1973_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___lam__0(v_c_1969_, v___y_1970_, v___y_1971_);
lean_dec(v___y_1971_);
lean_dec_ref(v___y_1970_);
return v_res_1973_;
}
}
LEAN_EXPORT uint8_t l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___lam__1(lean_object* v_pkgRoot_1974_, lean_object* v_docCheckedModules_1975_, uint8_t v___y_1976_, lean_object* v_m_1977_){
_start:
{
uint8_t v___x_1978_; 
v___x_1978_ = l_Lean_Name_isPrefixOf(v_pkgRoot_1974_, v_m_1977_);
if (v___x_1978_ == 0)
{
return v___x_1978_;
}
else
{
uint8_t v___x_1979_; 
v___x_1979_ = l_Lean_NameSet_contains(v_docCheckedModules_1975_, v_m_1977_);
if (v___x_1979_ == 0)
{
return v___y_1976_;
}
else
{
uint8_t v___x_1980_; 
v___x_1980_ = 0;
return v___x_1980_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___lam__1___boxed(lean_object* v_pkgRoot_1981_, lean_object* v_docCheckedModules_1982_, lean_object* v___y_1983_, lean_object* v_m_1984_){
_start:
{
uint8_t v___y_6779__boxed_1985_; uint8_t v_res_1986_; lean_object* v_r_1987_; 
v___y_6779__boxed_1985_ = lean_unbox(v___y_1983_);
v_res_1986_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___lam__1(v_pkgRoot_1981_, v_docCheckedModules_1982_, v___y_6779__boxed_1985_, v_m_1984_);
lean_dec(v_m_1984_);
lean_dec(v_docCheckedModules_1982_);
lean_dec(v_pkgRoot_1981_);
v_r_1987_ = lean_box(v_res_1986_);
return v_r_1987_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4(uint8_t v___x_1995_, lean_object* v_sp_1996_, lean_object* v_as_1997_, size_t v_sz_1998_, size_t v_i_1999_, lean_object* v_b_2000_, lean_object* v___y_2001_, lean_object* v___y_2002_){
_start:
{
lean_object* v_a_2005_; uint8_t v_unlocated_2009_; 
v_unlocated_2009_ = lean_usize_dec_lt(v_i_1999_, v_sz_1998_);
if (v_unlocated_2009_ == 0)
{
lean_object* v___x_2010_; 
lean_dec(v_sp_1996_);
v___x_2010_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2010_, 0, v_b_2000_);
return v___x_2010_;
}
else
{
lean_object* v_a_2011_; lean_object* v_snd_2012_; lean_object* v_fst_2013_; lean_object* v___x_2015_; uint8_t v_isShared_2016_; uint8_t v_isSharedCheck_2135_; 
v_a_2011_ = lean_array_uget_borrowed(v_as_1997_, v_i_1999_);
v_snd_2012_ = lean_ctor_get(v_a_2011_, 1);
lean_inc(v_snd_2012_);
v_fst_2013_ = lean_ctor_get(v_snd_2012_, 0);
v_isSharedCheck_2135_ = !lean_is_exclusive(v_snd_2012_);
if (v_isSharedCheck_2135_ == 0)
{
lean_object* v_unused_2136_; 
v_unused_2136_ = lean_ctor_get(v_snd_2012_, 1);
lean_dec(v_unused_2136_);
v___x_2015_ = v_snd_2012_;
v_isShared_2016_ = v_isSharedCheck_2135_;
goto v_resetjp_2014_;
}
else
{
lean_inc(v_fst_2013_);
lean_dec(v_snd_2012_);
v___x_2015_ = lean_box(0);
v_isShared_2016_ = v_isSharedCheck_2135_;
goto v_resetjp_2014_;
}
v_resetjp_2014_:
{
lean_object* v_fst_2017_; lean_object* v_fst_2018_; lean_object* v_snd_2019_; lean_object* v___x_2021_; uint8_t v_isShared_2022_; uint8_t v_isSharedCheck_2134_; 
v_fst_2017_ = lean_ctor_get(v_a_2011_, 0);
v_fst_2018_ = lean_ctor_get(v_b_2000_, 0);
v_snd_2019_ = lean_ctor_get(v_b_2000_, 1);
v_isSharedCheck_2134_ = !lean_is_exclusive(v_b_2000_);
if (v_isSharedCheck_2134_ == 0)
{
v___x_2021_ = v_b_2000_;
v_isShared_2022_ = v_isSharedCheck_2134_;
goto v_resetjp_2020_;
}
else
{
lean_inc(v_snd_2019_);
lean_inc(v_fst_2018_);
lean_dec(v_b_2000_);
v___x_2021_ = lean_box(0);
v_isShared_2022_ = v_isSharedCheck_2134_;
goto v_resetjp_2020_;
}
v_resetjp_2020_:
{
lean_object* v_site_2023_; lean_object* v___x_2024_; 
v_site_2023_ = lean_ctor_get(v_fst_2013_, 0);
lean_inc_ref_n(v_site_2023_, 2);
lean_dec(v_fst_2013_);
v___x_2024_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f(v_fst_2017_, v_site_2023_, v___y_2001_, v___y_2002_);
if (lean_ptr_tag(v___x_2024_) == 0)
{
lean_object* v_a_2025_; 
v_a_2025_ = lean_ctor_get(v___x_2024_, 0);
lean_inc(v_a_2025_);
lean_dec_ref_known(v___x_2024_, 1);
if (!lean_is_scalar(v_a_2025_))
{
lean_object* v_val_2061_; lean_object* v___x_2063_; uint8_t v_isShared_2064_; uint8_t v_isSharedCheck_2125_; 
lean_dec_ref(v_site_2023_);
v_val_2061_ = lean_ctor_get(v_a_2025_, 0);
v_isSharedCheck_2125_ = !lean_is_exclusive(v_a_2025_);
if (v_isSharedCheck_2125_ == 0)
{
v___x_2063_ = v_a_2025_;
v_isShared_2064_ = v_isSharedCheck_2125_;
goto v_resetjp_2062_;
}
else
{
lean_inc(v_val_2061_);
lean_dec(v_a_2025_);
v___x_2063_ = lean_box(0);
v_isShared_2064_ = v_isSharedCheck_2125_;
goto v_resetjp_2062_;
}
v_resetjp_2062_:
{
lean_object* v_ref_2065_; lean_object* v___x_2066_; lean_object* v___x_2067_; 
v_ref_2065_ = lean_ctor_get(v___y_2001_, 2);
v___x_2066_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__4));
lean_inc(v_fst_2017_);
lean_inc(v_sp_1996_);
v___x_2067_ = l_Lean_SearchPath_findWithExt(v_sp_1996_, v___x_2066_, v_fst_2017_);
if (lean_ptr_tag(v___x_2067_) == 0)
{
lean_object* v_a_2068_; 
v_a_2068_ = lean_ctor_get(v___x_2067_, 0);
lean_inc(v_a_2068_);
lean_dec_ref_known(v___x_2067_, 1);
if (!lean_is_scalar(v_a_2068_))
{
lean_object* v_val_2101_; lean_object* v___x_2102_; lean_object* v_name_2103_; lean_object* v___x_2104_; lean_object* v___x_2105_; lean_object* v___x_2107_; 
lean_del_object(v___x_2063_);
lean_del_object(v___x_2015_);
v_val_2101_ = lean_ctor_get(v_a_2068_, 0);
lean_inc(v_val_2101_);
lean_dec_ref_known(v_a_2068_, 1);
v___x_2102_ = l_Lean_linter_doc_deferred;
v_name_2103_ = lean_ctor_get(v___x_2102_, 0);
lean_inc(v_name_2103_);
v___x_2104_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2104_, 0, v_val_2101_);
lean_ctor_set(v___x_2104_, 1, v_val_2061_);
lean_ctor_set(v___x_2104_, 2, v_name_2103_);
v___x_2105_ = lean_array_push(v_fst_2018_, v___x_2104_);
if (v_isShared_2022_ == 0)
{
lean_ctor_set(v___x_2021_, 0, v___x_2105_);
v___x_2107_ = v___x_2021_;
goto v_reusejp_2106_;
}
else
{
lean_object* v_reuseFailAlloc_2108_; 
v_reuseFailAlloc_2108_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2108_, 0, v___x_2105_);
lean_ctor_set(v_reuseFailAlloc_2108_, 1, v_snd_2019_);
v___x_2107_ = v_reuseFailAlloc_2108_;
goto v_reusejp_2106_;
}
v_reusejp_2106_:
{
v_a_2005_ = v___x_2107_;
goto v___jp_2004_;
}
}
else
{
lean_object* v___x_2069_; lean_object* v_name_2070_; lean_object* v___x_2071_; lean_object* v___x_2072_; lean_object* v___x_2073_; lean_object* v___x_2074_; lean_object* v___x_2075_; lean_object* v___x_2076_; lean_object* v___x_2077_; lean_object* v___x_2078_; lean_object* v___x_2079_; lean_object* v___x_2080_; 
lean_dec(v_val_2061_);
lean_dec(v_snd_2019_);
v___x_2069_ = l_Lean_linter_doc_deferred;
v_name_2070_ = lean_ctor_get(v___x_2069_, 0);
v___x_2071_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__5));
lean_inc(v_fst_2017_);
v___x_2072_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_fst_2017_, v___x_1995_);
v___x_2073_ = lean_string_append(v___x_2071_, v___x_2072_);
lean_dec_ref(v___x_2072_);
v___x_2074_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__6));
v___x_2075_ = lean_string_append(v___x_2073_, v___x_2074_);
lean_inc(v_name_2070_);
v___x_2076_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_2070_, v___x_1995_);
v___x_2077_ = lean_string_append(v___x_2075_, v___x_2076_);
lean_dec_ref(v___x_2076_);
v___x_2078_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__3));
v___x_2079_ = lean_string_append(v___x_2077_, v___x_2078_);
v___x_2080_ = l_IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17(v___x_2079_);
if (lean_ptr_tag(v___x_2080_) == 0)
{
lean_object* v___x_2081_; lean_object* v___x_2083_; 
lean_dec_ref_known(v___x_2080_, 1);
lean_del_object(v___x_2063_);
lean_del_object(v___x_2015_);
v___x_2081_ = lean_box(v_unlocated_2009_);
if (v_isShared_2022_ == 0)
{
lean_ctor_set(v___x_2021_, 1, v___x_2081_);
v___x_2083_ = v___x_2021_;
goto v_reusejp_2082_;
}
else
{
lean_object* v_reuseFailAlloc_2084_; 
v_reuseFailAlloc_2084_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2084_, 0, v_fst_2018_);
lean_ctor_set(v_reuseFailAlloc_2084_, 1, v___x_2081_);
v___x_2083_ = v_reuseFailAlloc_2084_;
goto v_reusejp_2082_;
}
v_reusejp_2082_:
{
v_a_2005_ = v___x_2083_;
goto v___jp_2004_;
}
}
else
{
lean_object* v_a_2085_; lean_object* v___x_2087_; uint8_t v_isShared_2088_; uint8_t v_isSharedCheck_2100_; 
lean_del_object(v___x_2021_);
lean_dec(v_fst_2018_);
lean_dec(v_sp_1996_);
v_a_2085_ = lean_ctor_get(v___x_2080_, 0);
v_isSharedCheck_2100_ = !lean_is_exclusive(v___x_2080_);
if (v_isSharedCheck_2100_ == 0)
{
v___x_2087_ = v___x_2080_;
v_isShared_2088_ = v_isSharedCheck_2100_;
goto v_resetjp_2086_;
}
else
{
lean_inc(v_a_2085_);
lean_dec(v___x_2080_);
v___x_2087_ = lean_box(0);
v_isShared_2088_ = v_isSharedCheck_2100_;
goto v_resetjp_2086_;
}
v_resetjp_2086_:
{
lean_object* v___x_2089_; lean_object* v___x_2091_; 
v___x_2089_ = lean_io_error_to_string(v_a_2085_);
if (v_isShared_2064_ == 0)
{
lean_ctor_set_tag(v___x_2063_, 3);
lean_ctor_set(v___x_2063_, 0, v___x_2089_);
v___x_2091_ = v___x_2063_;
goto v_reusejp_2090_;
}
else
{
lean_object* v_reuseFailAlloc_2099_; 
v_reuseFailAlloc_2099_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2099_, 0, v___x_2089_);
v___x_2091_ = v_reuseFailAlloc_2099_;
goto v_reusejp_2090_;
}
v_reusejp_2090_:
{
lean_object* v___x_2092_; lean_object* v___x_2094_; 
v___x_2092_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2092_, 0, v___x_2091_);
lean_inc(v_ref_2065_);
if (v_isShared_2016_ == 0)
{
lean_ctor_set(v___x_2015_, 1, v___x_2092_);
lean_ctor_set(v___x_2015_, 0, v_ref_2065_);
v___x_2094_ = v___x_2015_;
goto v_reusejp_2093_;
}
else
{
lean_object* v_reuseFailAlloc_2098_; 
v_reuseFailAlloc_2098_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2098_, 0, v_ref_2065_);
lean_ctor_set(v_reuseFailAlloc_2098_, 1, v___x_2092_);
v___x_2094_ = v_reuseFailAlloc_2098_;
goto v_reusejp_2093_;
}
v_reusejp_2093_:
{
lean_object* v___x_2096_; 
if (v_isShared_2088_ == 0)
{
lean_ctor_set(v___x_2087_, 0, v___x_2094_);
v___x_2096_ = v___x_2087_;
goto v_reusejp_2095_;
}
else
{
lean_object* v_reuseFailAlloc_2097_; 
v_reuseFailAlloc_2097_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2097_, 0, v___x_2094_);
v___x_2096_ = v_reuseFailAlloc_2097_;
goto v_reusejp_2095_;
}
v_reusejp_2095_:
{
return v___x_2096_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_2109_; lean_object* v___x_2111_; uint8_t v_isShared_2112_; uint8_t v_isSharedCheck_2124_; 
lean_dec(v_val_2061_);
lean_del_object(v___x_2021_);
lean_dec(v_snd_2019_);
lean_dec(v_fst_2018_);
lean_dec(v_sp_1996_);
v_a_2109_ = lean_ctor_get(v___x_2067_, 0);
v_isSharedCheck_2124_ = !lean_is_exclusive(v___x_2067_);
if (v_isSharedCheck_2124_ == 0)
{
v___x_2111_ = v___x_2067_;
v_isShared_2112_ = v_isSharedCheck_2124_;
goto v_resetjp_2110_;
}
else
{
lean_inc(v_a_2109_);
lean_dec(v___x_2067_);
v___x_2111_ = lean_box(0);
v_isShared_2112_ = v_isSharedCheck_2124_;
goto v_resetjp_2110_;
}
v_resetjp_2110_:
{
lean_object* v___x_2113_; lean_object* v___x_2115_; 
v___x_2113_ = lean_io_error_to_string(v_a_2109_);
if (v_isShared_2064_ == 0)
{
lean_ctor_set_tag(v___x_2063_, 3);
lean_ctor_set(v___x_2063_, 0, v___x_2113_);
v___x_2115_ = v___x_2063_;
goto v_reusejp_2114_;
}
else
{
lean_object* v_reuseFailAlloc_2123_; 
v_reuseFailAlloc_2123_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2123_, 0, v___x_2113_);
v___x_2115_ = v_reuseFailAlloc_2123_;
goto v_reusejp_2114_;
}
v_reusejp_2114_:
{
lean_object* v___x_2116_; lean_object* v___x_2118_; 
v___x_2116_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2116_, 0, v___x_2115_);
lean_inc(v_ref_2065_);
if (v_isShared_2016_ == 0)
{
lean_ctor_set(v___x_2015_, 1, v___x_2116_);
lean_ctor_set(v___x_2015_, 0, v_ref_2065_);
v___x_2118_ = v___x_2015_;
goto v_reusejp_2117_;
}
else
{
lean_object* v_reuseFailAlloc_2122_; 
v_reuseFailAlloc_2122_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2122_, 0, v_ref_2065_);
lean_ctor_set(v_reuseFailAlloc_2122_, 1, v___x_2116_);
v___x_2118_ = v_reuseFailAlloc_2122_;
goto v_reusejp_2117_;
}
v_reusejp_2117_:
{
lean_object* v___x_2120_; 
if (v_isShared_2112_ == 0)
{
lean_ctor_set(v___x_2111_, 0, v___x_2118_);
v___x_2120_ = v___x_2111_;
goto v_reusejp_2119_;
}
else
{
lean_object* v_reuseFailAlloc_2121_; 
v_reuseFailAlloc_2121_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2121_, 0, v___x_2118_);
v___x_2120_ = v_reuseFailAlloc_2121_;
goto v_reusejp_2119_;
}
v_reusejp_2119_:
{
return v___x_2120_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_2026_; lean_object* v_name_2027_; lean_object* v_ref_2028_; lean_object* v___x_2029_; lean_object* v___x_2030_; lean_object* v___x_2031_; lean_object* v___x_2032_; lean_object* v___x_2033_; lean_object* v___x_2034_; lean_object* v___x_2035_; lean_object* v___x_2036_; lean_object* v___x_2037_; lean_object* v___x_2038_; lean_object* v___x_2039_; lean_object* v___x_2040_; lean_object* v___x_2041_; lean_object* v___x_2042_; 
lean_dec(v_snd_2019_);
v___x_2026_ = l_Lean_linter_doc_deferred;
v_name_2027_ = lean_ctor_get(v___x_2026_, 0);
v_ref_2028_ = lean_ctor_get(v___y_2001_, 2);
lean_inc(v_fst_2017_);
v___x_2029_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_fst_2017_, v___x_1995_);
v___x_2030_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__0));
v___x_2031_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_describeSite(v_site_2023_);
v___x_2032_ = lean_string_append(v___x_2030_, v___x_2031_);
lean_dec_ref(v___x_2031_);
v___x_2033_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__1));
v___x_2034_ = lean_string_append(v___x_2032_, v___x_2033_);
v___x_2035_ = lean_string_append(v___x_2034_, v___x_2029_);
lean_dec_ref(v___x_2029_);
v___x_2036_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__2));
v___x_2037_ = lean_string_append(v___x_2035_, v___x_2036_);
lean_inc(v_name_2027_);
v___x_2038_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_2027_, v___x_1995_);
v___x_2039_ = lean_string_append(v___x_2037_, v___x_2038_);
lean_dec_ref(v___x_2038_);
v___x_2040_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__3));
v___x_2041_ = lean_string_append(v___x_2039_, v___x_2040_);
v___x_2042_ = l_IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17(v___x_2041_);
if (lean_ptr_tag(v___x_2042_) == 0)
{
lean_object* v___x_2043_; lean_object* v___x_2045_; 
lean_dec_ref_known(v___x_2042_, 1);
lean_del_object(v___x_2015_);
v___x_2043_ = lean_box(v_unlocated_2009_);
if (v_isShared_2022_ == 0)
{
lean_ctor_set(v___x_2021_, 1, v___x_2043_);
v___x_2045_ = v___x_2021_;
goto v_reusejp_2044_;
}
else
{
lean_object* v_reuseFailAlloc_2046_; 
v_reuseFailAlloc_2046_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2046_, 0, v_fst_2018_);
lean_ctor_set(v_reuseFailAlloc_2046_, 1, v___x_2043_);
v___x_2045_ = v_reuseFailAlloc_2046_;
goto v_reusejp_2044_;
}
v_reusejp_2044_:
{
v_a_2005_ = v___x_2045_;
goto v___jp_2004_;
}
}
else
{
lean_object* v_a_2047_; lean_object* v___x_2049_; uint8_t v_isShared_2050_; uint8_t v_isSharedCheck_2060_; 
lean_del_object(v___x_2021_);
lean_dec(v_fst_2018_);
lean_dec(v_sp_1996_);
v_a_2047_ = lean_ctor_get(v___x_2042_, 0);
v_isSharedCheck_2060_ = !lean_is_exclusive(v___x_2042_);
if (v_isSharedCheck_2060_ == 0)
{
v___x_2049_ = v___x_2042_;
v_isShared_2050_ = v_isSharedCheck_2060_;
goto v_resetjp_2048_;
}
else
{
lean_inc(v_a_2047_);
lean_dec(v___x_2042_);
v___x_2049_ = lean_box(0);
v_isShared_2050_ = v_isSharedCheck_2060_;
goto v_resetjp_2048_;
}
v_resetjp_2048_:
{
lean_object* v___x_2051_; lean_object* v___x_2052_; lean_object* v___x_2053_; lean_object* v___x_2055_; 
v___x_2051_ = lean_io_error_to_string(v_a_2047_);
v___x_2052_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2052_, 0, v___x_2051_);
v___x_2053_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2053_, 0, v___x_2052_);
lean_inc(v_ref_2028_);
if (v_isShared_2016_ == 0)
{
lean_ctor_set(v___x_2015_, 1, v___x_2053_);
lean_ctor_set(v___x_2015_, 0, v_ref_2028_);
v___x_2055_ = v___x_2015_;
goto v_reusejp_2054_;
}
else
{
lean_object* v_reuseFailAlloc_2059_; 
v_reuseFailAlloc_2059_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2059_, 0, v_ref_2028_);
lean_ctor_set(v_reuseFailAlloc_2059_, 1, v___x_2053_);
v___x_2055_ = v_reuseFailAlloc_2059_;
goto v_reusejp_2054_;
}
v_reusejp_2054_:
{
lean_object* v___x_2057_; 
if (v_isShared_2050_ == 0)
{
lean_ctor_set(v___x_2049_, 0, v___x_2055_);
v___x_2057_ = v___x_2049_;
goto v_reusejp_2056_;
}
else
{
lean_object* v_reuseFailAlloc_2058_; 
v_reuseFailAlloc_2058_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2058_, 0, v___x_2055_);
v___x_2057_ = v_reuseFailAlloc_2058_;
goto v_reusejp_2056_;
}
v_reusejp_2056_:
{
return v___x_2057_;
}
}
}
}
}
}
else
{
lean_object* v_a_2126_; lean_object* v___x_2128_; uint8_t v_isShared_2129_; uint8_t v_isSharedCheck_2133_; 
lean_dec_ref(v_site_2023_);
lean_del_object(v___x_2021_);
lean_dec(v_snd_2019_);
lean_dec(v_fst_2018_);
lean_del_object(v___x_2015_);
lean_dec(v_sp_1996_);
v_a_2126_ = lean_ctor_get(v___x_2024_, 0);
v_isSharedCheck_2133_ = !lean_is_exclusive(v___x_2024_);
if (v_isSharedCheck_2133_ == 0)
{
v___x_2128_ = v___x_2024_;
v_isShared_2129_ = v_isSharedCheck_2133_;
goto v_resetjp_2127_;
}
else
{
lean_inc(v_a_2126_);
lean_dec(v___x_2024_);
v___x_2128_ = lean_box(0);
v_isShared_2129_ = v_isSharedCheck_2133_;
goto v_resetjp_2127_;
}
v_resetjp_2127_:
{
lean_object* v___x_2131_; 
if (v_isShared_2129_ == 0)
{
v___x_2131_ = v___x_2128_;
goto v_reusejp_2130_;
}
else
{
lean_object* v_reuseFailAlloc_2132_; 
v_reuseFailAlloc_2132_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2132_, 0, v_a_2126_);
v___x_2131_ = v_reuseFailAlloc_2132_;
goto v_reusejp_2130_;
}
v_reusejp_2130_:
{
return v___x_2131_;
}
}
}
}
}
}
v___jp_2004_:
{
size_t v___x_2006_; size_t v___x_2007_; 
v___x_2006_ = ((size_t)1ULL);
v___x_2007_ = lean_usize_add(v_i_1999_, v___x_2006_);
v_i_1999_ = v___x_2007_;
v_b_2000_ = v_a_2005_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___boxed(lean_object* v___x_2137_, lean_object* v_sp_2138_, lean_object* v_as_2139_, lean_object* v_sz_2140_, lean_object* v_i_2141_, lean_object* v_b_2142_, lean_object* v___y_2143_, lean_object* v___y_2144_, lean_object* v___y_2145_){
_start:
{
uint8_t v___x_6803__boxed_2146_; size_t v_sz_boxed_2147_; size_t v_i_boxed_2148_; lean_object* v_res_2149_; 
v___x_6803__boxed_2146_ = lean_unbox(v___x_2137_);
v_sz_boxed_2147_ = lean_unbox_usize(v_sz_2140_);
lean_dec(v_sz_2140_);
v_i_boxed_2148_ = lean_unbox_usize(v_i_2141_);
lean_dec(v_i_2141_);
v_res_2149_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4(v___x_6803__boxed_2146_, v_sp_2138_, v_as_2139_, v_sz_boxed_2147_, v_i_boxed_2148_, v_b_2142_, v___y_2143_, v___y_2144_);
lean_dec(v___y_2144_);
lean_dec_ref(v___y_2143_);
lean_dec_ref(v_as_2139_);
return v_res_2149_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___redArg(lean_object* v_sp_2156_, uint8_t v___y_2157_, lean_object* v_as_2158_, size_t v_sz_2159_, size_t v_i_2160_, lean_object* v_b_2161_, lean_object* v___y_2162_){
_start:
{
lean_object* v_a_2165_; uint8_t v___x_2169_; 
v___x_2169_ = lean_usize_dec_lt(v_i_2160_, v_sz_2159_);
if (v___x_2169_ == 0)
{
lean_object* v___x_2170_; 
lean_dec(v_sp_2156_);
v___x_2170_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2170_, 0, v_b_2161_);
return v___x_2170_;
}
else
{
lean_object* v_a_2171_; lean_object* v_snd_2172_; lean_object* v_fst_2173_; lean_object* v_fst_2174_; lean_object* v_snd_2175_; lean_object* v___x_2177_; uint8_t v_isShared_2178_; uint8_t v_isSharedCheck_2268_; 
v_a_2171_ = lean_array_uget_borrowed(v_as_2158_, v_i_2160_);
v_snd_2172_ = lean_ctor_get(v_a_2171_, 1);
lean_inc(v_snd_2172_);
v_fst_2173_ = lean_ctor_get(v_snd_2172_, 0);
lean_inc(v_fst_2173_);
v_fst_2174_ = lean_ctor_get(v_a_2171_, 0);
v_snd_2175_ = lean_ctor_get(v_snd_2172_, 1);
v_isSharedCheck_2268_ = !lean_is_exclusive(v_snd_2172_);
if (v_isSharedCheck_2268_ == 0)
{
lean_object* v_unused_2269_; 
v_unused_2269_ = lean_ctor_get(v_snd_2172_, 0);
lean_dec(v_unused_2269_);
v___x_2177_ = v_snd_2172_;
v_isShared_2178_ = v_isSharedCheck_2268_;
goto v_resetjp_2176_;
}
else
{
lean_inc(v_snd_2175_);
lean_dec(v_snd_2172_);
v___x_2177_ = lean_box(0);
v_isShared_2178_ = v_isSharedCheck_2268_;
goto v_resetjp_2176_;
}
v_resetjp_2176_:
{
lean_object* v_site_2179_; lean_object* v_sourceString_2180_; lean_object* v___x_2181_; lean_object* v___y_2183_; lean_object* v___x_2260_; lean_object* v___x_2261_; uint8_t v___x_2262_; 
v_site_2179_ = lean_ctor_get(v_fst_2173_, 0);
lean_inc_ref(v_site_2179_);
v_sourceString_2180_ = lean_ctor_get(v_fst_2173_, 2);
lean_inc_ref(v_sourceString_2180_);
lean_dec(v_fst_2173_);
v___x_2181_ = lean_box(0);
v___x_2260_ = lean_string_utf8_byte_size(v_sourceString_2180_);
v___x_2261_ = lean_unsigned_to_nat(0u);
v___x_2262_ = lean_nat_dec_eq(v___x_2260_, v___x_2261_);
if (v___x_2262_ == 0)
{
lean_object* v___x_2263_; lean_object* v___x_2264_; lean_object* v___x_2265_; lean_object* v___x_2266_; 
v___x_2263_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___redArg___closed__4));
v___x_2264_ = lean_string_append(v___x_2263_, v_sourceString_2180_);
lean_dec_ref(v_sourceString_2180_);
v___x_2265_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___redArg___closed__5));
v___x_2266_ = lean_string_append(v___x_2264_, v___x_2265_);
v___y_2183_ = v___x_2266_;
goto v___jp_2182_;
}
else
{
lean_object* v___x_2267_; 
lean_dec_ref(v_sourceString_2180_);
v___x_2267_ = ((lean_object*)(l_Lake_BuiltinLint_instInhabitedExceptionRecord_default___closed__0));
v___y_2183_ = v___x_2267_;
goto v___jp_2182_;
}
v___jp_2182_:
{
lean_object* v_ref_2184_; lean_object* v___x_2185_; lean_object* v___x_2186_; 
v_ref_2184_ = lean_ctor_get(v___y_2162_, 2);
v___x_2185_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__4));
lean_inc(v_fst_2174_);
lean_inc(v_sp_2156_);
v___x_2186_ = l_Lean_SearchPath_findWithExt(v_sp_2156_, v___x_2185_, v_fst_2174_);
if (lean_ptr_tag(v___x_2186_) == 0)
{
lean_object* v_a_2187_; 
v_a_2187_ = lean_ctor_get(v___x_2186_, 0);
lean_inc(v_a_2187_);
lean_dec_ref_known(v___x_2186_, 1);
if (!lean_is_scalar(v_a_2187_))
{
lean_object* v_val_2215_; lean_object* v___x_2217_; uint8_t v_isShared_2218_; uint8_t v_isSharedCheck_2245_; 
v_val_2215_ = lean_ctor_get(v_a_2187_, 0);
v_isSharedCheck_2245_ = !lean_is_exclusive(v_a_2187_);
if (v_isSharedCheck_2245_ == 0)
{
v___x_2217_ = v_a_2187_;
v_isShared_2218_ = v_isSharedCheck_2245_;
goto v_resetjp_2216_;
}
else
{
lean_inc(v_val_2215_);
lean_dec(v_a_2187_);
v___x_2217_ = lean_box(0);
v_isShared_2218_ = v_isSharedCheck_2245_;
goto v_resetjp_2216_;
}
v_resetjp_2216_:
{
lean_object* v___x_2219_; lean_object* v___x_2220_; lean_object* v___x_2221_; lean_object* v___x_2222_; lean_object* v___x_2223_; lean_object* v___x_2224_; lean_object* v___x_2225_; lean_object* v___x_2226_; lean_object* v___x_2227_; lean_object* v___x_2228_; 
v___x_2219_ = l_Lean_MessageData_toString(v_snd_2175_);
v___x_2220_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___redArg___closed__3));
v___x_2221_ = lean_string_append(v_val_2215_, v___x_2220_);
v___x_2222_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_describeSite(v_site_2179_);
v___x_2223_ = lean_string_append(v___x_2221_, v___x_2222_);
lean_dec_ref(v___x_2222_);
v___x_2224_ = lean_string_append(v___x_2223_, v___y_2183_);
lean_dec_ref(v___y_2183_);
v___x_2225_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___redArg___closed__2));
v___x_2226_ = lean_string_append(v___x_2224_, v___x_2225_);
v___x_2227_ = lean_string_append(v___x_2226_, v___x_2219_);
lean_dec_ref(v___x_2219_);
v___x_2228_ = l_IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17(v___x_2227_);
if (lean_ptr_tag(v___x_2228_) == 0)
{
lean_dec_ref_known(v___x_2228_, 1);
lean_del_object(v___x_2217_);
lean_del_object(v___x_2177_);
v_a_2165_ = v___x_2181_;
goto v___jp_2164_;
}
else
{
lean_object* v_a_2229_; lean_object* v___x_2231_; uint8_t v_isShared_2232_; uint8_t v_isSharedCheck_2244_; 
lean_dec(v_sp_2156_);
v_a_2229_ = lean_ctor_get(v___x_2228_, 0);
v_isSharedCheck_2244_ = !lean_is_exclusive(v___x_2228_);
if (v_isSharedCheck_2244_ == 0)
{
v___x_2231_ = v___x_2228_;
v_isShared_2232_ = v_isSharedCheck_2244_;
goto v_resetjp_2230_;
}
else
{
lean_inc(v_a_2229_);
lean_dec(v___x_2228_);
v___x_2231_ = lean_box(0);
v_isShared_2232_ = v_isSharedCheck_2244_;
goto v_resetjp_2230_;
}
v_resetjp_2230_:
{
lean_object* v___x_2233_; lean_object* v___x_2235_; 
v___x_2233_ = lean_io_error_to_string(v_a_2229_);
if (v_isShared_2218_ == 0)
{
lean_ctor_set_tag(v___x_2217_, 3);
lean_ctor_set(v___x_2217_, 0, v___x_2233_);
v___x_2235_ = v___x_2217_;
goto v_reusejp_2234_;
}
else
{
lean_object* v_reuseFailAlloc_2243_; 
v_reuseFailAlloc_2243_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2243_, 0, v___x_2233_);
v___x_2235_ = v_reuseFailAlloc_2243_;
goto v_reusejp_2234_;
}
v_reusejp_2234_:
{
lean_object* v___x_2236_; lean_object* v___x_2238_; 
v___x_2236_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2236_, 0, v___x_2235_);
lean_inc(v_ref_2184_);
if (v_isShared_2178_ == 0)
{
lean_ctor_set(v___x_2177_, 1, v___x_2236_);
lean_ctor_set(v___x_2177_, 0, v_ref_2184_);
v___x_2238_ = v___x_2177_;
goto v_reusejp_2237_;
}
else
{
lean_object* v_reuseFailAlloc_2242_; 
v_reuseFailAlloc_2242_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2242_, 0, v_ref_2184_);
lean_ctor_set(v_reuseFailAlloc_2242_, 1, v___x_2236_);
v___x_2238_ = v_reuseFailAlloc_2242_;
goto v_reusejp_2237_;
}
v_reusejp_2237_:
{
lean_object* v___x_2240_; 
if (v_isShared_2232_ == 0)
{
lean_ctor_set(v___x_2231_, 0, v___x_2238_);
v___x_2240_ = v___x_2231_;
goto v_reusejp_2239_;
}
else
{
lean_object* v_reuseFailAlloc_2241_; 
v_reuseFailAlloc_2241_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2241_, 0, v___x_2238_);
v___x_2240_ = v_reuseFailAlloc_2241_;
goto v_reusejp_2239_;
}
v_reusejp_2239_:
{
return v___x_2240_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_2188_; lean_object* v___x_2189_; lean_object* v___x_2190_; lean_object* v___x_2191_; lean_object* v___x_2192_; lean_object* v___x_2193_; lean_object* v___x_2194_; lean_object* v___x_2195_; lean_object* v___x_2196_; lean_object* v___x_2197_; lean_object* v___x_2198_; lean_object* v___x_2199_; lean_object* v___x_2200_; 
v___x_2188_ = l_Lean_MessageData_toString(v_snd_2175_);
v___x_2189_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___redArg___closed__0));
lean_inc(v_fst_2174_);
v___x_2190_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_fst_2174_, v___y_2157_);
v___x_2191_ = lean_string_append(v___x_2189_, v___x_2190_);
lean_dec_ref(v___x_2190_);
v___x_2192_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___redArg___closed__1));
v___x_2193_ = lean_string_append(v___x_2191_, v___x_2192_);
v___x_2194_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_describeSite(v_site_2179_);
v___x_2195_ = lean_string_append(v___x_2193_, v___x_2194_);
lean_dec_ref(v___x_2194_);
v___x_2196_ = lean_string_append(v___x_2195_, v___y_2183_);
lean_dec_ref(v___y_2183_);
v___x_2197_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___redArg___closed__2));
v___x_2198_ = lean_string_append(v___x_2196_, v___x_2197_);
v___x_2199_ = lean_string_append(v___x_2198_, v___x_2188_);
lean_dec_ref(v___x_2188_);
v___x_2200_ = l_IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17(v___x_2199_);
if (lean_ptr_tag(v___x_2200_) == 0)
{
lean_dec_ref_known(v___x_2200_, 1);
lean_del_object(v___x_2177_);
v_a_2165_ = v___x_2181_;
goto v___jp_2164_;
}
else
{
lean_object* v_a_2201_; lean_object* v___x_2203_; uint8_t v_isShared_2204_; uint8_t v_isSharedCheck_2214_; 
lean_dec(v_sp_2156_);
v_a_2201_ = lean_ctor_get(v___x_2200_, 0);
v_isSharedCheck_2214_ = !lean_is_exclusive(v___x_2200_);
if (v_isSharedCheck_2214_ == 0)
{
v___x_2203_ = v___x_2200_;
v_isShared_2204_ = v_isSharedCheck_2214_;
goto v_resetjp_2202_;
}
else
{
lean_inc(v_a_2201_);
lean_dec(v___x_2200_);
v___x_2203_ = lean_box(0);
v_isShared_2204_ = v_isSharedCheck_2214_;
goto v_resetjp_2202_;
}
v_resetjp_2202_:
{
lean_object* v___x_2205_; lean_object* v___x_2206_; lean_object* v___x_2207_; lean_object* v___x_2209_; 
v___x_2205_ = lean_io_error_to_string(v_a_2201_);
v___x_2206_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2206_, 0, v___x_2205_);
v___x_2207_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2207_, 0, v___x_2206_);
lean_inc(v_ref_2184_);
if (v_isShared_2178_ == 0)
{
lean_ctor_set(v___x_2177_, 1, v___x_2207_);
lean_ctor_set(v___x_2177_, 0, v_ref_2184_);
v___x_2209_ = v___x_2177_;
goto v_reusejp_2208_;
}
else
{
lean_object* v_reuseFailAlloc_2213_; 
v_reuseFailAlloc_2213_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2213_, 0, v_ref_2184_);
lean_ctor_set(v_reuseFailAlloc_2213_, 1, v___x_2207_);
v___x_2209_ = v_reuseFailAlloc_2213_;
goto v_reusejp_2208_;
}
v_reusejp_2208_:
{
lean_object* v___x_2211_; 
if (v_isShared_2204_ == 0)
{
lean_ctor_set(v___x_2203_, 0, v___x_2209_);
v___x_2211_ = v___x_2203_;
goto v_reusejp_2210_;
}
else
{
lean_object* v_reuseFailAlloc_2212_; 
v_reuseFailAlloc_2212_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2212_, 0, v___x_2209_);
v___x_2211_ = v_reuseFailAlloc_2212_;
goto v_reusejp_2210_;
}
v_reusejp_2210_:
{
return v___x_2211_;
}
}
}
}
}
}
else
{
lean_object* v_a_2246_; lean_object* v___x_2248_; uint8_t v_isShared_2249_; uint8_t v_isSharedCheck_2259_; 
lean_dec_ref(v___y_2183_);
lean_dec_ref(v_site_2179_);
lean_dec(v_snd_2175_);
lean_dec(v_sp_2156_);
v_a_2246_ = lean_ctor_get(v___x_2186_, 0);
v_isSharedCheck_2259_ = !lean_is_exclusive(v___x_2186_);
if (v_isSharedCheck_2259_ == 0)
{
v___x_2248_ = v___x_2186_;
v_isShared_2249_ = v_isSharedCheck_2259_;
goto v_resetjp_2247_;
}
else
{
lean_inc(v_a_2246_);
lean_dec(v___x_2186_);
v___x_2248_ = lean_box(0);
v_isShared_2249_ = v_isSharedCheck_2259_;
goto v_resetjp_2247_;
}
v_resetjp_2247_:
{
lean_object* v___x_2250_; lean_object* v___x_2251_; lean_object* v___x_2252_; lean_object* v___x_2254_; 
v___x_2250_ = lean_io_error_to_string(v_a_2246_);
v___x_2251_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2251_, 0, v___x_2250_);
v___x_2252_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2252_, 0, v___x_2251_);
lean_inc(v_ref_2184_);
if (v_isShared_2178_ == 0)
{
lean_ctor_set(v___x_2177_, 1, v___x_2252_);
lean_ctor_set(v___x_2177_, 0, v_ref_2184_);
v___x_2254_ = v___x_2177_;
goto v_reusejp_2253_;
}
else
{
lean_object* v_reuseFailAlloc_2258_; 
v_reuseFailAlloc_2258_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2258_, 0, v_ref_2184_);
lean_ctor_set(v_reuseFailAlloc_2258_, 1, v___x_2252_);
v___x_2254_ = v_reuseFailAlloc_2258_;
goto v_reusejp_2253_;
}
v_reusejp_2253_:
{
lean_object* v___x_2256_; 
if (v_isShared_2249_ == 0)
{
lean_ctor_set(v___x_2248_, 0, v___x_2254_);
v___x_2256_ = v___x_2248_;
goto v_reusejp_2255_;
}
else
{
lean_object* v_reuseFailAlloc_2257_; 
v_reuseFailAlloc_2257_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2257_, 0, v___x_2254_);
v___x_2256_ = v_reuseFailAlloc_2257_;
goto v_reusejp_2255_;
}
v_reusejp_2255_:
{
return v___x_2256_;
}
}
}
}
}
}
}
v___jp_2164_:
{
size_t v___x_2166_; size_t v___x_2167_; 
v___x_2166_ = ((size_t)1ULL);
v___x_2167_ = lean_usize_add(v_i_2160_, v___x_2166_);
v_i_2160_ = v___x_2167_;
v_b_2161_ = v_a_2165_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___redArg___boxed(lean_object* v_sp_2270_, lean_object* v___y_2271_, lean_object* v_as_2272_, lean_object* v_sz_2273_, lean_object* v_i_2274_, lean_object* v_b_2275_, lean_object* v___y_2276_, lean_object* v___y_2277_){
_start:
{
uint8_t v___y_7085__boxed_2278_; size_t v_sz_boxed_2279_; size_t v_i_boxed_2280_; lean_object* v_res_2281_; 
v___y_7085__boxed_2278_ = lean_unbox(v___y_2271_);
v_sz_boxed_2279_ = lean_unbox_usize(v_sz_2273_);
lean_dec(v_sz_2273_);
v_i_boxed_2280_ = lean_unbox_usize(v_i_2274_);
lean_dec(v_i_2274_);
v_res_2281_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___redArg(v_sp_2270_, v___y_7085__boxed_2278_, v_as_2272_, v_sz_boxed_2279_, v_i_boxed_2280_, v_b_2275_, v___y_2276_);
lean_dec_ref(v___y_2276_);
lean_dec_ref(v_as_2272_);
return v_res_2281_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__1(lean_object* v_pkgRoot_2282_, lean_object* v_as_2283_, size_t v_sz_2284_, size_t v_i_2285_, lean_object* v_b_2286_){
_start:
{
lean_object* v_a_2289_; uint8_t v___x_2293_; 
v___x_2293_ = lean_usize_dec_lt(v_i_2285_, v_sz_2284_);
if (v___x_2293_ == 0)
{
lean_object* v___x_2294_; 
v___x_2294_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2294_, 0, v_b_2286_);
return v___x_2294_;
}
else
{
lean_object* v_a_2295_; uint8_t v___x_2296_; 
v_a_2295_ = lean_array_uget_borrowed(v_as_2283_, v_i_2285_);
v___x_2296_ = l_Lean_Name_isPrefixOf(v_pkgRoot_2282_, v_a_2295_);
if (v___x_2296_ == 0)
{
v_a_2289_ = v_b_2286_;
goto v___jp_2288_;
}
else
{
lean_object* v___x_2297_; 
lean_inc(v_a_2295_);
v___x_2297_ = l_Lean_NameSet_insert(v_b_2286_, v_a_2295_);
v_a_2289_ = v___x_2297_;
goto v___jp_2288_;
}
}
v___jp_2288_:
{
size_t v___x_2290_; size_t v___x_2291_; 
v___x_2290_ = ((size_t)1ULL);
v___x_2291_ = lean_usize_add(v_i_2285_, v___x_2290_);
v_i_2285_ = v___x_2291_;
v_b_2286_ = v_a_2289_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__1___boxed(lean_object* v_pkgRoot_2298_, lean_object* v_as_2299_, lean_object* v_sz_2300_, lean_object* v_i_2301_, lean_object* v_b_2302_, lean_object* v___y_2303_){
_start:
{
size_t v_sz_boxed_2304_; size_t v_i_boxed_2305_; lean_object* v_res_2306_; 
v_sz_boxed_2304_ = lean_unbox_usize(v_sz_2300_);
lean_dec(v_sz_2300_);
v_i_boxed_2305_ = lean_unbox_usize(v_i_2301_);
lean_dec(v_i_2301_);
v_res_2306_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__1(v_pkgRoot_2298_, v_as_2299_, v_sz_boxed_2304_, v_i_boxed_2305_, v_b_2302_);
lean_dec_ref(v_as_2299_);
lean_dec(v_pkgRoot_2298_);
return v_res_2306_;
}
}
static lean_object* _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__5(void){
_start:
{
lean_object* v___x_2313_; lean_object* v___x_2314_; 
v___x_2313_ = l_Lean_Options_empty;
v___x_2314_ = l_Lean_Core_getMaxHeartbeats(v___x_2313_);
return v___x_2314_;
}
}
static uint16_t _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__6(void){
_start:
{
lean_object* v___x_2315_; uint16_t v___x_2316_; 
v___x_2315_ = l_Lean_Options_empty;
v___x_2316_ = l_Lean_OptionFlags_ofOptions(v___x_2315_);
return v___x_2316_;
}
}
static lean_object* _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__7(void){
_start:
{
lean_object* v___x_2317_; lean_object* v___x_2318_; lean_object* v___x_2319_; 
v___x_2317_ = lean_unsigned_to_nat(1u);
v___x_2318_ = l_Lean_firstFrontendMacroScope;
v___x_2319_ = lean_nat_add(v___x_2318_, v___x_2317_);
return v___x_2319_;
}
}
static lean_object* _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__12(void){
_start:
{
lean_object* v___x_2330_; lean_object* v___x_2331_; lean_object* v___x_2332_; 
v___x_2330_ = lean_unsigned_to_nat(32u);
v___x_2331_ = lean_mk_empty_array_with_capacity(v___x_2330_);
v___x_2332_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2332_, 0, v___x_2331_);
return v___x_2332_;
}
}
static lean_object* _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__13(void){
_start:
{
size_t v___x_2333_; lean_object* v___x_2334_; lean_object* v___x_2335_; lean_object* v___x_2336_; lean_object* v___x_2337_; lean_object* v___x_2338_; 
v___x_2333_ = ((size_t)5ULL);
v___x_2334_ = lean_unsigned_to_nat(0u);
v___x_2335_ = lean_unsigned_to_nat(32u);
v___x_2336_ = lean_mk_empty_array_with_capacity(v___x_2335_);
v___x_2337_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__12, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__12_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__12);
v___x_2338_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2338_, 0, v___x_2337_);
lean_ctor_set(v___x_2338_, 1, v___x_2336_);
lean_ctor_set(v___x_2338_, 2, v___x_2334_);
lean_ctor_set(v___x_2338_, 3, v___x_2334_);
lean_ctor_set_usize(v___x_2338_, 4, v___x_2333_);
return v___x_2338_;
}
}
static lean_object* _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__14(void){
_start:
{
lean_object* v___x_2339_; uint64_t v___x_2340_; lean_object* v___x_2341_; 
v___x_2339_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__13, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__13_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__13);
v___x_2340_ = 0ULL;
v___x_2341_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_2341_, 0, v___x_2339_);
lean_ctor_set_uint64(v___x_2341_, sizeof(void*)*1, v___x_2340_);
return v___x_2341_;
}
}
static lean_object* _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__15(void){
_start:
{
lean_object* v___x_2342_; 
v___x_2342_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_2342_;
}
}
static lean_object* _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__16(void){
_start:
{
lean_object* v___x_2343_; lean_object* v___x_2344_; 
v___x_2343_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__15, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__15_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__15);
v___x_2344_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2344_, 0, v___x_2343_);
return v___x_2344_;
}
}
static lean_object* _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__17(void){
_start:
{
lean_object* v___x_2345_; lean_object* v___x_2346_; 
v___x_2345_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__16, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__16_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__16);
v___x_2346_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2346_, 0, v___x_2345_);
lean_ctor_set(v___x_2346_, 1, v___x_2345_);
return v___x_2346_;
}
}
static lean_object* _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__18(void){
_start:
{
lean_object* v___x_2347_; lean_object* v___x_2348_; lean_object* v___x_2349_; lean_object* v___x_2350_; 
v___x_2347_ = lean_unsigned_to_nat(0u);
v___x_2348_ = l_Lean_Options_empty;
v___x_2349_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__6___closed__0));
v___x_2350_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_2350_, 0, v___x_2349_);
lean_ctor_set(v___x_2350_, 1, v___x_2348_);
lean_ctor_set(v___x_2350_, 2, v___x_2349_);
lean_ctor_set(v___x_2350_, 3, v___x_2347_);
lean_ctor_set(v___x_2350_, 4, v___x_2347_);
lean_ctor_set(v___x_2350_, 5, v___x_2347_);
lean_ctor_set(v___x_2350_, 6, v___x_2349_);
lean_ctor_set(v___x_2350_, 7, v___x_2349_);
return v___x_2350_;
}
}
static lean_object* _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__19(void){
_start:
{
lean_object* v___x_2351_; lean_object* v___x_2352_; lean_object* v___x_2353_; 
v___x_2351_ = l_Lean_NameSet_empty;
v___x_2352_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__13, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__13_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__13);
v___x_2353_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2353_, 0, v___x_2352_);
lean_ctor_set(v___x_2353_, 1, v___x_2352_);
lean_ctor_set(v___x_2353_, 2, v___x_2351_);
return v___x_2353_;
}
}
static lean_object* _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__20(void){
_start:
{
lean_object* v___x_2354_; lean_object* v___x_2355_; uint8_t v_unlocated_2356_; lean_object* v___x_2357_; 
v___x_2354_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__13, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__13_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__13);
v___x_2355_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__16, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__16_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__16);
v_unlocated_2356_ = 1;
v___x_2357_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_2357_, 0, v___x_2355_);
lean_ctor_set(v___x_2357_, 1, v___x_2355_);
lean_ctor_set(v___x_2357_, 2, v___x_2354_);
lean_ctor_set_uint8(v___x_2357_, sizeof(void*)*3, v_unlocated_2356_);
return v___x_2357_;
}
}
static uint16_t _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__21(void){
_start:
{
uint16_t v___x_2358_; uint16_t v___x_2359_; uint16_t v___x_2360_; 
v___x_2358_ = 512;
v___x_2359_ = lean_uint16_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__6, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__6_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__6);
v___x_2360_ = lean_uint16_land(v___x_2359_, v___x_2358_);
return v___x_2360_;
}
}
static uint8_t _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__22(void){
_start:
{
uint16_t v___x_2361_; uint16_t v___x_2362_; uint8_t v___x_2363_; 
v___x_2361_ = 0;
v___x_2362_ = lean_uint16_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__21, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__21_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__21);
v___x_2363_ = lean_uint16_dec_eq(v___x_2362_, v___x_2361_);
return v___x_2363_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks(lean_object* v_args_2364_, lean_object* v_linterOpts_2365_, lean_object* v_sp_2366_, lean_object* v_env_2367_, lean_object* v_pkgRoot_2368_, lean_object* v_docCheckedModules_2369_){
_start:
{
lean_object* v___y_2372_; lean_object* v_a_2376_; uint8_t v___y_2380_; lean_object* v_a_2381_; lean_object* v___y_2398_; lean_object* v_a_2399_; lean_object* v___y_2424_; uint8_t v___y_2425_; uint8_t v_lintOnly_2427_; uint8_t v_mode_2428_; lean_object* v___f_2429_; lean_object* v___y_2431_; lean_object* v___y_2432_; lean_object* v___y_2433_; lean_object* v___y_2434_; uint8_t v___y_2435_; uint16_t v___y_2436_; uint8_t v___y_2437_; lean_object* v_fileName_2438_; lean_object* v_fileMap_2439_; lean_object* v_currNamespace_2440_; lean_object* v_openDecls_2441_; lean_object* v_initHeartbeats_2442_; lean_object* v_maxHeartbeats_2443_; lean_object* v_quotContext_2444_; lean_object* v_currMacroScope_2445_; lean_object* v_cancelTk_x3f_2446_; lean_object* v_inheritedTraceOptions_2447_; lean_object* v_currRecDepth_2448_; lean_object* v_ref_2449_; uint8_t v_suppressElabErrors_2450_; uint8_t v_checkDeprecated_2451_; uint8_t v_isRecordingDeps_2452_; lean_object* v___y_2453_; lean_object* v___y_2483_; lean_object* v___y_2484_; lean_object* v___y_2485_; lean_object* v___y_2486_; lean_object* v___y_2487_; uint8_t v___y_2488_; uint8_t v___y_2489_; lean_object* v___y_2490_; uint16_t v___y_2491_; uint8_t v___y_2492_; uint8_t v___y_2530_; 
v_lintOnly_2427_ = lean_ctor_get_uint8(v_args_2364_, sizeof(void*)*4);
v_mode_2428_ = lean_ctor_get_uint8(v_args_2364_, sizeof(void*)*4 + 1);
v___f_2429_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__3));
if (v_lintOnly_2427_ == 0)
{
lean_object* v___x_2572_; uint8_t v___x_2573_; 
v___x_2572_ = l_Lean_linter_doc_deferred;
v___x_2573_ = l_Lean_Linter_getLinterValue(v___x_2572_, v_linterOpts_2365_);
v___y_2530_ = v___x_2573_;
goto v___jp_2529_;
}
else
{
lean_object* v___x_2574_; lean_object* v_name_2575_; uint8_t v___x_2576_; 
v___x_2574_ = l_Lean_linter_doc_deferred;
v_name_2575_ = lean_ctor_get(v___x_2574_, 0);
v___x_2576_ = l_Lean_Linter_isLinterEnabledByOptions(v_name_2575_, v_linterOpts_2365_);
v___y_2530_ = v___x_2576_;
goto v___jp_2529_;
}
v___jp_2371_:
{
lean_object* v___x_2373_; lean_object* v___x_2374_; 
v___x_2373_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2373_, 0, v___y_2372_);
lean_ctor_set(v___x_2373_, 1, v_docCheckedModules_2369_);
v___x_2374_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2374_, 0, v___x_2373_);
return v___x_2374_;
}
v___jp_2375_:
{
lean_object* v___x_2377_; lean_object* v___x_2378_; 
v___x_2377_ = lean_mk_io_user_error(v_a_2376_);
v___x_2378_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2378_, 0, v___x_2377_);
return v___x_2378_;
}
v___jp_2379_:
{
if (lean_ptr_tag(v_a_2381_) == 0)
{
lean_object* v_msg_2382_; lean_object* v___x_2383_; lean_object* v___x_2384_; lean_object* v___x_2385_; 
v_msg_2382_ = lean_ctor_get(v_a_2381_, 1);
lean_inc_ref(v_msg_2382_);
lean_dec_ref_known(v_a_2381_, 2);
v___x_2383_ = l_Lean_MessageData_toString(v_msg_2382_);
v___x_2384_ = lean_mk_io_user_error(v___x_2383_);
v___x_2385_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2385_, 0, v___x_2384_);
return v___x_2385_;
}
else
{
lean_object* v_id_2386_; lean_object* v___x_2387_; 
v_id_2386_ = lean_ctor_get(v_a_2381_, 0);
lean_inc(v_id_2386_);
lean_dec_ref_known(v_a_2381_, 2);
v___x_2387_ = l_Lean_InternalExceptionId_getName(v_id_2386_);
if (lean_ptr_tag(v___x_2387_) == 0)
{
lean_object* v_a_2388_; lean_object* v___x_2389_; lean_object* v___x_2390_; lean_object* v___x_2391_; 
lean_dec(v_id_2386_);
v_a_2388_ = lean_ctor_get(v___x_2387_, 0);
lean_inc(v_a_2388_);
lean_dec_ref_known(v___x_2387_, 1);
v___x_2389_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__0));
v___x_2390_ = l_Lean_Name_toString(v_a_2388_, v___y_2380_);
v___x_2391_ = lean_string_append(v___x_2389_, v___x_2390_);
lean_dec_ref(v___x_2390_);
v_a_2376_ = v___x_2391_;
goto v___jp_2375_;
}
else
{
lean_object* v___x_2392_; lean_object* v___x_2393_; lean_object* v___x_2394_; lean_object* v___x_2395_; lean_object* v___x_2396_; 
lean_dec_ref_known(v___x_2387_, 1);
v___x_2392_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__1));
v___x_2393_ = l_Nat_reprFast(v_id_2386_);
lean_dec(v_id_2386_);
v___x_2394_ = lean_string_append(v___x_2392_, v___x_2393_);
lean_dec_ref(v___x_2393_);
v___x_2395_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__2));
v___x_2396_ = lean_string_append(v___x_2394_, v___x_2395_);
v_a_2376_ = v___x_2396_;
goto v___jp_2375_;
}
}
}
v___jp_2397_:
{
lean_object* v___x_2400_; lean_object* v___x_2401_; lean_object* v_moduleNames_2402_; size_t v_sz_2403_; size_t v___x_2404_; lean_object* v___x_2405_; 
v___x_2400_ = lean_st_ref_get(v___y_2398_);
lean_dec(v___y_2398_);
lean_dec(v___x_2400_);
v___x_2401_ = l_Lean_Environment_header(v_env_2367_);
lean_dec_ref(v_env_2367_);
v_moduleNames_2402_ = lean_ctor_get(v___x_2401_, 4);
lean_inc_ref(v_moduleNames_2402_);
lean_dec_ref(v___x_2401_);
v_sz_2403_ = lean_array_size(v_moduleNames_2402_);
v___x_2404_ = ((size_t)0ULL);
v___x_2405_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__1(v_pkgRoot_2368_, v_moduleNames_2402_, v_sz_2403_, v___x_2404_, v_docCheckedModules_2369_);
lean_dec_ref(v_moduleNames_2402_);
lean_dec(v_pkgRoot_2368_);
if (lean_ptr_tag(v___x_2405_) == 0)
{
lean_object* v_a_2406_; lean_object* v___x_2408_; uint8_t v_isShared_2409_; uint8_t v_isSharedCheck_2414_; 
v_a_2406_ = lean_ctor_get(v___x_2405_, 0);
v_isSharedCheck_2414_ = !lean_is_exclusive(v___x_2405_);
if (v_isSharedCheck_2414_ == 0)
{
v___x_2408_ = v___x_2405_;
v_isShared_2409_ = v_isSharedCheck_2414_;
goto v_resetjp_2407_;
}
else
{
lean_inc(v_a_2406_);
lean_dec(v___x_2405_);
v___x_2408_ = lean_box(0);
v_isShared_2409_ = v_isSharedCheck_2414_;
goto v_resetjp_2407_;
}
v_resetjp_2407_:
{
lean_object* v___x_2410_; lean_object* v___x_2412_; 
v___x_2410_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2410_, 0, v_a_2399_);
lean_ctor_set(v___x_2410_, 1, v_a_2406_);
if (v_isShared_2409_ == 0)
{
lean_ctor_set(v___x_2408_, 0, v___x_2410_);
v___x_2412_ = v___x_2408_;
goto v_reusejp_2411_;
}
else
{
lean_object* v_reuseFailAlloc_2413_; 
v_reuseFailAlloc_2413_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2413_, 0, v___x_2410_);
v___x_2412_ = v_reuseFailAlloc_2413_;
goto v_reusejp_2411_;
}
v_reusejp_2411_:
{
return v___x_2412_;
}
}
}
else
{
lean_object* v_a_2415_; lean_object* v___x_2417_; uint8_t v_isShared_2418_; uint8_t v_isSharedCheck_2422_; 
lean_dec_ref(v_a_2399_);
v_a_2415_ = lean_ctor_get(v___x_2405_, 0);
v_isSharedCheck_2422_ = !lean_is_exclusive(v___x_2405_);
if (v_isSharedCheck_2422_ == 0)
{
v___x_2417_ = v___x_2405_;
v_isShared_2418_ = v_isSharedCheck_2422_;
goto v_resetjp_2416_;
}
else
{
lean_inc(v_a_2415_);
lean_dec(v___x_2405_);
v___x_2417_ = lean_box(0);
v_isShared_2418_ = v_isSharedCheck_2422_;
goto v_resetjp_2416_;
}
v_resetjp_2416_:
{
lean_object* v___x_2420_; 
if (v_isShared_2418_ == 0)
{
v___x_2420_ = v___x_2417_;
goto v_reusejp_2419_;
}
else
{
lean_object* v_reuseFailAlloc_2421_; 
v_reuseFailAlloc_2421_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2421_, 0, v_a_2415_);
v___x_2420_ = v_reuseFailAlloc_2421_;
goto v_reusejp_2419_;
}
v_reusejp_2419_:
{
return v___x_2420_;
}
}
}
}
v___jp_2423_:
{
lean_object* v___x_2426_; 
v___x_2426_ = lean_alloc_ctor(0, 0, 1);
lean_ctor_set_uint8(v___x_2426_, 0, v___y_2425_);
v___y_2398_ = v___y_2424_;
v_a_2399_ = v___x_2426_;
goto v___jp_2397_;
}
v___jp_2430_:
{
lean_object* v___x_2454_; lean_object* v___x_2455_; lean_object* v___x_2456_; lean_object* v___x_2457_; lean_object* v___x_2458_; 
v___x_2454_ = l_Lean_maxRecDepth;
v___x_2455_ = l_Lean_Option_get___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__2(v___y_2434_, v___x_2454_);
lean_inc_ref(v___y_2434_);
v___x_2456_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_2456_, 0, v_fileName_2438_);
lean_ctor_set(v___x_2456_, 1, v_fileMap_2439_);
lean_ctor_set(v___x_2456_, 2, v___y_2434_);
lean_ctor_set(v___x_2456_, 3, v___x_2455_);
lean_ctor_set(v___x_2456_, 4, v_currNamespace_2440_);
lean_ctor_set(v___x_2456_, 5, v_openDecls_2441_);
lean_ctor_set(v___x_2456_, 6, v_initHeartbeats_2442_);
lean_ctor_set(v___x_2456_, 7, v_maxHeartbeats_2443_);
lean_ctor_set(v___x_2456_, 8, v_quotContext_2444_);
lean_ctor_set(v___x_2456_, 9, v_currMacroScope_2445_);
lean_ctor_set(v___x_2456_, 10, v_cancelTk_x3f_2446_);
lean_ctor_set(v___x_2456_, 11, v_inheritedTraceOptions_2447_);
v___x_2457_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2457_, 0, v___x_2456_);
lean_ctor_set(v___x_2457_, 1, v_currRecDepth_2448_);
lean_ctor_set(v___x_2457_, 2, v_ref_2449_);
lean_ctor_set_uint16(v___x_2457_, sizeof(void*)*3, v___y_2436_);
lean_ctor_set_uint8(v___x_2457_, sizeof(void*)*3 + 2, v_suppressElabErrors_2450_);
lean_ctor_set_uint8(v___x_2457_, sizeof(void*)*3 + 3, v_checkDeprecated_2451_);
lean_ctor_set_uint8(v___x_2457_, sizeof(void*)*3 + 4, v_isRecordingDeps_2452_);
v___x_2458_ = l_Lean_Doc_DeferredCheck_run(v___y_2431_, v___f_2429_, v___x_2457_, v___y_2453_);
if (lean_ptr_tag(v___x_2458_) == 0)
{
lean_object* v_a_2459_; uint8_t v___x_2460_; uint8_t v___x_2461_; 
v_a_2459_ = lean_ctor_get(v___x_2458_, 0);
lean_inc(v_a_2459_);
lean_dec_ref_known(v___x_2458_, 1);
v___x_2460_ = 1;
v___x_2461_ = l_Lake_BuiltinLint_instBEqMode_beq(v_mode_2428_, v___x_2460_);
if (v___x_2461_ == 0)
{
lean_object* v___x_2462_; size_t v_sz_2463_; size_t v___x_2464_; lean_object* v___x_2465_; 
lean_dec(v___y_2453_);
v___x_2462_ = lean_box(0);
v_sz_2463_ = lean_array_size(v_a_2459_);
v___x_2464_ = ((size_t)0ULL);
v___x_2465_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___redArg(v_sp_2366_, v___y_2435_, v_a_2459_, v_sz_2463_, v___x_2464_, v___x_2462_, v___x_2457_);
lean_dec_ref_known(v___x_2457_, 3);
if (lean_ptr_tag(v___x_2465_) == 0)
{
lean_object* v___x_2466_; uint8_t v___x_2467_; 
lean_dec_ref_known(v___x_2465_, 1);
v___x_2466_ = lean_array_get_size(v_a_2459_);
lean_dec(v_a_2459_);
v___x_2467_ = lean_nat_dec_eq(v___x_2466_, v___y_2433_);
lean_dec(v___y_2433_);
if (v___x_2467_ == 0)
{
v___y_2424_ = v___y_2432_;
v___y_2425_ = v___y_2435_;
goto v___jp_2423_;
}
else
{
v___y_2424_ = v___y_2432_;
v___y_2425_ = v___x_2461_;
goto v___jp_2423_;
}
}
else
{
lean_object* v_a_2468_; 
lean_dec(v_a_2459_);
lean_dec(v___y_2433_);
lean_dec(v___y_2432_);
lean_dec(v_docCheckedModules_2369_);
lean_dec(v_pkgRoot_2368_);
lean_dec_ref(v_env_2367_);
v_a_2468_ = lean_ctor_get(v___x_2465_, 0);
lean_inc(v_a_2468_);
lean_dec_ref_known(v___x_2465_, 1);
v___y_2380_ = v___y_2435_;
v_a_2381_ = v_a_2468_;
goto v___jp_2379_;
}
}
else
{
lean_object* v___x_2469_; lean_object* v___x_2470_; lean_object* v___x_2471_; size_t v_sz_2472_; size_t v___x_2473_; lean_object* v___x_2474_; 
v___x_2469_ = lean_mk_empty_array_with_capacity(v___y_2433_);
lean_dec(v___y_2433_);
v___x_2470_ = lean_box(v___y_2437_);
v___x_2471_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2471_, 0, v___x_2469_);
lean_ctor_set(v___x_2471_, 1, v___x_2470_);
v_sz_2472_ = lean_array_size(v_a_2459_);
v___x_2473_ = ((size_t)0ULL);
v___x_2474_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4(v___x_2461_, v_sp_2366_, v_a_2459_, v_sz_2472_, v___x_2473_, v___x_2471_, v___x_2457_, v___y_2453_);
lean_dec(v___y_2453_);
lean_dec_ref_known(v___x_2457_, 3);
lean_dec(v_a_2459_);
if (lean_ptr_tag(v___x_2474_) == 0)
{
lean_object* v_a_2475_; lean_object* v_fst_2476_; lean_object* v_snd_2477_; lean_object* v___x_2478_; uint8_t v___x_2479_; 
v_a_2475_ = lean_ctor_get(v___x_2474_, 0);
lean_inc(v_a_2475_);
lean_dec_ref_known(v___x_2474_, 1);
v_fst_2476_ = lean_ctor_get(v_a_2475_, 0);
lean_inc(v_fst_2476_);
v_snd_2477_ = lean_ctor_get(v_a_2475_, 1);
lean_inc(v_snd_2477_);
lean_dec(v_a_2475_);
v___x_2478_ = lean_alloc_ctor(1, 1, 1);
lean_ctor_set(v___x_2478_, 0, v_fst_2476_);
v___x_2479_ = lean_unbox(v_snd_2477_);
lean_dec(v_snd_2477_);
lean_ctor_set_uint8(v___x_2478_, sizeof(void*)*1, v___x_2479_);
v___y_2398_ = v___y_2432_;
v_a_2399_ = v___x_2478_;
goto v___jp_2397_;
}
else
{
lean_object* v_a_2480_; 
lean_dec(v___y_2432_);
lean_dec(v_docCheckedModules_2369_);
lean_dec(v_pkgRoot_2368_);
lean_dec_ref(v_env_2367_);
v_a_2480_ = lean_ctor_get(v___x_2474_, 0);
lean_inc(v_a_2480_);
lean_dec_ref_known(v___x_2474_, 1);
v___y_2380_ = v___y_2435_;
v_a_2381_ = v_a_2480_;
goto v___jp_2379_;
}
}
}
else
{
lean_object* v_a_2481_; 
lean_dec_ref_known(v___x_2457_, 3);
lean_dec(v___y_2453_);
lean_dec(v___y_2433_);
lean_dec(v___y_2432_);
lean_dec(v_docCheckedModules_2369_);
lean_dec(v_pkgRoot_2368_);
lean_dec_ref(v_env_2367_);
lean_dec(v_sp_2366_);
v_a_2481_ = lean_ctor_get(v___x_2458_, 0);
lean_inc(v_a_2481_);
lean_dec_ref_known(v___x_2458_, 1);
v___y_2380_ = v___y_2435_;
v_a_2381_ = v_a_2481_;
goto v___jp_2379_;
}
}
v___jp_2482_:
{
lean_object* v___x_2493_; lean_object* v_env_2494_; lean_object* v_nextMacroScope_2495_; lean_object* v_ngen_2496_; lean_object* v_auxDeclNGen_2497_; lean_object* v_traceState_2498_; lean_object* v_recordedDeps_2499_; lean_object* v_messages_2500_; lean_object* v_infoState_2501_; lean_object* v_snapshotTasks_2502_; lean_object* v___x_2504_; uint8_t v_isShared_2505_; uint8_t v_isSharedCheck_2527_; 
v___x_2493_ = lean_st_ref_take(v___y_2484_);
v_env_2494_ = lean_ctor_get(v___x_2493_, 0);
v_nextMacroScope_2495_ = lean_ctor_get(v___x_2493_, 1);
v_ngen_2496_ = lean_ctor_get(v___x_2493_, 2);
v_auxDeclNGen_2497_ = lean_ctor_get(v___x_2493_, 3);
v_traceState_2498_ = lean_ctor_get(v___x_2493_, 4);
v_recordedDeps_2499_ = lean_ctor_get(v___x_2493_, 6);
v_messages_2500_ = lean_ctor_get(v___x_2493_, 7);
v_infoState_2501_ = lean_ctor_get(v___x_2493_, 8);
v_snapshotTasks_2502_ = lean_ctor_get(v___x_2493_, 9);
v_isSharedCheck_2527_ = !lean_is_exclusive(v___x_2493_);
if (v_isSharedCheck_2527_ == 0)
{
lean_object* v_unused_2528_; 
v_unused_2528_ = lean_ctor_get(v___x_2493_, 5);
lean_dec(v_unused_2528_);
v___x_2504_ = v___x_2493_;
v_isShared_2505_ = v_isSharedCheck_2527_;
goto v_resetjp_2503_;
}
else
{
lean_inc(v_snapshotTasks_2502_);
lean_inc(v_infoState_2501_);
lean_inc(v_messages_2500_);
lean_inc(v_recordedDeps_2499_);
lean_inc(v_traceState_2498_);
lean_inc(v_auxDeclNGen_2497_);
lean_inc(v_ngen_2496_);
lean_inc(v_nextMacroScope_2495_);
lean_inc(v_env_2494_);
lean_dec(v___x_2493_);
v___x_2504_ = lean_box(0);
v_isShared_2505_ = v_isSharedCheck_2527_;
goto v_resetjp_2503_;
}
v_resetjp_2503_:
{
lean_object* v___x_2506_; lean_object* v___x_2508_; 
v___x_2506_ = l_Lean_Kernel_enableDiag(v_env_2494_, v___y_2489_);
lean_inc_ref(v___y_2490_);
if (v_isShared_2505_ == 0)
{
lean_ctor_set(v___x_2504_, 5, v___y_2490_);
lean_ctor_set(v___x_2504_, 0, v___x_2506_);
v___x_2508_ = v___x_2504_;
goto v_reusejp_2507_;
}
else
{
lean_object* v_reuseFailAlloc_2526_; 
v_reuseFailAlloc_2526_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2526_, 0, v___x_2506_);
lean_ctor_set(v_reuseFailAlloc_2526_, 1, v_nextMacroScope_2495_);
lean_ctor_set(v_reuseFailAlloc_2526_, 2, v_ngen_2496_);
lean_ctor_set(v_reuseFailAlloc_2526_, 3, v_auxDeclNGen_2497_);
lean_ctor_set(v_reuseFailAlloc_2526_, 4, v_traceState_2498_);
lean_ctor_set(v_reuseFailAlloc_2526_, 5, v___y_2490_);
lean_ctor_set(v_reuseFailAlloc_2526_, 6, v_recordedDeps_2499_);
lean_ctor_set(v_reuseFailAlloc_2526_, 7, v_messages_2500_);
lean_ctor_set(v_reuseFailAlloc_2526_, 8, v_infoState_2501_);
lean_ctor_set(v_reuseFailAlloc_2526_, 9, v_snapshotTasks_2502_);
v___x_2508_ = v_reuseFailAlloc_2526_;
goto v_reusejp_2507_;
}
v_reusejp_2507_:
{
lean_object* v___x_2509_; lean_object* v_toCold_2510_; lean_object* v_currRecDepth_2511_; lean_object* v_ref_2512_; uint8_t v_suppressElabErrors_2513_; uint8_t v_checkDeprecated_2514_; uint8_t v_isRecordingDeps_2515_; lean_object* v_fileName_2516_; lean_object* v_fileMap_2517_; lean_object* v_currNamespace_2518_; lean_object* v_openDecls_2519_; lean_object* v_initHeartbeats_2520_; lean_object* v_maxHeartbeats_2521_; lean_object* v_quotContext_2522_; lean_object* v_currMacroScope_2523_; lean_object* v_cancelTk_x3f_2524_; lean_object* v_inheritedTraceOptions_2525_; 
v___x_2509_ = lean_st_ref_put(v___y_2484_, v___x_2508_);
v_toCold_2510_ = lean_ctor_get(v___y_2485_, 0);
lean_inc_ref(v_toCold_2510_);
v_currRecDepth_2511_ = lean_ctor_get(v___y_2485_, 1);
lean_inc(v_currRecDepth_2511_);
v_ref_2512_ = lean_ctor_get(v___y_2485_, 2);
lean_inc(v_ref_2512_);
v_suppressElabErrors_2513_ = lean_ctor_get_uint8(v___y_2485_, sizeof(void*)*3 + 2);
v_checkDeprecated_2514_ = lean_ctor_get_uint8(v___y_2485_, sizeof(void*)*3 + 3);
v_isRecordingDeps_2515_ = lean_ctor_get_uint8(v___y_2485_, sizeof(void*)*3 + 4);
lean_dec_ref(v___y_2485_);
v_fileName_2516_ = lean_ctor_get(v_toCold_2510_, 0);
lean_inc_ref(v_fileName_2516_);
v_fileMap_2517_ = lean_ctor_get(v_toCold_2510_, 1);
lean_inc_ref(v_fileMap_2517_);
v_currNamespace_2518_ = lean_ctor_get(v_toCold_2510_, 4);
lean_inc(v_currNamespace_2518_);
v_openDecls_2519_ = lean_ctor_get(v_toCold_2510_, 5);
lean_inc(v_openDecls_2519_);
v_initHeartbeats_2520_ = lean_ctor_get(v_toCold_2510_, 6);
lean_inc(v_initHeartbeats_2520_);
v_maxHeartbeats_2521_ = lean_ctor_get(v_toCold_2510_, 7);
lean_inc(v_maxHeartbeats_2521_);
v_quotContext_2522_ = lean_ctor_get(v_toCold_2510_, 8);
lean_inc(v_quotContext_2522_);
v_currMacroScope_2523_ = lean_ctor_get(v_toCold_2510_, 9);
lean_inc(v_currMacroScope_2523_);
v_cancelTk_x3f_2524_ = lean_ctor_get(v_toCold_2510_, 10);
lean_inc(v_cancelTk_x3f_2524_);
v_inheritedTraceOptions_2525_ = lean_ctor_get(v_toCold_2510_, 11);
lean_inc_ref(v_inheritedTraceOptions_2525_);
lean_dec_ref(v_toCold_2510_);
lean_inc(v___y_2484_);
v___y_2431_ = v___y_2483_;
v___y_2432_ = v___y_2484_;
v___y_2433_ = v___y_2486_;
v___y_2434_ = v___y_2487_;
v___y_2435_ = v___y_2488_;
v___y_2436_ = v___y_2491_;
v___y_2437_ = v___y_2492_;
v_fileName_2438_ = v_fileName_2516_;
v_fileMap_2439_ = v_fileMap_2517_;
v_currNamespace_2440_ = v_currNamespace_2518_;
v_openDecls_2441_ = v_openDecls_2519_;
v_initHeartbeats_2442_ = v_initHeartbeats_2520_;
v_maxHeartbeats_2443_ = v_maxHeartbeats_2521_;
v_quotContext_2444_ = v_quotContext_2522_;
v_currMacroScope_2445_ = v_currMacroScope_2523_;
v_cancelTk_x3f_2446_ = v_cancelTk_x3f_2524_;
v_inheritedTraceOptions_2447_ = v_inheritedTraceOptions_2525_;
v_currRecDepth_2448_ = v_currRecDepth_2511_;
v_ref_2449_ = v_ref_2512_;
v_suppressElabErrors_2450_ = v_suppressElabErrors_2513_;
v_checkDeprecated_2451_ = v_checkDeprecated_2514_;
v_isRecordingDeps_2452_ = v_isRecordingDeps_2515_;
v___y_2453_ = v___y_2484_;
goto v___jp_2430_;
}
}
}
v___jp_2529_:
{
if (v___y_2530_ == 0)
{
uint8_t v___x_2531_; uint8_t v___x_2532_; 
lean_dec(v_pkgRoot_2368_);
lean_dec_ref(v_env_2367_);
lean_dec(v_sp_2366_);
v___x_2531_ = 1;
v___x_2532_ = l_Lake_BuiltinLint_instBEqMode_beq(v_mode_2428_, v___x_2531_);
if (v___x_2532_ == 0)
{
lean_object* v___x_2533_; 
v___x_2533_ = lean_alloc_ctor(0, 0, 1);
lean_ctor_set_uint8(v___x_2533_, 0, v___x_2532_);
v___y_2372_ = v___x_2533_;
goto v___jp_2371_;
}
else
{
lean_object* v___x_2534_; lean_object* v___x_2535_; 
v___x_2534_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__4));
v___x_2535_ = lean_alloc_ctor(1, 1, 1);
lean_ctor_set(v___x_2535_, 0, v___x_2534_);
lean_ctor_set_uint8(v___x_2535_, sizeof(void*)*1, v___y_2530_);
v___y_2372_ = v___x_2535_;
goto v___jp_2371_;
}
}
else
{
lean_object* v___x_2536_; lean_object* v___f_2537_; lean_object* v___x_2538_; lean_object* v___x_2539_; lean_object* v___x_2540_; lean_object* v___x_2541_; lean_object* v___x_2542_; lean_object* v___x_2543_; lean_object* v___x_2544_; lean_object* v___x_2545_; lean_object* v___x_2546_; lean_object* v___x_2547_; lean_object* v___x_2548_; uint16_t v___x_2549_; uint8_t v___x_2550_; uint8_t v___x_2551_; lean_object* v___x_2552_; lean_object* v___x_2553_; lean_object* v___x_2554_; lean_object* v___x_2555_; lean_object* v___x_2556_; lean_object* v___x_2557_; lean_object* v___x_2558_; lean_object* v___x_2559_; lean_object* v___x_2560_; lean_object* v___x_2561_; lean_object* v___x_2562_; lean_object* v___x_2563_; lean_object* v___x_2564_; lean_object* v___x_2565_; lean_object* v___x_2566_; lean_object* v___x_2567_; lean_object* v___x_2568_; lean_object* v_env_2569_; uint8_t v___x_2570_; uint8_t v___x_2571_; 
v___x_2536_ = lean_box(v___y_2530_);
lean_inc(v_docCheckedModules_2369_);
lean_inc(v_pkgRoot_2368_);
v___f_2537_ = lean_alloc_closure((void*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___lam__1___boxed), 4, 3);
lean_closure_set(v___f_2537_, 0, v_pkgRoot_2368_);
lean_closure_set(v___f_2537_, 1, v_docCheckedModules_2369_);
lean_closure_set(v___f_2537_, 2, v___x_2536_);
v___x_2538_ = ((lean_object*)(l_Lake_BuiltinLint_instInhabitedExceptionRecord_default___closed__0));
v___x_2539_ = l_Lean_instInhabitedFileMap_default;
v___x_2540_ = l_Lean_Options_empty;
v___x_2541_ = lean_unsigned_to_nat(1000u);
v___x_2542_ = lean_box(0);
v___x_2543_ = lean_box(0);
v___x_2544_ = lean_unsigned_to_nat(0u);
v___x_2545_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__5, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__5_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__5);
v___x_2546_ = l_Lean_firstFrontendMacroScope;
v___x_2547_ = lean_box(0);
v___x_2548_ = lean_box(0);
v___x_2549_ = lean_uint16_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__6, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__6_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__6);
v___x_2550_ = 0;
v___x_2551_ = 0;
v___x_2552_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__7, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__7_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__7);
v___x_2553_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__10));
v___x_2554_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__11));
v___x_2555_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__14, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__14_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__14);
v___x_2556_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__17, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__17_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__17);
v___x_2557_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__6___closed__0));
v___x_2558_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__18, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__18_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__18);
v___x_2559_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__19, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__19_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__19);
v___x_2560_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__20, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__20_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__20);
lean_inc_ref(v_env_2367_);
v___x_2561_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_2561_, 0, v_env_2367_);
lean_ctor_set(v___x_2561_, 1, v___x_2552_);
lean_ctor_set(v___x_2561_, 2, v___x_2553_);
lean_ctor_set(v___x_2561_, 3, v___x_2554_);
lean_ctor_set(v___x_2561_, 4, v___x_2555_);
lean_ctor_set(v___x_2561_, 5, v___x_2556_);
lean_ctor_set(v___x_2561_, 6, v___x_2558_);
lean_ctor_set(v___x_2561_, 7, v___x_2559_);
lean_ctor_set(v___x_2561_, 8, v___x_2560_);
lean_ctor_set(v___x_2561_, 9, v___x_2557_);
v___x_2562_ = lean_io_get_num_heartbeats();
v___x_2563_ = lean_st_mk_ref(v___x_2561_);
v___x_2564_ = l_Lean_inheritedTraceOptions;
v___x_2565_ = lean_st_ref_get(v___x_2564_);
lean_inc(v___x_2565_);
lean_inc(v___x_2562_);
v___x_2566_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_2566_, 0, v___x_2538_);
lean_ctor_set(v___x_2566_, 1, v___x_2539_);
lean_ctor_set(v___x_2566_, 2, v___x_2540_);
lean_ctor_set(v___x_2566_, 3, v___x_2541_);
lean_ctor_set(v___x_2566_, 4, v___x_2542_);
lean_ctor_set(v___x_2566_, 5, v___x_2543_);
lean_ctor_set(v___x_2566_, 6, v___x_2562_);
lean_ctor_set(v___x_2566_, 7, v___x_2545_);
lean_ctor_set(v___x_2566_, 8, v___x_2542_);
lean_ctor_set(v___x_2566_, 9, v___x_2546_);
lean_ctor_set(v___x_2566_, 10, v___x_2547_);
lean_ctor_set(v___x_2566_, 11, v___x_2565_);
v___x_2567_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2567_, 0, v___x_2566_);
lean_ctor_set(v___x_2567_, 1, v___x_2544_);
lean_ctor_set(v___x_2567_, 2, v___x_2548_);
lean_ctor_set_uint16(v___x_2567_, sizeof(void*)*3, v___x_2549_);
lean_ctor_set_uint8(v___x_2567_, sizeof(void*)*3 + 2, v___x_2550_);
lean_ctor_set_uint8(v___x_2567_, sizeof(void*)*3 + 3, v___x_2551_);
lean_ctor_set_uint8(v___x_2567_, sizeof(void*)*3 + 4, v___x_2550_);
v___x_2568_ = lean_st_ref_get(v___x_2563_);
v_env_2569_ = lean_ctor_get(v___x_2568_, 0);
lean_inc_ref(v_env_2569_);
lean_dec(v___x_2568_);
v___x_2570_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_2569_);
lean_dec_ref(v_env_2569_);
v___x_2571_ = lean_uint8_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__22, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__22_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__22);
if (v___x_2571_ == 0)
{
if (v___x_2570_ == 0)
{
lean_dec(v___x_2565_);
lean_dec(v___x_2562_);
v___y_2483_ = v___f_2537_;
v___y_2484_ = v___x_2563_;
v___y_2485_ = v___x_2567_;
v___y_2486_ = v___x_2544_;
v___y_2487_ = v___x_2540_;
v___y_2488_ = v___y_2530_;
v___y_2489_ = v___y_2530_;
v___y_2490_ = v___x_2556_;
v___y_2491_ = v___x_2549_;
v___y_2492_ = v___x_2550_;
goto v___jp_2482_;
}
else
{
lean_dec_ref_known(v___x_2567_, 3);
lean_inc(v___x_2563_);
v___y_2431_ = v___f_2537_;
v___y_2432_ = v___x_2563_;
v___y_2433_ = v___x_2544_;
v___y_2434_ = v___x_2540_;
v___y_2435_ = v___y_2530_;
v___y_2436_ = v___x_2549_;
v___y_2437_ = v___x_2550_;
v_fileName_2438_ = v___x_2538_;
v_fileMap_2439_ = v___x_2539_;
v_currNamespace_2440_ = v___x_2542_;
v_openDecls_2441_ = v___x_2543_;
v_initHeartbeats_2442_ = v___x_2562_;
v_maxHeartbeats_2443_ = v___x_2545_;
v_quotContext_2444_ = v___x_2542_;
v_currMacroScope_2445_ = v___x_2546_;
v_cancelTk_x3f_2446_ = v___x_2547_;
v_inheritedTraceOptions_2447_ = v___x_2565_;
v_currRecDepth_2448_ = v___x_2544_;
v_ref_2449_ = v___x_2548_;
v_suppressElabErrors_2450_ = v___x_2550_;
v_checkDeprecated_2451_ = v___x_2551_;
v_isRecordingDeps_2452_ = v___x_2550_;
v___y_2453_ = v___x_2563_;
goto v___jp_2430_;
}
}
else
{
if (v___x_2570_ == 0)
{
lean_dec_ref_known(v___x_2567_, 3);
lean_inc(v___x_2563_);
v___y_2431_ = v___f_2537_;
v___y_2432_ = v___x_2563_;
v___y_2433_ = v___x_2544_;
v___y_2434_ = v___x_2540_;
v___y_2435_ = v___y_2530_;
v___y_2436_ = v___x_2549_;
v___y_2437_ = v___x_2550_;
v_fileName_2438_ = v___x_2538_;
v_fileMap_2439_ = v___x_2539_;
v_currNamespace_2440_ = v___x_2542_;
v_openDecls_2441_ = v___x_2543_;
v_initHeartbeats_2442_ = v___x_2562_;
v_maxHeartbeats_2443_ = v___x_2545_;
v_quotContext_2444_ = v___x_2542_;
v_currMacroScope_2445_ = v___x_2546_;
v_cancelTk_x3f_2446_ = v___x_2547_;
v_inheritedTraceOptions_2447_ = v___x_2565_;
v_currRecDepth_2448_ = v___x_2544_;
v_ref_2449_ = v___x_2548_;
v_suppressElabErrors_2450_ = v___x_2550_;
v_checkDeprecated_2451_ = v___x_2551_;
v_isRecordingDeps_2452_ = v___x_2550_;
v___y_2453_ = v___x_2563_;
goto v___jp_2430_;
}
else
{
lean_dec(v___x_2565_);
lean_dec(v___x_2562_);
v___y_2483_ = v___f_2537_;
v___y_2484_ = v___x_2563_;
v___y_2485_ = v___x_2567_;
v___y_2486_ = v___x_2544_;
v___y_2487_ = v___x_2540_;
v___y_2488_ = v___y_2530_;
v___y_2489_ = v___x_2550_;
v___y_2490_ = v___x_2556_;
v___y_2491_ = v___x_2549_;
v___y_2492_ = v___x_2550_;
goto v___jp_2482_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___boxed(lean_object* v_args_2577_, lean_object* v_linterOpts_2578_, lean_object* v_sp_2579_, lean_object* v_env_2580_, lean_object* v_pkgRoot_2581_, lean_object* v_docCheckedModules_2582_, lean_object* v_a_2583_){
_start:
{
lean_object* v_res_2584_; 
v_res_2584_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks(v_args_2577_, v_linterOpts_2578_, v_sp_2579_, v_env_2580_, v_pkgRoot_2581_, v_docCheckedModules_2582_);
lean_dec_ref(v_linterOpts_2578_);
lean_dec_ref(v_args_2577_);
return v_res_2584_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3(lean_object* v_sp_2585_, uint8_t v___y_2586_, lean_object* v_as_2587_, size_t v_sz_2588_, size_t v_i_2589_, lean_object* v_b_2590_, lean_object* v___y_2591_, lean_object* v___y_2592_){
_start:
{
lean_object* v___x_2594_; 
v___x_2594_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___redArg(v_sp_2585_, v___y_2586_, v_as_2587_, v_sz_2588_, v_i_2589_, v_b_2590_, v___y_2591_);
return v___x_2594_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___boxed(lean_object* v_sp_2595_, lean_object* v___y_2596_, lean_object* v_as_2597_, lean_object* v_sz_2598_, lean_object* v_i_2599_, lean_object* v_b_2600_, lean_object* v___y_2601_, lean_object* v___y_2602_, lean_object* v___y_2603_){
_start:
{
uint8_t v___y_7835__boxed_2604_; size_t v_sz_boxed_2605_; size_t v_i_boxed_2606_; lean_object* v_res_2607_; 
v___y_7835__boxed_2604_ = lean_unbox(v___y_2596_);
v_sz_boxed_2605_ = lean_unbox_usize(v_sz_2598_);
lean_dec(v_sz_2598_);
v_i_boxed_2606_ = lean_unbox_usize(v_i_2599_);
lean_dec(v_i_2599_);
v_res_2607_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3(v_sp_2595_, v___y_7835__boxed_2604_, v_as_2597_, v_sz_boxed_2605_, v_i_boxed_2606_, v_b_2600_, v___y_2601_, v___y_2602_);
lean_dec(v___y_2602_);
lean_dec_ref(v___y_2601_);
lean_dec_ref(v_as_2597_);
return v_res_2607_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__1(lean_object* v_linterOpts_2608_, lean_object* v_as_2609_, size_t v_i_2610_, size_t v_stop_2611_, lean_object* v_b_2612_){
_start:
{
lean_object* v___y_2614_; uint8_t v___x_2618_; 
v___x_2618_ = lean_usize_dec_eq(v_i_2610_, v_stop_2611_);
if (v___x_2618_ == 0)
{
lean_object* v___x_2619_; lean_object* v_linter_2620_; uint8_t v___x_2621_; 
v___x_2619_ = lean_array_uget_borrowed(v_as_2609_, v_i_2610_);
v_linter_2620_ = lean_ctor_get(v___x_2619_, 0);
v___x_2621_ = l_Lean_Linter_isLinterEnabledByOptions(v_linter_2620_, v_linterOpts_2608_);
if (v___x_2621_ == 0)
{
v___y_2614_ = v_b_2612_;
goto v___jp_2613_;
}
else
{
lean_object* v___x_2622_; 
lean_inc(v___x_2619_);
v___x_2622_ = lean_array_push(v_b_2612_, v___x_2619_);
v___y_2614_ = v___x_2622_;
goto v___jp_2613_;
}
}
else
{
return v_b_2612_;
}
v___jp_2613_:
{
size_t v___x_2615_; size_t v___x_2616_; 
v___x_2615_ = ((size_t)1ULL);
v___x_2616_ = lean_usize_add(v_i_2610_, v___x_2615_);
v_i_2610_ = v___x_2616_;
v_b_2612_ = v___y_2614_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__1___boxed(lean_object* v_linterOpts_2623_, lean_object* v_as_2624_, lean_object* v_i_2625_, lean_object* v_stop_2626_, lean_object* v_b_2627_){
_start:
{
size_t v_i_boxed_2628_; size_t v_stop_boxed_2629_; lean_object* v_res_2630_; 
v_i_boxed_2628_ = lean_unbox_usize(v_i_2625_);
lean_dec(v_i_2625_);
v_stop_boxed_2629_ = lean_unbox_usize(v_stop_2626_);
lean_dec(v_stop_2626_);
v_res_2630_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__1(v_linterOpts_2623_, v_as_2624_, v_i_boxed_2628_, v_stop_boxed_2629_, v_b_2627_);
lean_dec_ref(v_as_2624_);
lean_dec_ref(v_linterOpts_2623_);
return v_res_2630_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__9_spec__9(lean_object* v_linterOpts_2633_, lean_object* v_as_2634_, size_t v_i_2635_, size_t v_stop_2636_, lean_object* v_b_2637_){
_start:
{
lean_object* v___y_2639_; uint8_t v___x_2643_; 
v___x_2643_ = lean_usize_dec_eq(v_i_2635_, v_stop_2636_);
if (v___x_2643_ == 0)
{
lean_object* v___x_2644_; lean_object* v_fst_2645_; lean_object* v_snd_2646_; lean_object* v___x_2648_; uint8_t v_isShared_2649_; uint8_t v_isSharedCheck_2666_; 
v___x_2644_ = lean_array_uget(v_as_2634_, v_i_2635_);
v_fst_2645_ = lean_ctor_get(v___x_2644_, 0);
v_snd_2646_ = lean_ctor_get(v___x_2644_, 1);
v_isSharedCheck_2666_ = !lean_is_exclusive(v___x_2644_);
if (v_isSharedCheck_2666_ == 0)
{
v___x_2648_ = v___x_2644_;
v_isShared_2649_ = v_isSharedCheck_2666_;
goto v_resetjp_2647_;
}
else
{
lean_inc(v_snd_2646_);
lean_inc(v_fst_2645_);
lean_dec(v___x_2644_);
v___x_2648_ = lean_box(0);
v_isShared_2649_ = v_isSharedCheck_2666_;
goto v_resetjp_2647_;
}
v_resetjp_2647_:
{
lean_object* v___y_2651_; lean_object* v___x_2659_; lean_object* v___x_2660_; lean_object* v___x_2661_; uint8_t v___x_2662_; 
v___x_2659_ = lean_unsigned_to_nat(0u);
v___x_2660_ = lean_array_get_size(v_snd_2646_);
v___x_2661_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__9_spec__9___closed__0));
v___x_2662_ = lean_nat_dec_lt(v___x_2659_, v___x_2660_);
if (v___x_2662_ == 0)
{
lean_dec(v_snd_2646_);
v___y_2651_ = v___x_2661_;
goto v___jp_2650_;
}
else
{
size_t v___x_2663_; size_t v___x_2664_; lean_object* v___x_2665_; 
v___x_2663_ = ((size_t)0ULL);
v___x_2664_ = lean_usize_of_nat(v___x_2660_);
v___x_2665_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__1(v_linterOpts_2633_, v_snd_2646_, v___x_2663_, v___x_2664_, v___x_2661_);
lean_dec(v_snd_2646_);
v___y_2651_ = v___x_2665_;
goto v___jp_2650_;
}
v___jp_2650_:
{
lean_object* v___x_2652_; lean_object* v___x_2653_; uint8_t v___x_2654_; 
v___x_2652_ = lean_array_get_size(v___y_2651_);
v___x_2653_ = lean_unsigned_to_nat(0u);
v___x_2654_ = lean_nat_dec_eq(v___x_2652_, v___x_2653_);
if (v___x_2654_ == 0)
{
lean_object* v___x_2656_; 
if (v_isShared_2649_ == 0)
{
lean_ctor_set(v___x_2648_, 1, v___y_2651_);
v___x_2656_ = v___x_2648_;
goto v_reusejp_2655_;
}
else
{
lean_object* v_reuseFailAlloc_2658_; 
v_reuseFailAlloc_2658_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2658_, 0, v_fst_2645_);
lean_ctor_set(v_reuseFailAlloc_2658_, 1, v___y_2651_);
v___x_2656_ = v_reuseFailAlloc_2658_;
goto v_reusejp_2655_;
}
v_reusejp_2655_:
{
lean_object* v___x_2657_; 
v___x_2657_ = lean_array_push(v_b_2637_, v___x_2656_);
v___y_2639_ = v___x_2657_;
goto v___jp_2638_;
}
}
else
{
lean_dec_ref(v___y_2651_);
lean_del_object(v___x_2648_);
lean_dec(v_fst_2645_);
v___y_2639_ = v_b_2637_;
goto v___jp_2638_;
}
}
}
}
else
{
return v_b_2637_;
}
v___jp_2638_:
{
size_t v___x_2640_; size_t v___x_2641_; 
v___x_2640_ = ((size_t)1ULL);
v___x_2641_ = lean_usize_add(v_i_2635_, v___x_2640_);
v_i_2635_ = v___x_2641_;
v_b_2637_ = v___y_2639_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__9_spec__9___boxed(lean_object* v_linterOpts_2667_, lean_object* v_as_2668_, lean_object* v_i_2669_, lean_object* v_stop_2670_, lean_object* v_b_2671_){
_start:
{
size_t v_i_boxed_2672_; size_t v_stop_boxed_2673_; lean_object* v_res_2674_; 
v_i_boxed_2672_ = lean_unbox_usize(v_i_2669_);
lean_dec(v_i_2669_);
v_stop_boxed_2673_ = lean_unbox_usize(v_stop_2670_);
lean_dec(v_stop_2670_);
v_res_2674_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__9_spec__9(v_linterOpts_2667_, v_as_2668_, v_i_boxed_2672_, v_stop_boxed_2673_, v_b_2671_);
lean_dec_ref(v_as_2668_);
lean_dec_ref(v_linterOpts_2667_);
return v_res_2674_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__9(lean_object* v_linterOpts_2675_, lean_object* v_as_2676_, lean_object* v_start_2677_, lean_object* v_stop_2678_){
_start:
{
lean_object* v___x_2679_; uint8_t v___x_2680_; 
v___x_2679_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_collectTextLints___closed__0));
v___x_2680_ = lean_nat_dec_lt(v_start_2677_, v_stop_2678_);
if (v___x_2680_ == 0)
{
return v___x_2679_;
}
else
{
lean_object* v___x_2681_; uint8_t v___x_2682_; 
v___x_2681_ = lean_array_get_size(v_as_2676_);
v___x_2682_ = lean_nat_dec_le(v_stop_2678_, v___x_2681_);
if (v___x_2682_ == 0)
{
uint8_t v___x_2683_; 
v___x_2683_ = lean_nat_dec_lt(v_start_2677_, v___x_2681_);
if (v___x_2683_ == 0)
{
return v___x_2679_;
}
else
{
size_t v___x_2684_; size_t v___x_2685_; lean_object* v___x_2686_; 
v___x_2684_ = lean_usize_of_nat(v_start_2677_);
v___x_2685_ = lean_usize_of_nat(v___x_2681_);
v___x_2686_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__9_spec__9(v_linterOpts_2675_, v_as_2676_, v___x_2684_, v___x_2685_, v___x_2679_);
return v___x_2686_;
}
}
else
{
size_t v___x_2687_; size_t v___x_2688_; lean_object* v___x_2689_; 
v___x_2687_ = lean_usize_of_nat(v_start_2677_);
v___x_2688_ = lean_usize_of_nat(v_stop_2678_);
v___x_2689_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__9_spec__9(v_linterOpts_2675_, v_as_2676_, v___x_2687_, v___x_2688_, v___x_2679_);
return v___x_2689_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__9___boxed(lean_object* v_linterOpts_2690_, lean_object* v_as_2691_, lean_object* v_start_2692_, lean_object* v_stop_2693_){
_start:
{
lean_object* v_res_2694_; 
v_res_2694_ = l_Array_filterMapM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__9(v_linterOpts_2690_, v_as_2691_, v_start_2692_, v_stop_2693_);
lean_dec(v_stop_2693_);
lean_dec(v_start_2692_);
lean_dec_ref(v_as_2691_);
lean_dec_ref(v_linterOpts_2690_);
return v_res_2694_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__3(lean_object* v_fst_2695_, lean_object* v_init_2696_, lean_object* v_x_2697_){
_start:
{
if (!lean_is_scalar(v_x_2697_))
{
lean_object* v_k_2699_; lean_object* v_v_2700_; lean_object* v_l_2701_; lean_object* v_r_2702_; uint8_t v_anyUnlocated_2703_; lean_object* v___x_2704_; lean_object* v_a_2705_; lean_object* v_a_2706_; lean_object* v___x_2708_; uint8_t v_isShared_2709_; uint8_t v_isSharedCheck_2719_; 
v_k_2699_ = lean_ctor_get(v_x_2697_, 1);
lean_inc(v_k_2699_);
v_v_2700_ = lean_ctor_get(v_x_2697_, 2);
lean_inc(v_v_2700_);
v_l_2701_ = lean_ctor_get(v_x_2697_, 3);
lean_inc(v_l_2701_);
v_r_2702_ = lean_ctor_get(v_x_2697_, 4);
lean_inc(v_r_2702_);
lean_dec_ref_known(v_x_2697_, 5);
v_anyUnlocated_2703_ = 1;
lean_inc(v_fst_2695_);
v___x_2704_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__3(v_fst_2695_, v_init_2696_, v_l_2701_);
v_a_2705_ = lean_ctor_get(v___x_2704_, 0);
lean_inc(v_a_2705_);
lean_dec_ref(v___x_2704_);
v_a_2706_ = lean_ctor_get(v_a_2705_, 0);
v_isSharedCheck_2719_ = !lean_is_exclusive(v_a_2705_);
if (v_isSharedCheck_2719_ == 0)
{
v___x_2708_ = v_a_2705_;
v_isShared_2709_ = v_isSharedCheck_2719_;
goto v_resetjp_2707_;
}
else
{
lean_inc(v_a_2706_);
lean_dec(v_a_2705_);
v___x_2708_ = lean_box(0);
v_isShared_2709_ = v_isSharedCheck_2719_;
goto v_resetjp_2707_;
}
v_resetjp_2707_:
{
lean_object* v___x_2710_; lean_object* v___x_2712_; 
v___x_2710_ = l_Lean_Name_toString(v_k_2699_, v_anyUnlocated_2703_);
lean_inc(v_fst_2695_);
if (v_isShared_2709_ == 0)
{
lean_ctor_set_tag(v___x_2708_, 0);
lean_ctor_set(v___x_2708_, 0, v_fst_2695_);
v___x_2712_ = v___x_2708_;
goto v_reusejp_2711_;
}
else
{
lean_object* v_reuseFailAlloc_2718_; 
v_reuseFailAlloc_2718_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2718_, 0, v_fst_2695_);
v___x_2712_ = v_reuseFailAlloc_2718_;
goto v_reusejp_2711_;
}
v_reusejp_2711_:
{
double v___x_2713_; lean_object* v___x_2714_; lean_object* v___x_2715_; lean_object* v___x_2716_; 
v___x_2713_ = lean_float_of_nat(v_v_2700_);
lean_dec(v_v_2700_);
v___x_2714_ = lean_alloc_ctor(0, 0, 8);
lean_ctor_set_float(v___x_2714_, 0, v___x_2713_);
v___x_2715_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2715_, 0, v___x_2710_);
lean_ctor_set(v___x_2715_, 1, v___x_2712_);
lean_ctor_set(v___x_2715_, 2, v___x_2714_);
v___x_2716_ = lean_array_push(v_a_2706_, v___x_2715_);
v_init_2696_ = v___x_2716_;
v_x_2697_ = v_r_2702_;
goto _start;
}
}
}
else
{
lean_object* v___x_2720_; lean_object* v___x_2721_; 
lean_dec(v_fst_2695_);
v___x_2720_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2720_, 0, v_init_2696_);
v___x_2721_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2721_, 0, v___x_2720_);
return v___x_2721_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__3___boxed(lean_object* v_fst_2722_, lean_object* v_init_2723_, lean_object* v_x_2724_, lean_object* v___y_2725_){
_start:
{
lean_object* v_res_2726_; 
v_res_2726_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__3(v_fst_2722_, v_init_2723_, v_x_2724_);
return v_res_2726_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__0___redArg(lean_object* v_t_2727_, lean_object* v_k_2728_, lean_object* v_fallback_2729_){
_start:
{
if (!lean_is_scalar(v_t_2727_))
{
lean_object* v_k_2730_; lean_object* v_v_2731_; lean_object* v_l_2732_; lean_object* v_r_2733_; uint8_t v___x_2734_; 
v_k_2730_ = lean_ctor_get(v_t_2727_, 1);
v_v_2731_ = lean_ctor_get(v_t_2727_, 2);
v_l_2732_ = lean_ctor_get(v_t_2727_, 3);
v_r_2733_ = lean_ctor_get(v_t_2727_, 4);
v___x_2734_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_2728_, v_k_2730_);
switch(v___x_2734_)
{
case 0:
{
v_t_2727_ = v_l_2732_;
goto _start;
}
case 1:
{
lean_inc(v_v_2731_);
return v_v_2731_;
}
case 2:
{
v_t_2727_ = v_r_2733_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_inc(v_fallback_2729_);
return v_fallback_2729_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__0___redArg___boxed(lean_object* v_t_2737_, lean_object* v_k_2738_, lean_object* v_fallback_2739_){
_start:
{
lean_object* v_res_2740_; 
v_res_2740_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__0___redArg(v_t_2737_, v_k_2738_, v_fallback_2739_);
lean_dec(v_fallback_2739_);
lean_dec(v_k_2738_);
lean_dec(v_t_2737_);
return v_res_2740_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__4(lean_object* v_as_2741_, size_t v_i_2742_, size_t v_stop_2743_, lean_object* v_b_2744_){
_start:
{
uint8_t v___x_2745_; 
v___x_2745_ = lean_usize_dec_eq(v_i_2742_, v_stop_2743_);
if (v___x_2745_ == 0)
{
lean_object* v___x_2746_; lean_object* v_linter_2747_; lean_object* v___x_2748_; lean_object* v___x_2749_; lean_object* v___x_2750_; lean_object* v___x_2751_; lean_object* v___x_2752_; size_t v___x_2753_; size_t v___x_2754_; 
v___x_2746_ = lean_array_uget_borrowed(v_as_2741_, v_i_2742_);
v_linter_2747_ = lean_ctor_get(v___x_2746_, 0);
v___x_2748_ = lean_unsigned_to_nat(0u);
v___x_2749_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__0___redArg(v_b_2744_, v_linter_2747_, v___x_2748_);
v___x_2750_ = lean_unsigned_to_nat(1u);
v___x_2751_ = lean_nat_add(v___x_2749_, v___x_2750_);
lean_dec(v___x_2749_);
lean_inc(v_linter_2747_);
v___x_2752_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_linter_2747_, v___x_2751_, v_b_2744_);
v___x_2753_ = ((size_t)1ULL);
v___x_2754_ = lean_usize_add(v_i_2742_, v___x_2753_);
v_i_2742_ = v___x_2754_;
v_b_2744_ = v___x_2752_;
goto _start;
}
else
{
return v_b_2744_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__4___boxed(lean_object* v_as_2756_, lean_object* v_i_2757_, lean_object* v_stop_2758_, lean_object* v_b_2759_){
_start:
{
size_t v_i_boxed_2760_; size_t v_stop_boxed_2761_; lean_object* v_res_2762_; 
v_i_boxed_2760_ = lean_unbox_usize(v_i_2757_);
lean_dec(v_i_2757_);
v_stop_boxed_2761_ = lean_unbox_usize(v_stop_2758_);
lean_dec(v_stop_2758_);
v_res_2762_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__4(v_as_2756_, v_i_boxed_2760_, v_stop_boxed_2761_, v_b_2759_);
lean_dec_ref(v_as_2756_);
return v_res_2762_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__8(lean_object* v_as_2763_, size_t v_sz_2764_, size_t v_i_2765_, lean_object* v_b_2766_){
_start:
{
lean_object* v_a_2769_; uint8_t v___x_2773_; 
v___x_2773_ = lean_usize_dec_lt(v_i_2765_, v_sz_2764_);
if (v___x_2773_ == 0)
{
lean_object* v___x_2774_; 
v___x_2774_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2774_, 0, v_b_2766_);
return v___x_2774_;
}
else
{
lean_object* v_a_2775_; lean_object* v_fst_2776_; lean_object* v_snd_2777_; lean_object* v___y_2779_; lean_object* v___x_2791_; lean_object* v___x_2792_; lean_object* v___x_2793_; uint8_t v___x_2794_; 
v_a_2775_ = lean_array_uget_borrowed(v_as_2763_, v_i_2765_);
v_fst_2776_ = lean_ctor_get(v_a_2775_, 0);
v_snd_2777_ = lean_ctor_get(v_a_2775_, 1);
v___x_2791_ = lean_box(1);
v___x_2792_ = lean_unsigned_to_nat(0u);
v___x_2793_ = lean_array_get_size(v_snd_2777_);
v___x_2794_ = lean_nat_dec_lt(v___x_2792_, v___x_2793_);
if (v___x_2794_ == 0)
{
v___y_2779_ = v___x_2791_;
goto v___jp_2778_;
}
else
{
size_t v___x_2795_; size_t v___x_2796_; lean_object* v___x_2797_; 
v___x_2795_ = ((size_t)0ULL);
v___x_2796_ = lean_usize_of_nat(v___x_2793_);
v___x_2797_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__4(v_snd_2777_, v___x_2795_, v___x_2796_, v___x_2791_);
v___y_2779_ = v___x_2797_;
goto v___jp_2778_;
}
v___jp_2778_:
{
lean_object* v___x_2780_; 
lean_inc(v_fst_2776_);
v___x_2780_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__3(v_fst_2776_, v_b_2766_, v___y_2779_);
if (lean_ptr_tag(v___x_2780_) == 0)
{
lean_object* v_a_2781_; lean_object* v_a_2782_; 
v_a_2781_ = lean_ctor_get(v___x_2780_, 0);
lean_inc(v_a_2781_);
lean_dec_ref_known(v___x_2780_, 1);
v_a_2782_ = lean_ctor_get(v_a_2781_, 0);
lean_inc(v_a_2782_);
lean_dec(v_a_2781_);
v_a_2769_ = v_a_2782_;
goto v___jp_2768_;
}
else
{
lean_object* v_a_2783_; lean_object* v___x_2785_; uint8_t v_isShared_2786_; uint8_t v_isSharedCheck_2790_; 
v_a_2783_ = lean_ctor_get(v___x_2780_, 0);
v_isSharedCheck_2790_ = !lean_is_exclusive(v___x_2780_);
if (v_isSharedCheck_2790_ == 0)
{
v___x_2785_ = v___x_2780_;
v_isShared_2786_ = v_isSharedCheck_2790_;
goto v_resetjp_2784_;
}
else
{
lean_inc(v_a_2783_);
lean_dec(v___x_2780_);
v___x_2785_ = lean_box(0);
v_isShared_2786_ = v_isSharedCheck_2790_;
goto v_resetjp_2784_;
}
v_resetjp_2784_:
{
lean_object* v___x_2788_; 
if (v_isShared_2786_ == 0)
{
v___x_2788_ = v___x_2785_;
goto v_reusejp_2787_;
}
else
{
lean_object* v_reuseFailAlloc_2789_; 
v_reuseFailAlloc_2789_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2789_, 0, v_a_2783_);
v___x_2788_ = v_reuseFailAlloc_2789_;
goto v_reusejp_2787_;
}
v_reusejp_2787_:
{
return v___x_2788_;
}
}
}
}
}
v___jp_2768_:
{
size_t v___x_2770_; size_t v___x_2771_; 
v___x_2770_ = ((size_t)1ULL);
v___x_2771_ = lean_usize_add(v_i_2765_, v___x_2770_);
v_i_2765_ = v___x_2771_;
v_b_2766_ = v_a_2769_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__8___boxed(lean_object* v_as_2798_, lean_object* v_sz_2799_, lean_object* v_i_2800_, lean_object* v_b_2801_, lean_object* v___y_2802_){
_start:
{
size_t v_sz_boxed_2803_; size_t v_i_boxed_2804_; lean_object* v_res_2805_; 
v_sz_boxed_2803_ = lean_unbox_usize(v_sz_2799_);
lean_dec(v_sz_2799_);
v_i_boxed_2804_ = lean_unbox_usize(v_i_2800_);
lean_dec(v_i_2800_);
v_res_2805_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__8(v_as_2798_, v_sz_boxed_2803_, v_i_boxed_2804_, v_b_2801_);
lean_dec_ref(v_as_2798_);
return v_res_2805_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__2(lean_object* v_fst_2809_, lean_object* v_val_2810_, lean_object* v_as_2811_, size_t v_sz_2812_, size_t v_i_2813_, lean_object* v_b_2814_){
_start:
{
lean_object* v_a_2817_; uint8_t v_anyUnlocated_2821_; 
v_anyUnlocated_2821_ = lean_usize_dec_lt(v_i_2813_, v_sz_2812_);
if (v_anyUnlocated_2821_ == 0)
{
lean_object* v___x_2822_; 
lean_dec_ref(v_val_2810_);
lean_dec(v_fst_2809_);
v___x_2822_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2822_, 0, v_b_2814_);
return v___x_2822_;
}
else
{
lean_object* v_fst_2823_; lean_object* v_snd_2824_; lean_object* v___x_2826_; uint8_t v_isShared_2827_; uint8_t v_isSharedCheck_2868_; 
v_fst_2823_ = lean_ctor_get(v_b_2814_, 0);
v_snd_2824_ = lean_ctor_get(v_b_2814_, 1);
v_isSharedCheck_2868_ = !lean_is_exclusive(v_b_2814_);
if (v_isSharedCheck_2868_ == 0)
{
v___x_2826_ = v_b_2814_;
v_isShared_2827_ = v_isSharedCheck_2868_;
goto v_resetjp_2825_;
}
else
{
lean_inc(v_snd_2824_);
lean_inc(v_fst_2823_);
lean_dec(v_b_2814_);
v___x_2826_ = lean_box(0);
v_isShared_2827_ = v_isSharedCheck_2868_;
goto v_resetjp_2825_;
}
v_resetjp_2825_:
{
lean_object* v_a_2828_; lean_object* v_position_x3f_2829_; 
v_a_2828_ = lean_array_uget(v_as_2811_, v_i_2813_);
v_position_x3f_2829_ = lean_ctor_get(v_a_2828_, 2);
if (!lean_is_scalar(v_position_x3f_2829_))
{
lean_object* v_linter_2853_; lean_object* v___x_2855_; uint8_t v_isShared_2856_; uint8_t v_isSharedCheck_2865_; 
lean_inc_ref(v_position_x3f_2829_);
v_linter_2853_ = lean_ctor_get(v_a_2828_, 0);
v_isSharedCheck_2865_ = !lean_is_exclusive(v_a_2828_);
if (v_isSharedCheck_2865_ == 0)
{
lean_object* v_unused_2866_; lean_object* v_unused_2867_; 
v_unused_2866_ = lean_ctor_get(v_a_2828_, 2);
lean_dec(v_unused_2866_);
v_unused_2867_ = lean_ctor_get(v_a_2828_, 1);
lean_dec(v_unused_2867_);
v___x_2855_ = v_a_2828_;
v_isShared_2856_ = v_isSharedCheck_2865_;
goto v_resetjp_2854_;
}
else
{
lean_inc(v_linter_2853_);
lean_dec(v_a_2828_);
v___x_2855_ = lean_box(0);
v_isShared_2856_ = v_isSharedCheck_2865_;
goto v_resetjp_2854_;
}
v_resetjp_2854_:
{
lean_object* v_val_2857_; lean_object* v___x_2859_; 
v_val_2857_ = lean_ctor_get(v_position_x3f_2829_, 0);
lean_inc(v_val_2857_);
lean_dec_ref_known(v_position_x3f_2829_, 1);
lean_inc_ref(v_val_2810_);
if (v_isShared_2856_ == 0)
{
lean_ctor_set(v___x_2855_, 2, v_linter_2853_);
lean_ctor_set(v___x_2855_, 1, v_val_2857_);
lean_ctor_set(v___x_2855_, 0, v_val_2810_);
v___x_2859_ = v___x_2855_;
goto v_reusejp_2858_;
}
else
{
lean_object* v_reuseFailAlloc_2864_; 
v_reuseFailAlloc_2864_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2864_, 0, v_val_2810_);
lean_ctor_set(v_reuseFailAlloc_2864_, 1, v_val_2857_);
lean_ctor_set(v_reuseFailAlloc_2864_, 2, v_linter_2853_);
v___x_2859_ = v_reuseFailAlloc_2864_;
goto v_reusejp_2858_;
}
v_reusejp_2858_:
{
lean_object* v___x_2860_; lean_object* v___x_2862_; 
v___x_2860_ = lean_array_push(v_fst_2823_, v___x_2859_);
if (v_isShared_2827_ == 0)
{
lean_ctor_set(v___x_2826_, 0, v___x_2860_);
v___x_2862_ = v___x_2826_;
goto v_reusejp_2861_;
}
else
{
lean_object* v_reuseFailAlloc_2863_; 
v_reuseFailAlloc_2863_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2863_, 0, v___x_2860_);
lean_ctor_set(v_reuseFailAlloc_2863_, 1, v_snd_2824_);
v___x_2862_ = v_reuseFailAlloc_2863_;
goto v_reusejp_2861_;
}
v_reusejp_2861_:
{
v_a_2817_ = v___x_2862_;
goto v___jp_2816_;
}
}
}
}
else
{
lean_object* v_linter_2830_; lean_object* v___x_2831_; lean_object* v___x_2832_; lean_object* v___x_2833_; lean_object* v___x_2834_; lean_object* v___x_2835_; lean_object* v___x_2836_; lean_object* v___x_2837_; lean_object* v___x_2838_; lean_object* v___x_2839_; lean_object* v___x_2840_; 
lean_dec(v_snd_2824_);
v_linter_2830_ = lean_ctor_get(v_a_2828_, 0);
lean_inc(v_linter_2830_);
lean_dec(v_a_2828_);
v___x_2831_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__2___closed__0));
v___x_2832_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_linter_2830_, v_anyUnlocated_2821_);
v___x_2833_ = lean_string_append(v___x_2831_, v___x_2832_);
lean_dec_ref(v___x_2832_);
v___x_2834_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__2___closed__1));
v___x_2835_ = lean_string_append(v___x_2833_, v___x_2834_);
lean_inc(v_fst_2809_);
v___x_2836_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_fst_2809_, v_anyUnlocated_2821_);
v___x_2837_ = lean_string_append(v___x_2835_, v___x_2836_);
lean_dec_ref(v___x_2836_);
v___x_2838_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__2___closed__2));
v___x_2839_ = lean_string_append(v___x_2837_, v___x_2838_);
v___x_2840_ = l_IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17(v___x_2839_);
if (lean_ptr_tag(v___x_2840_) == 0)
{
lean_object* v___x_2841_; lean_object* v___x_2843_; 
lean_dec_ref_known(v___x_2840_, 1);
v___x_2841_ = lean_box(v_anyUnlocated_2821_);
if (v_isShared_2827_ == 0)
{
lean_ctor_set(v___x_2826_, 1, v___x_2841_);
v___x_2843_ = v___x_2826_;
goto v_reusejp_2842_;
}
else
{
lean_object* v_reuseFailAlloc_2844_; 
v_reuseFailAlloc_2844_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2844_, 0, v_fst_2823_);
lean_ctor_set(v_reuseFailAlloc_2844_, 1, v___x_2841_);
v___x_2843_ = v_reuseFailAlloc_2844_;
goto v_reusejp_2842_;
}
v_reusejp_2842_:
{
v_a_2817_ = v___x_2843_;
goto v___jp_2816_;
}
}
else
{
lean_object* v_a_2845_; lean_object* v___x_2847_; uint8_t v_isShared_2848_; uint8_t v_isSharedCheck_2852_; 
lean_del_object(v___x_2826_);
lean_dec(v_fst_2823_);
lean_dec_ref(v_val_2810_);
lean_dec(v_fst_2809_);
v_a_2845_ = lean_ctor_get(v___x_2840_, 0);
v_isSharedCheck_2852_ = !lean_is_exclusive(v___x_2840_);
if (v_isSharedCheck_2852_ == 0)
{
v___x_2847_ = v___x_2840_;
v_isShared_2848_ = v_isSharedCheck_2852_;
goto v_resetjp_2846_;
}
else
{
lean_inc(v_a_2845_);
lean_dec(v___x_2840_);
v___x_2847_ = lean_box(0);
v_isShared_2848_ = v_isSharedCheck_2852_;
goto v_resetjp_2846_;
}
v_resetjp_2846_:
{
lean_object* v___x_2850_; 
if (v_isShared_2848_ == 0)
{
v___x_2850_ = v___x_2847_;
goto v_reusejp_2849_;
}
else
{
lean_object* v_reuseFailAlloc_2851_; 
v_reuseFailAlloc_2851_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2851_, 0, v_a_2845_);
v___x_2850_ = v_reuseFailAlloc_2851_;
goto v_reusejp_2849_;
}
v_reusejp_2849_:
{
return v___x_2850_;
}
}
}
}
}
}
v___jp_2816_:
{
size_t v___x_2818_; size_t v___x_2819_; 
v___x_2818_ = ((size_t)1ULL);
v___x_2819_ = lean_usize_add(v_i_2813_, v___x_2818_);
v_i_2813_ = v___x_2819_;
v_b_2814_ = v_a_2817_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__2___boxed(lean_object* v_fst_2869_, lean_object* v_val_2870_, lean_object* v_as_2871_, lean_object* v_sz_2872_, lean_object* v_i_2873_, lean_object* v_b_2874_, lean_object* v___y_2875_){
_start:
{
size_t v_sz_boxed_2876_; size_t v_i_boxed_2877_; lean_object* v_res_2878_; 
v_sz_boxed_2876_ = lean_unbox_usize(v_sz_2872_);
lean_dec(v_sz_2872_);
v_i_boxed_2877_ = lean_unbox_usize(v_i_2873_);
lean_dec(v_i_2873_);
v_res_2878_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__2(v_fst_2869_, v_val_2870_, v_as_2871_, v_sz_boxed_2876_, v_i_boxed_2877_, v_b_2874_);
lean_dec_ref(v_as_2871_);
return v_res_2878_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__7(lean_object* v_sp_2880_, lean_object* v_as_2881_, size_t v_sz_2882_, size_t v_i_2883_, lean_object* v_b_2884_){
_start:
{
lean_object* v_a_2887_; uint8_t v_anyUnlocated_2891_; 
v_anyUnlocated_2891_ = lean_usize_dec_lt(v_i_2883_, v_sz_2882_);
if (v_anyUnlocated_2891_ == 0)
{
lean_object* v___x_2892_; 
lean_dec(v_sp_2880_);
v___x_2892_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2892_, 0, v_b_2884_);
return v___x_2892_;
}
else
{
lean_object* v_a_2893_; lean_object* v_fst_2894_; lean_object* v_snd_2895_; lean_object* v_fst_2896_; lean_object* v_snd_2897_; lean_object* v___x_2899_; uint8_t v_isShared_2900_; uint8_t v_isSharedCheck_2947_; 
v_a_2893_ = lean_array_uget_borrowed(v_as_2881_, v_i_2883_);
v_fst_2894_ = lean_ctor_get(v_a_2893_, 0);
v_snd_2895_ = lean_ctor_get(v_a_2893_, 1);
v_fst_2896_ = lean_ctor_get(v_b_2884_, 0);
v_snd_2897_ = lean_ctor_get(v_b_2884_, 1);
v_isSharedCheck_2947_ = !lean_is_exclusive(v_b_2884_);
if (v_isSharedCheck_2947_ == 0)
{
v___x_2899_ = v_b_2884_;
v_isShared_2900_ = v_isSharedCheck_2947_;
goto v_resetjp_2898_;
}
else
{
lean_inc(v_snd_2897_);
lean_inc(v_fst_2896_);
lean_dec(v_b_2884_);
v___x_2899_ = lean_box(0);
v_isShared_2900_ = v_isSharedCheck_2947_;
goto v_resetjp_2898_;
}
v_resetjp_2898_:
{
lean_object* v___x_2901_; lean_object* v___x_2902_; 
v___x_2901_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__4));
lean_inc(v_fst_2894_);
lean_inc(v_sp_2880_);
v___x_2902_ = l_Lean_SearchPath_findWithExt(v_sp_2880_, v___x_2901_, v_fst_2894_);
if (lean_ptr_tag(v___x_2902_) == 0)
{
lean_object* v_a_2903_; 
v_a_2903_ = lean_ctor_get(v___x_2902_, 0);
lean_inc(v_a_2903_);
lean_dec_ref_known(v___x_2902_, 1);
if (lean_obj_tag(v_a_2903_) == 1)
{
lean_object* v_val_2904_; lean_object* v___x_2906_; 
v_val_2904_ = lean_ctor_get(v_a_2903_, 0);
lean_inc(v_val_2904_);
lean_dec_ref_known(v_a_2903_, 1);
if (v_isShared_2900_ == 0)
{
v___x_2906_ = v___x_2899_;
goto v_reusejp_2905_;
}
else
{
lean_object* v_reuseFailAlloc_2920_; 
v_reuseFailAlloc_2920_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2920_, 0, v_fst_2896_);
lean_ctor_set(v_reuseFailAlloc_2920_, 1, v_snd_2897_);
v___x_2906_ = v_reuseFailAlloc_2920_;
goto v_reusejp_2905_;
}
v_reusejp_2905_:
{
size_t v_sz_2907_; size_t v___x_2908_; lean_object* v___x_2909_; 
v_sz_2907_ = lean_array_size(v_snd_2895_);
v___x_2908_ = ((size_t)0ULL);
lean_inc(v_fst_2894_);
v___x_2909_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__2(v_fst_2894_, v_val_2904_, v_snd_2895_, v_sz_2907_, v___x_2908_, v___x_2906_);
if (lean_ptr_tag(v___x_2909_) == 0)
{
lean_object* v_a_2910_; lean_object* v_fst_2911_; lean_object* v_snd_2912_; lean_object* v___x_2914_; uint8_t v_isShared_2915_; uint8_t v_isSharedCheck_2919_; 
v_a_2910_ = lean_ctor_get(v___x_2909_, 0);
lean_inc(v_a_2910_);
lean_dec_ref_known(v___x_2909_, 1);
v_fst_2911_ = lean_ctor_get(v_a_2910_, 0);
v_snd_2912_ = lean_ctor_get(v_a_2910_, 1);
v_isSharedCheck_2919_ = !lean_is_exclusive(v_a_2910_);
if (v_isSharedCheck_2919_ == 0)
{
v___x_2914_ = v_a_2910_;
v_isShared_2915_ = v_isSharedCheck_2919_;
goto v_resetjp_2913_;
}
else
{
lean_inc(v_snd_2912_);
lean_inc(v_fst_2911_);
lean_dec(v_a_2910_);
v___x_2914_ = lean_box(0);
v_isShared_2915_ = v_isSharedCheck_2919_;
goto v_resetjp_2913_;
}
v_resetjp_2913_:
{
lean_object* v___x_2917_; 
if (v_isShared_2915_ == 0)
{
v___x_2917_ = v___x_2914_;
goto v_reusejp_2916_;
}
else
{
lean_object* v_reuseFailAlloc_2918_; 
v_reuseFailAlloc_2918_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2918_, 0, v_fst_2911_);
lean_ctor_set(v_reuseFailAlloc_2918_, 1, v_snd_2912_);
v___x_2917_ = v_reuseFailAlloc_2918_;
goto v_reusejp_2916_;
}
v_reusejp_2916_:
{
v_a_2887_ = v___x_2917_;
goto v___jp_2886_;
}
}
}
else
{
lean_dec(v_sp_2880_);
return v___x_2909_;
}
}
}
else
{
lean_object* v___x_2921_; lean_object* v___x_2922_; lean_object* v___x_2923_; lean_object* v___x_2924_; lean_object* v___x_2925_; lean_object* v___x_2926_; 
lean_dec(v_a_2903_);
lean_dec(v_snd_2897_);
v___x_2921_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__5));
lean_inc(v_fst_2894_);
v___x_2922_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_fst_2894_, v_anyUnlocated_2891_);
v___x_2923_ = lean_string_append(v___x_2921_, v___x_2922_);
lean_dec_ref(v___x_2922_);
v___x_2924_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__7___closed__0));
v___x_2925_ = lean_string_append(v___x_2923_, v___x_2924_);
v___x_2926_ = l_IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17(v___x_2925_);
if (lean_ptr_tag(v___x_2926_) == 0)
{
lean_object* v___x_2927_; lean_object* v___x_2929_; 
lean_dec_ref_known(v___x_2926_, 1);
v___x_2927_ = lean_box(v_anyUnlocated_2891_);
if (v_isShared_2900_ == 0)
{
lean_ctor_set(v___x_2899_, 1, v___x_2927_);
v___x_2929_ = v___x_2899_;
goto v_reusejp_2928_;
}
else
{
lean_object* v_reuseFailAlloc_2930_; 
v_reuseFailAlloc_2930_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2930_, 0, v_fst_2896_);
lean_ctor_set(v_reuseFailAlloc_2930_, 1, v___x_2927_);
v___x_2929_ = v_reuseFailAlloc_2930_;
goto v_reusejp_2928_;
}
v_reusejp_2928_:
{
v_a_2887_ = v___x_2929_;
goto v___jp_2886_;
}
}
else
{
lean_object* v_a_2931_; lean_object* v___x_2933_; uint8_t v_isShared_2934_; uint8_t v_isSharedCheck_2938_; 
lean_del_object(v___x_2899_);
lean_dec(v_fst_2896_);
lean_dec(v_sp_2880_);
v_a_2931_ = lean_ctor_get(v___x_2926_, 0);
v_isSharedCheck_2938_ = !lean_is_exclusive(v___x_2926_);
if (v_isSharedCheck_2938_ == 0)
{
v___x_2933_ = v___x_2926_;
v_isShared_2934_ = v_isSharedCheck_2938_;
goto v_resetjp_2932_;
}
else
{
lean_inc(v_a_2931_);
lean_dec(v___x_2926_);
v___x_2933_ = lean_box(0);
v_isShared_2934_ = v_isSharedCheck_2938_;
goto v_resetjp_2932_;
}
v_resetjp_2932_:
{
lean_object* v___x_2936_; 
if (v_isShared_2934_ == 0)
{
v___x_2936_ = v___x_2933_;
goto v_reusejp_2935_;
}
else
{
lean_object* v_reuseFailAlloc_2937_; 
v_reuseFailAlloc_2937_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2937_, 0, v_a_2931_);
v___x_2936_ = v_reuseFailAlloc_2937_;
goto v_reusejp_2935_;
}
v_reusejp_2935_:
{
return v___x_2936_;
}
}
}
}
}
else
{
lean_object* v_a_2939_; lean_object* v___x_2941_; uint8_t v_isShared_2942_; uint8_t v_isSharedCheck_2946_; 
lean_del_object(v___x_2899_);
lean_dec(v_snd_2897_);
lean_dec(v_fst_2896_);
lean_dec(v_sp_2880_);
v_a_2939_ = lean_ctor_get(v___x_2902_, 0);
v_isSharedCheck_2946_ = !lean_is_exclusive(v___x_2902_);
if (v_isSharedCheck_2946_ == 0)
{
v___x_2941_ = v___x_2902_;
v_isShared_2942_ = v_isSharedCheck_2946_;
goto v_resetjp_2940_;
}
else
{
lean_inc(v_a_2939_);
lean_dec(v___x_2902_);
v___x_2941_ = lean_box(0);
v_isShared_2942_ = v_isSharedCheck_2946_;
goto v_resetjp_2940_;
}
v_resetjp_2940_:
{
lean_object* v___x_2944_; 
if (v_isShared_2942_ == 0)
{
v___x_2944_ = v___x_2941_;
goto v_reusejp_2943_;
}
else
{
lean_object* v_reuseFailAlloc_2945_; 
v_reuseFailAlloc_2945_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2945_, 0, v_a_2939_);
v___x_2944_ = v_reuseFailAlloc_2945_;
goto v_reusejp_2943_;
}
v_reusejp_2943_:
{
return v___x_2944_;
}
}
}
}
}
v___jp_2886_:
{
size_t v___x_2888_; size_t v___x_2889_; 
v___x_2888_ = ((size_t)1ULL);
v___x_2889_ = lean_usize_add(v_i_2883_, v___x_2888_);
v_i_2883_ = v___x_2889_;
v_b_2884_ = v_a_2887_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__7___boxed(lean_object* v_sp_2948_, lean_object* v_as_2949_, lean_object* v_sz_2950_, lean_object* v_i_2951_, lean_object* v_b_2952_, lean_object* v___y_2953_){
_start:
{
size_t v_sz_boxed_2954_; size_t v_i_boxed_2955_; lean_object* v_res_2956_; 
v_sz_boxed_2954_ = lean_unbox_usize(v_sz_2950_);
lean_dec(v_sz_2950_);
v_i_boxed_2955_ = lean_unbox_usize(v_i_2951_);
lean_dec(v_i_2951_);
v_res_2956_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__7(v_sp_2948_, v_as_2949_, v_sz_boxed_2954_, v_i_boxed_2955_, v_b_2952_);
lean_dec_ref(v_as_2949_);
return v_res_2956_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__5(lean_object* v___y_2957_, lean_object* v_as_2958_, size_t v_sz_2959_, size_t v_i_2960_, lean_object* v_b_2961_){
_start:
{
uint8_t v___x_2963_; 
v___x_2963_ = lean_usize_dec_lt(v_i_2960_, v_sz_2959_);
if (v___x_2963_ == 0)
{
lean_object* v___x_2964_; 
lean_dec_ref(v___y_2957_);
v___x_2964_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2964_, 0, v_b_2961_);
return v___x_2964_;
}
else
{
lean_object* v_a_2965_; lean_object* v_message_2966_; lean_object* v_toBaseMessage_2967_; lean_object* v_kind_2968_; lean_object* v___x_2970_; uint8_t v_isShared_2971_; uint8_t v_isSharedCheck_2997_; 
v_a_2965_ = lean_array_uget_borrowed(v_as_2958_, v_i_2960_);
v_message_2966_ = lean_ctor_get(v_a_2965_, 1);
lean_inc_ref(v_message_2966_);
v_toBaseMessage_2967_ = lean_ctor_get(v_message_2966_, 0);
v_kind_2968_ = lean_ctor_get(v_message_2966_, 1);
v_isSharedCheck_2997_ = !lean_is_exclusive(v_message_2966_);
if (v_isSharedCheck_2997_ == 0)
{
v___x_2970_ = v_message_2966_;
v_isShared_2971_ = v_isSharedCheck_2997_;
goto v_resetjp_2969_;
}
else
{
lean_inc(v_kind_2968_);
lean_inc(v_toBaseMessage_2967_);
lean_dec(v_message_2966_);
v___x_2970_ = lean_box(0);
v_isShared_2971_ = v_isSharedCheck_2997_;
goto v_resetjp_2969_;
}
v_resetjp_2969_:
{
lean_object* v_pos_2972_; lean_object* v_endPos_2973_; uint8_t v_keepFullRange_2974_; uint8_t v_severity_2975_; uint8_t v_isSilent_2976_; lean_object* v_caption_2977_; lean_object* v_data_2978_; lean_object* v___x_2980_; uint8_t v_isShared_2981_; uint8_t v_isSharedCheck_2995_; 
v_pos_2972_ = lean_ctor_get(v_toBaseMessage_2967_, 1);
v_endPos_2973_ = lean_ctor_get(v_toBaseMessage_2967_, 2);
v_keepFullRange_2974_ = lean_ctor_get_uint8(v_toBaseMessage_2967_, sizeof(void*)*5);
v_severity_2975_ = lean_ctor_get_uint8(v_toBaseMessage_2967_, sizeof(void*)*5 + 1);
v_isSilent_2976_ = lean_ctor_get_uint8(v_toBaseMessage_2967_, sizeof(void*)*5 + 2);
v_caption_2977_ = lean_ctor_get(v_toBaseMessage_2967_, 3);
v_data_2978_ = lean_ctor_get(v_toBaseMessage_2967_, 4);
v_isSharedCheck_2995_ = !lean_is_exclusive(v_toBaseMessage_2967_);
if (v_isSharedCheck_2995_ == 0)
{
lean_object* v_unused_2996_; 
v_unused_2996_ = lean_ctor_get(v_toBaseMessage_2967_, 0);
lean_dec(v_unused_2996_);
v___x_2980_ = v_toBaseMessage_2967_;
v_isShared_2981_ = v_isSharedCheck_2995_;
goto v_resetjp_2979_;
}
else
{
lean_inc(v_data_2978_);
lean_inc(v_caption_2977_);
lean_inc(v_endPos_2973_);
lean_inc(v_pos_2972_);
lean_dec(v_toBaseMessage_2967_);
v___x_2980_ = lean_box(0);
v_isShared_2981_ = v_isSharedCheck_2995_;
goto v_resetjp_2979_;
}
v_resetjp_2979_:
{
lean_object* v___x_2982_; lean_object* v___x_2984_; 
v___x_2982_ = lean_box(0);
lean_inc_ref(v___y_2957_);
if (v_isShared_2981_ == 0)
{
lean_ctor_set(v___x_2980_, 0, v___y_2957_);
v___x_2984_ = v___x_2980_;
goto v_reusejp_2983_;
}
else
{
lean_object* v_reuseFailAlloc_2994_; 
v_reuseFailAlloc_2994_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v_reuseFailAlloc_2994_, 0, v___y_2957_);
lean_ctor_set(v_reuseFailAlloc_2994_, 1, v_pos_2972_);
lean_ctor_set(v_reuseFailAlloc_2994_, 2, v_endPos_2973_);
lean_ctor_set(v_reuseFailAlloc_2994_, 3, v_caption_2977_);
lean_ctor_set(v_reuseFailAlloc_2994_, 4, v_data_2978_);
lean_ctor_set_uint8(v_reuseFailAlloc_2994_, sizeof(void*)*5, v_keepFullRange_2974_);
lean_ctor_set_uint8(v_reuseFailAlloc_2994_, sizeof(void*)*5 + 1, v_severity_2975_);
lean_ctor_set_uint8(v_reuseFailAlloc_2994_, sizeof(void*)*5 + 2, v_isSilent_2976_);
v___x_2984_ = v_reuseFailAlloc_2994_;
goto v_reusejp_2983_;
}
v_reusejp_2983_:
{
lean_object* v___x_2986_; 
if (v_isShared_2971_ == 0)
{
lean_ctor_set(v___x_2970_, 0, v___x_2984_);
v___x_2986_ = v___x_2970_;
goto v_reusejp_2985_;
}
else
{
lean_object* v_reuseFailAlloc_2993_; 
v_reuseFailAlloc_2993_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2993_, 0, v___x_2984_);
lean_ctor_set(v_reuseFailAlloc_2993_, 1, v_kind_2968_);
v___x_2986_ = v_reuseFailAlloc_2993_;
goto v_reusejp_2985_;
}
v_reusejp_2985_:
{
uint8_t v___x_2987_; lean_object* v___x_2988_; lean_object* v___x_2989_; 
v___x_2987_ = 0;
v___x_2988_ = l_Lean_SerialMessage_toString(v___x_2986_, v___x_2987_);
v___x_2989_ = l_IO_print___at___00IO_println___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__13_spec__22(v___x_2988_);
if (lean_ptr_tag(v___x_2989_) == 0)
{
size_t v___x_2990_; size_t v___x_2991_; 
lean_dec_ref_known(v___x_2989_, 1);
v___x_2990_ = ((size_t)1ULL);
v___x_2991_ = lean_usize_add(v_i_2960_, v___x_2990_);
v_i_2960_ = v___x_2991_;
v_b_2961_ = v___x_2982_;
goto _start;
}
else
{
lean_dec_ref(v___y_2957_);
return v___x_2989_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__5___boxed(lean_object* v___y_2998_, lean_object* v_as_2999_, lean_object* v_sz_3000_, lean_object* v_i_3001_, lean_object* v_b_3002_, lean_object* v___y_3003_){
_start:
{
size_t v_sz_boxed_3004_; size_t v_i_boxed_3005_; lean_object* v_res_3006_; 
v_sz_boxed_3004_ = lean_unbox_usize(v_sz_3000_);
lean_dec(v_sz_3000_);
v_i_boxed_3005_ = lean_unbox_usize(v_i_3001_);
lean_dec(v_i_3001_);
v_res_3006_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__5(v___y_2998_, v_as_2999_, v_sz_boxed_3004_, v_i_boxed_3005_, v_b_3002_);
lean_dec_ref(v_as_2999_);
return v_res_3006_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__6(lean_object* v_sp_3009_, lean_object* v_as_3010_, size_t v_sz_3011_, size_t v_i_3012_, lean_object* v_b_3013_){
_start:
{
uint8_t v___x_3015_; 
v___x_3015_ = lean_usize_dec_lt(v_i_3012_, v_sz_3011_);
if (v___x_3015_ == 0)
{
lean_object* v___x_3016_; 
lean_dec(v_sp_3009_);
v___x_3016_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3016_, 0, v_b_3013_);
return v___x_3016_;
}
else
{
lean_object* v_a_3017_; lean_object* v_fst_3018_; lean_object* v_snd_3019_; lean_object* v___x_3020_; lean_object* v___x_3021_; lean_object* v___x_3022_; lean_object* v___x_3023_; lean_object* v___x_3024_; lean_object* v___x_3025_; lean_object* v___x_3026_; 
v_a_3017_ = lean_array_uget_borrowed(v_as_3010_, v_i_3012_);
v_fst_3018_ = lean_ctor_get(v_a_3017_, 0);
v_snd_3019_ = lean_ctor_get(v_a_3017_, 1);
v___x_3020_ = lean_box(0);
v___x_3021_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__6___closed__0));
lean_inc(v_fst_3018_);
v___x_3022_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_fst_3018_, v___x_3015_);
v___x_3023_ = lean_string_append(v___x_3021_, v___x_3022_);
v___x_3024_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__6___closed__1));
v___x_3025_ = lean_string_append(v___x_3023_, v___x_3024_);
v___x_3026_ = l_IO_println___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__13(v___x_3025_);
if (lean_ptr_tag(v___x_3026_) == 0)
{
lean_object* v___x_3027_; lean_object* v___x_3028_; 
lean_dec_ref_known(v___x_3026_, 1);
v___x_3027_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__4));
lean_inc(v_fst_3018_);
lean_inc(v_sp_3009_);
v___x_3028_ = l_Lean_SearchPath_findWithExt(v_sp_3009_, v___x_3027_, v_fst_3018_);
if (lean_ptr_tag(v___x_3028_) == 0)
{
lean_object* v_a_3029_; lean_object* v___y_3031_; 
v_a_3029_ = lean_ctor_get(v___x_3028_, 0);
lean_inc(v_a_3029_);
lean_dec_ref_known(v___x_3028_, 1);
if (!lean_is_scalar(v_a_3029_))
{
lean_object* v_val_3038_; 
lean_dec_ref(v___x_3022_);
v_val_3038_ = lean_ctor_get(v_a_3029_, 0);
lean_inc(v_val_3038_);
lean_dec_ref_known(v_a_3029_, 1);
v___y_3031_ = v_val_3038_;
goto v___jp_3030_;
}
else
{
v___y_3031_ = v___x_3022_;
goto v___jp_3030_;
}
v___jp_3030_:
{
size_t v_sz_3032_; size_t v___x_3033_; lean_object* v___x_3034_; 
v_sz_3032_ = lean_array_size(v_snd_3019_);
v___x_3033_ = ((size_t)0ULL);
v___x_3034_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__5(v___y_3031_, v_snd_3019_, v_sz_3032_, v___x_3033_, v___x_3020_);
if (lean_ptr_tag(v___x_3034_) == 0)
{
size_t v___x_3035_; size_t v___x_3036_; 
lean_dec_ref_known(v___x_3034_, 1);
v___x_3035_ = ((size_t)1ULL);
v___x_3036_ = lean_usize_add(v_i_3012_, v___x_3035_);
v_i_3012_ = v___x_3036_;
v_b_3013_ = v___x_3020_;
goto _start;
}
else
{
lean_dec(v_sp_3009_);
return v___x_3034_;
}
}
}
else
{
lean_object* v_a_3039_; lean_object* v___x_3041_; uint8_t v_isShared_3042_; uint8_t v_isSharedCheck_3046_; 
lean_dec_ref(v___x_3022_);
lean_dec(v_sp_3009_);
v_a_3039_ = lean_ctor_get(v___x_3028_, 0);
v_isSharedCheck_3046_ = !lean_is_exclusive(v___x_3028_);
if (v_isSharedCheck_3046_ == 0)
{
v___x_3041_ = v___x_3028_;
v_isShared_3042_ = v_isSharedCheck_3046_;
goto v_resetjp_3040_;
}
else
{
lean_inc(v_a_3039_);
lean_dec(v___x_3028_);
v___x_3041_ = lean_box(0);
v_isShared_3042_ = v_isSharedCheck_3046_;
goto v_resetjp_3040_;
}
v_resetjp_3040_:
{
lean_object* v___x_3044_; 
if (v_isShared_3042_ == 0)
{
v___x_3044_ = v___x_3041_;
goto v_reusejp_3043_;
}
else
{
lean_object* v_reuseFailAlloc_3045_; 
v_reuseFailAlloc_3045_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3045_, 0, v_a_3039_);
v___x_3044_ = v_reuseFailAlloc_3045_;
goto v_reusejp_3043_;
}
v_reusejp_3043_:
{
return v___x_3044_;
}
}
}
}
else
{
lean_dec_ref(v___x_3022_);
lean_dec(v_sp_3009_);
return v___x_3026_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__6___boxed(lean_object* v_sp_3047_, lean_object* v_as_3048_, lean_object* v_sz_3049_, lean_object* v_i_3050_, lean_object* v_b_3051_, lean_object* v___y_3052_){
_start:
{
size_t v_sz_boxed_3053_; size_t v_i_boxed_3054_; lean_object* v_res_3055_; 
v_sz_boxed_3053_ = lean_unbox_usize(v_sz_3049_);
lean_dec(v_sz_3049_);
v_i_boxed_3054_ = lean_unbox_usize(v_i_3050_);
lean_dec(v_i_3050_);
v_res_3055_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__6(v_sp_3047_, v_as_3048_, v_sz_boxed_3053_, v_i_boxed_3054_, v_b_3051_);
lean_dec_ref(v_as_3048_);
return v_res_3055_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters(lean_object* v_args_3060_, lean_object* v_linterOpts_3061_, lean_object* v_sp_3062_, lean_object* v_env_3063_, lean_object* v_mod_3064_){
_start:
{
uint8_t v_lintOnly_3066_; uint8_t v_mode_3067_; lean_object* v___y_3069_; uint8_t v___y_3070_; lean_object* v___y_3138_; lean_object* v___x_3144_; lean_object* v_textGroups_3145_; 
v_lintOnly_3066_ = lean_ctor_get_uint8(v_args_3060_, sizeof(void*)*4);
v_mode_3067_ = lean_ctor_get_uint8(v_args_3060_, sizeof(void*)*4 + 1);
v___x_3144_ = l_Lean_Name_getRoot(v_mod_3064_);
v_textGroups_3145_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_collectTextLints(v_env_3063_, v___x_3144_);
lean_dec(v___x_3144_);
if (v_lintOnly_3066_ == 0)
{
v___y_3138_ = v_textGroups_3145_;
goto v___jp_3137_;
}
else
{
lean_object* v___x_3146_; lean_object* v___x_3147_; lean_object* v___x_3148_; 
v___x_3146_ = lean_unsigned_to_nat(0u);
v___x_3147_ = lean_array_get_size(v_textGroups_3145_);
v___x_3148_ = l_Array_filterMapM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__9(v_linterOpts_3061_, v_textGroups_3145_, v___x_3146_, v___x_3147_);
lean_dec_ref(v_textGroups_3145_);
v___y_3138_ = v___x_3148_;
goto v___jp_3137_;
}
v___jp_3068_:
{
switch(v_mode_3067_)
{
case 0:
{
lean_object* v___x_3071_; size_t v_sz_3072_; size_t v___x_3073_; lean_object* v___x_3074_; 
v___x_3071_ = lean_box(0);
v_sz_3072_ = lean_array_size(v___y_3069_);
v___x_3073_ = ((size_t)0ULL);
v___x_3074_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__6(v_sp_3062_, v___y_3069_, v_sz_3072_, v___x_3073_, v___x_3071_);
lean_dec_ref(v___y_3069_);
if (lean_ptr_tag(v___x_3074_) == 0)
{
lean_object* v___x_3076_; uint8_t v_isShared_3077_; uint8_t v_isSharedCheck_3082_; 
v_isSharedCheck_3082_ = !lean_is_exclusive(v___x_3074_);
if (v_isSharedCheck_3082_ == 0)
{
lean_object* v_unused_3083_; 
v_unused_3083_ = lean_ctor_get(v___x_3074_, 0);
lean_dec(v_unused_3083_);
v___x_3076_ = v___x_3074_;
v_isShared_3077_ = v_isSharedCheck_3082_;
goto v_resetjp_3075_;
}
else
{
lean_dec(v___x_3074_);
v___x_3076_ = lean_box(0);
v_isShared_3077_ = v_isSharedCheck_3082_;
goto v_resetjp_3075_;
}
v_resetjp_3075_:
{
lean_object* v___x_3078_; lean_object* v___x_3080_; 
v___x_3078_ = lean_alloc_ctor(0, 0, 1);
lean_ctor_set_uint8(v___x_3078_, 0, v___y_3070_);
if (v_isShared_3077_ == 0)
{
lean_ctor_set(v___x_3076_, 0, v___x_3078_);
v___x_3080_ = v___x_3076_;
goto v_reusejp_3079_;
}
else
{
lean_object* v_reuseFailAlloc_3081_; 
v_reuseFailAlloc_3081_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3081_, 0, v___x_3078_);
v___x_3080_ = v_reuseFailAlloc_3081_;
goto v_reusejp_3079_;
}
v_reusejp_3079_:
{
return v___x_3080_;
}
}
}
else
{
lean_object* v_a_3084_; lean_object* v___x_3086_; uint8_t v_isShared_3087_; uint8_t v_isSharedCheck_3091_; 
v_a_3084_ = lean_ctor_get(v___x_3074_, 0);
v_isSharedCheck_3091_ = !lean_is_exclusive(v___x_3074_);
if (v_isSharedCheck_3091_ == 0)
{
v___x_3086_ = v___x_3074_;
v_isShared_3087_ = v_isSharedCheck_3091_;
goto v_resetjp_3085_;
}
else
{
lean_inc(v_a_3084_);
lean_dec(v___x_3074_);
v___x_3086_ = lean_box(0);
v_isShared_3087_ = v_isSharedCheck_3091_;
goto v_resetjp_3085_;
}
v_resetjp_3085_:
{
lean_object* v___x_3089_; 
if (v_isShared_3087_ == 0)
{
v___x_3089_ = v___x_3086_;
goto v_reusejp_3088_;
}
else
{
lean_object* v_reuseFailAlloc_3090_; 
v_reuseFailAlloc_3090_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3090_, 0, v_a_3084_);
v___x_3089_ = v_reuseFailAlloc_3090_;
goto v_reusejp_3088_;
}
v_reusejp_3088_:
{
return v___x_3089_;
}
}
}
}
case 1:
{
lean_object* v___x_3092_; size_t v_sz_3093_; size_t v___x_3094_; lean_object* v___x_3095_; 
v___x_3092_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters___closed__0));
v_sz_3093_ = lean_array_size(v___y_3069_);
v___x_3094_ = ((size_t)0ULL);
v___x_3095_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__7(v_sp_3062_, v___y_3069_, v_sz_3093_, v___x_3094_, v___x_3092_);
lean_dec_ref(v___y_3069_);
if (lean_ptr_tag(v___x_3095_) == 0)
{
lean_object* v_a_3096_; lean_object* v___x_3098_; uint8_t v_isShared_3099_; uint8_t v_isSharedCheck_3107_; 
v_a_3096_ = lean_ctor_get(v___x_3095_, 0);
v_isSharedCheck_3107_ = !lean_is_exclusive(v___x_3095_);
if (v_isSharedCheck_3107_ == 0)
{
v___x_3098_ = v___x_3095_;
v_isShared_3099_ = v_isSharedCheck_3107_;
goto v_resetjp_3097_;
}
else
{
lean_inc(v_a_3096_);
lean_dec(v___x_3095_);
v___x_3098_ = lean_box(0);
v_isShared_3099_ = v_isSharedCheck_3107_;
goto v_resetjp_3097_;
}
v_resetjp_3097_:
{
lean_object* v_fst_3100_; lean_object* v_snd_3101_; lean_object* v___x_3102_; uint8_t v___x_3103_; lean_object* v___x_3105_; 
v_fst_3100_ = lean_ctor_get(v_a_3096_, 0);
lean_inc(v_fst_3100_);
v_snd_3101_ = lean_ctor_get(v_a_3096_, 1);
lean_inc(v_snd_3101_);
lean_dec(v_a_3096_);
v___x_3102_ = lean_alloc_ctor(1, 1, 1);
lean_ctor_set(v___x_3102_, 0, v_fst_3100_);
v___x_3103_ = lean_unbox(v_snd_3101_);
lean_dec(v_snd_3101_);
lean_ctor_set_uint8(v___x_3102_, sizeof(void*)*1, v___x_3103_);
if (v_isShared_3099_ == 0)
{
lean_ctor_set(v___x_3098_, 0, v___x_3102_);
v___x_3105_ = v___x_3098_;
goto v_reusejp_3104_;
}
else
{
lean_object* v_reuseFailAlloc_3106_; 
v_reuseFailAlloc_3106_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3106_, 0, v___x_3102_);
v___x_3105_ = v_reuseFailAlloc_3106_;
goto v_reusejp_3104_;
}
v_reusejp_3104_:
{
return v___x_3105_;
}
}
}
else
{
lean_object* v_a_3108_; lean_object* v___x_3110_; uint8_t v_isShared_3111_; uint8_t v_isSharedCheck_3115_; 
v_a_3108_ = lean_ctor_get(v___x_3095_, 0);
v_isSharedCheck_3115_ = !lean_is_exclusive(v___x_3095_);
if (v_isSharedCheck_3115_ == 0)
{
v___x_3110_ = v___x_3095_;
v_isShared_3111_ = v_isSharedCheck_3115_;
goto v_resetjp_3109_;
}
else
{
lean_inc(v_a_3108_);
lean_dec(v___x_3095_);
v___x_3110_ = lean_box(0);
v_isShared_3111_ = v_isSharedCheck_3115_;
goto v_resetjp_3109_;
}
v_resetjp_3109_:
{
lean_object* v___x_3113_; 
if (v_isShared_3111_ == 0)
{
v___x_3113_ = v___x_3110_;
goto v_reusejp_3112_;
}
else
{
lean_object* v_reuseFailAlloc_3114_; 
v_reuseFailAlloc_3114_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3114_, 0, v_a_3108_);
v___x_3113_ = v_reuseFailAlloc_3114_;
goto v_reusejp_3112_;
}
v_reusejp_3112_:
{
return v___x_3113_;
}
}
}
}
case 2:
{
lean_object* v_codeQualityEntries_3116_; size_t v_sz_3117_; size_t v___x_3118_; lean_object* v___x_3119_; 
lean_dec(v_sp_3062_);
v_codeQualityEntries_3116_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_collectRecordedCodeQuality___closed__0));
v_sz_3117_ = lean_array_size(v___y_3069_);
v___x_3118_ = ((size_t)0ULL);
v___x_3119_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__8(v___y_3069_, v_sz_3117_, v___x_3118_, v_codeQualityEntries_3116_);
lean_dec_ref(v___y_3069_);
if (lean_ptr_tag(v___x_3119_) == 0)
{
lean_object* v_a_3120_; lean_object* v___x_3122_; uint8_t v_isShared_3123_; uint8_t v_isSharedCheck_3128_; 
v_a_3120_ = lean_ctor_get(v___x_3119_, 0);
v_isSharedCheck_3128_ = !lean_is_exclusive(v___x_3119_);
if (v_isSharedCheck_3128_ == 0)
{
v___x_3122_ = v___x_3119_;
v_isShared_3123_ = v_isSharedCheck_3128_;
goto v_resetjp_3121_;
}
else
{
lean_inc(v_a_3120_);
lean_dec(v___x_3119_);
v___x_3122_ = lean_box(0);
v_isShared_3123_ = v_isSharedCheck_3128_;
goto v_resetjp_3121_;
}
v_resetjp_3121_:
{
lean_object* v___x_3124_; lean_object* v___x_3126_; 
v___x_3124_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_3124_, 0, v_a_3120_);
if (v_isShared_3123_ == 0)
{
lean_ctor_set(v___x_3122_, 0, v___x_3124_);
v___x_3126_ = v___x_3122_;
goto v_reusejp_3125_;
}
else
{
lean_object* v_reuseFailAlloc_3127_; 
v_reuseFailAlloc_3127_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3127_, 0, v___x_3124_);
v___x_3126_ = v_reuseFailAlloc_3127_;
goto v_reusejp_3125_;
}
v_reusejp_3125_:
{
return v___x_3126_;
}
}
}
else
{
lean_object* v_a_3129_; lean_object* v___x_3131_; uint8_t v_isShared_3132_; uint8_t v_isSharedCheck_3136_; 
v_a_3129_ = lean_ctor_get(v___x_3119_, 0);
v_isSharedCheck_3136_ = !lean_is_exclusive(v___x_3119_);
if (v_isSharedCheck_3136_ == 0)
{
v___x_3131_ = v___x_3119_;
v_isShared_3132_ = v_isSharedCheck_3136_;
goto v_resetjp_3130_;
}
else
{
lean_inc(v_a_3129_);
lean_dec(v___x_3119_);
v___x_3131_ = lean_box(0);
v_isShared_3132_ = v_isSharedCheck_3136_;
goto v_resetjp_3130_;
}
v_resetjp_3130_:
{
lean_object* v___x_3134_; 
if (v_isShared_3132_ == 0)
{
v___x_3134_ = v___x_3131_;
goto v_reusejp_3133_;
}
else
{
lean_object* v_reuseFailAlloc_3135_; 
v_reuseFailAlloc_3135_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3135_, 0, v_a_3129_);
v___x_3134_ = v_reuseFailAlloc_3135_;
goto v_reusejp_3133_;
}
v_reusejp_3133_:
{
return v___x_3134_;
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
v___jp_3137_:
{
lean_object* v___x_3139_; lean_object* v___x_3140_; uint8_t v___x_3141_; 
v___x_3139_ = lean_array_get_size(v___y_3138_);
v___x_3140_ = lean_unsigned_to_nat(0u);
v___x_3141_ = lean_nat_dec_eq(v___x_3139_, v___x_3140_);
if (v___x_3141_ == 0)
{
uint8_t v___x_3142_; 
v___x_3142_ = 1;
v___y_3069_ = v___y_3138_;
v___y_3070_ = v___x_3142_;
goto v___jp_3068_;
}
else
{
uint8_t v___x_3143_; 
v___x_3143_ = 0;
v___y_3069_ = v___y_3138_;
v___y_3070_ = v___x_3143_;
goto v___jp_3068_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters___boxed(lean_object* v_args_3149_, lean_object* v_linterOpts_3150_, lean_object* v_sp_3151_, lean_object* v_env_3152_, lean_object* v_mod_3153_, lean_object* v_a_3154_){
_start:
{
lean_object* v_res_3155_; 
v_res_3155_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters(v_args_3149_, v_linterOpts_3150_, v_sp_3151_, v_env_3152_, v_mod_3153_);
lean_dec(v_mod_3153_);
lean_dec_ref(v_env_3152_);
lean_dec_ref(v_linterOpts_3150_);
lean_dec_ref(v_args_3149_);
return v_res_3155_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__0(lean_object* v_00_u03b4_3156_, lean_object* v_t_3157_, lean_object* v_k_3158_, lean_object* v_fallback_3159_){
_start:
{
lean_object* v___x_3160_; 
v___x_3160_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__0___redArg(v_t_3157_, v_k_3158_, v_fallback_3159_);
return v___x_3160_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__0___boxed(lean_object* v_00_u03b4_3161_, lean_object* v_t_3162_, lean_object* v_k_3163_, lean_object* v_fallback_3164_){
_start:
{
lean_object* v_res_3165_; 
v_res_3165_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__0(v_00_u03b4_3161_, v_t_3162_, v_k_3163_, v_fallback_3164_);
lean_dec(v_fallback_3164_);
lean_dec(v_k_3163_);
lean_dec(v_t_3162_);
return v_res_3165_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___lam__0(uint8_t v___y_3166_, lean_object* v_____r_3167_, lean_object* v___y_3168_, lean_object* v___y_3169_){
_start:
{
lean_object* v___x_3171_; lean_object* v___x_3172_; 
v___x_3171_ = lean_alloc_ctor(0, 0, 1);
lean_ctor_set_uint8(v___x_3171_, 0, v___y_3166_);
v___x_3172_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3172_, 0, v___x_3171_);
return v___x_3172_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___lam__0___boxed(lean_object* v___y_3173_, lean_object* v_____r_3174_, lean_object* v___y_3175_, lean_object* v___y_3176_, lean_object* v___y_3177_){
_start:
{
uint8_t v___y_14617__boxed_3178_; lean_object* v_res_3179_; 
v___y_14617__boxed_3178_ = lean_unbox(v___y_3173_);
v_res_3179_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___lam__0(v___y_14617__boxed_3178_, v_____r_3174_, v___y_3175_, v___y_3176_);
lean_dec(v___y_3176_);
lean_dec_ref(v___y_3175_);
return v_res_3179_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__0(void){
_start:
{
lean_object* v___x_3180_; lean_object* v___x_3181_; 
v___x_3180_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__15, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__15_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__15);
v___x_3181_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3181_, 0, v___x_3180_);
return v___x_3181_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__1(void){
_start:
{
lean_object* v___x_3182_; lean_object* v___x_3183_; lean_object* v___x_3184_; 
v___x_3182_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__0);
v___x_3183_ = lean_unsigned_to_nat(0u);
v___x_3184_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_3184_, 0, v___x_3183_);
lean_ctor_set(v___x_3184_, 1, v___x_3183_);
lean_ctor_set(v___x_3184_, 2, v___x_3183_);
lean_ctor_set(v___x_3184_, 3, v___x_3183_);
lean_ctor_set(v___x_3184_, 4, v___x_3182_);
lean_ctor_set(v___x_3184_, 5, v___x_3182_);
lean_ctor_set(v___x_3184_, 6, v___x_3182_);
lean_ctor_set(v___x_3184_, 7, v___x_3182_);
lean_ctor_set(v___x_3184_, 8, v___x_3182_);
lean_ctor_set(v___x_3184_, 9, v___x_3182_);
lean_ctor_set(v___x_3184_, 10, v___x_3182_);
return v___x_3184_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__2(void){
_start:
{
lean_object* v___x_3185_; lean_object* v___x_3186_; lean_object* v___x_3187_; 
v___x_3185_ = lean_unsigned_to_nat(32u);
v___x_3186_ = lean_mk_empty_array_with_capacity(v___x_3185_);
v___x_3187_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3187_, 0, v___x_3186_);
return v___x_3187_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__3(void){
_start:
{
size_t v___x_3188_; lean_object* v___x_3189_; lean_object* v___x_3190_; lean_object* v___x_3191_; lean_object* v___x_3192_; lean_object* v___x_3193_; 
v___x_3188_ = ((size_t)5ULL);
v___x_3189_ = lean_unsigned_to_nat(0u);
v___x_3190_ = lean_unsigned_to_nat(32u);
v___x_3191_ = lean_mk_empty_array_with_capacity(v___x_3190_);
v___x_3192_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__2);
v___x_3193_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_3193_, 0, v___x_3192_);
lean_ctor_set(v___x_3193_, 1, v___x_3191_);
lean_ctor_set(v___x_3193_, 2, v___x_3189_);
lean_ctor_set(v___x_3193_, 3, v___x_3189_);
lean_ctor_set_usize(v___x_3193_, 4, v___x_3188_);
return v___x_3193_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__4(void){
_start:
{
lean_object* v___x_3194_; lean_object* v___x_3195_; lean_object* v___x_3196_; lean_object* v___x_3197_; 
v___x_3194_ = lean_box(1);
v___x_3195_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__3);
v___x_3196_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__0);
v___x_3197_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3197_, 0, v___x_3196_);
lean_ctor_set(v___x_3197_, 1, v___x_3195_);
lean_ctor_set(v___x_3197_, 2, v___x_3194_);
return v___x_3197_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18(lean_object* v_msgData_3198_, lean_object* v___y_3199_, lean_object* v___y_3200_){
_start:
{
lean_object* v___x_3202_; lean_object* v_toCold_3203_; lean_object* v_env_3204_; lean_object* v_options_3205_; uint8_t v___x_3206_; lean_object* v_env_3207_; lean_object* v___x_3208_; lean_object* v___x_3209_; lean_object* v___x_3210_; lean_object* v___x_3211_; lean_object* v___x_3212_; 
v___x_3202_ = lean_st_ref_get(v___y_3200_);
v_toCold_3203_ = lean_ctor_get(v___y_3199_, 0);
v_env_3204_ = lean_ctor_get(v___x_3202_, 0);
lean_inc_ref(v_env_3204_);
lean_dec(v___x_3202_);
v_options_3205_ = lean_ctor_get(v_toCold_3203_, 2);
v___x_3206_ = 0;
v_env_3207_ = l_Lean_Environment_setRecordingDeps(v_env_3204_, v___x_3206_);
v___x_3208_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__1);
v___x_3209_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__4);
lean_inc_ref(v_options_3205_);
v___x_3210_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3210_, 0, v_env_3207_);
lean_ctor_set(v___x_3210_, 1, v___x_3208_);
lean_ctor_set(v___x_3210_, 2, v___x_3209_);
lean_ctor_set(v___x_3210_, 3, v_options_3205_);
v___x_3211_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3211_, 0, v___x_3210_);
lean_ctor_set(v___x_3211_, 1, v_msgData_3198_);
v___x_3212_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3212_, 0, v___x_3211_);
return v___x_3212_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___boxed(lean_object* v_msgData_3213_, lean_object* v___y_3214_, lean_object* v___y_3215_, lean_object* v___y_3216_){
_start:
{
lean_object* v_res_3217_; 
v_res_3217_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18(v_msgData_3213_, v___y_3214_, v___y_3215_);
lean_dec(v___y_3215_);
lean_dec_ref(v___y_3214_);
return v_res_3217_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17___redArg(lean_object* v_msg_3218_, lean_object* v___y_3219_, lean_object* v___y_3220_){
_start:
{
lean_object* v_ref_3222_; lean_object* v___x_3223_; lean_object* v_a_3224_; lean_object* v___x_3226_; uint8_t v_isShared_3227_; uint8_t v_isSharedCheck_3232_; 
v_ref_3222_ = lean_ctor_get(v___y_3219_, 2);
v___x_3223_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18(v_msg_3218_, v___y_3219_, v___y_3220_);
v_a_3224_ = lean_ctor_get(v___x_3223_, 0);
v_isSharedCheck_3232_ = !lean_is_exclusive(v___x_3223_);
if (v_isSharedCheck_3232_ == 0)
{
v___x_3226_ = v___x_3223_;
v_isShared_3227_ = v_isSharedCheck_3232_;
goto v_resetjp_3225_;
}
else
{
lean_inc(v_a_3224_);
lean_dec(v___x_3223_);
v___x_3226_ = lean_box(0);
v_isShared_3227_ = v_isSharedCheck_3232_;
goto v_resetjp_3225_;
}
v_resetjp_3225_:
{
lean_object* v___x_3228_; lean_object* v___x_3230_; 
lean_inc(v_ref_3222_);
v___x_3228_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3228_, 0, v_ref_3222_);
lean_ctor_set(v___x_3228_, 1, v_a_3224_);
if (v_isShared_3227_ == 0)
{
lean_ctor_set_tag(v___x_3226_, 1);
lean_ctor_set(v___x_3226_, 0, v___x_3228_);
v___x_3230_ = v___x_3226_;
goto v_reusejp_3229_;
}
else
{
lean_object* v_reuseFailAlloc_3231_; 
v_reuseFailAlloc_3231_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3231_, 0, v___x_3228_);
v___x_3230_ = v_reuseFailAlloc_3231_;
goto v_reusejp_3229_;
}
v_reusejp_3229_:
{
return v___x_3230_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17___redArg___boxed(lean_object* v_msg_3233_, lean_object* v___y_3234_, lean_object* v___y_3235_, lean_object* v___y_3236_){
_start:
{
lean_object* v_res_3237_; 
v_res_3237_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17___redArg(v_msg_3233_, v___y_3234_, v___y_3235_);
lean_dec(v___y_3235_);
lean_dec_ref(v___y_3234_);
return v_res_3237_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15___redArg(lean_object* v_ref_3238_, lean_object* v_msg_3239_, lean_object* v___y_3240_, lean_object* v___y_3241_){
_start:
{
lean_object* v_toCold_3243_; lean_object* v_currRecDepth_3244_; lean_object* v_ref_3245_; uint16_t v_optionFlags_3246_; uint8_t v_suppressElabErrors_3247_; uint8_t v_checkDeprecated_3248_; uint8_t v_isRecordingDeps_3249_; lean_object* v_ref_3250_; lean_object* v___x_3251_; lean_object* v___x_3252_; 
v_toCold_3243_ = lean_ctor_get(v___y_3240_, 0);
v_currRecDepth_3244_ = lean_ctor_get(v___y_3240_, 1);
v_ref_3245_ = lean_ctor_get(v___y_3240_, 2);
v_optionFlags_3246_ = lean_ctor_get_uint16(v___y_3240_, sizeof(void*)*3);
v_suppressElabErrors_3247_ = lean_ctor_get_uint8(v___y_3240_, sizeof(void*)*3 + 2);
v_checkDeprecated_3248_ = lean_ctor_get_uint8(v___y_3240_, sizeof(void*)*3 + 3);
v_isRecordingDeps_3249_ = lean_ctor_get_uint8(v___y_3240_, sizeof(void*)*3 + 4);
v_ref_3250_ = l_Lean_replaceRef(v_ref_3238_, v_ref_3245_);
lean_inc(v_currRecDepth_3244_);
lean_inc_ref(v_toCold_3243_);
v___x_3251_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_3251_, 0, v_toCold_3243_);
lean_ctor_set(v___x_3251_, 1, v_currRecDepth_3244_);
lean_ctor_set(v___x_3251_, 2, v_ref_3250_);
lean_ctor_set_uint16(v___x_3251_, sizeof(void*)*3, v_optionFlags_3246_);
lean_ctor_set_uint8(v___x_3251_, sizeof(void*)*3 + 2, v_suppressElabErrors_3247_);
lean_ctor_set_uint8(v___x_3251_, sizeof(void*)*3 + 3, v_checkDeprecated_3248_);
lean_ctor_set_uint8(v___x_3251_, sizeof(void*)*3 + 4, v_isRecordingDeps_3249_);
v___x_3252_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17___redArg(v_msg_3239_, v___x_3251_, v___y_3241_);
lean_dec_ref_known(v___x_3251_, 3);
return v___x_3252_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15___redArg___boxed(lean_object* v_ref_3253_, lean_object* v_msg_3254_, lean_object* v___y_3255_, lean_object* v___y_3256_, lean_object* v___y_3257_){
_start:
{
lean_object* v_res_3258_; 
v_res_3258_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15___redArg(v_ref_3253_, v_msg_3254_, v___y_3255_, v___y_3256_);
lean_dec(v___y_3256_);
lean_dec_ref(v___y_3255_);
lean_dec(v_ref_3253_);
return v_res_3258_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__1(void){
_start:
{
lean_object* v___x_3260_; lean_object* v___x_3261_; 
v___x_3260_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__0));
v___x_3261_ = l_Lean_stringToMessageData(v___x_3260_);
return v___x_3261_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__3(void){
_start:
{
lean_object* v___x_3263_; lean_object* v___x_3264_; 
v___x_3263_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__2));
v___x_3264_ = l_Lean_stringToMessageData(v___x_3263_);
return v___x_3264_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__5(void){
_start:
{
lean_object* v___x_3266_; lean_object* v___x_3267_; 
v___x_3266_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__4));
v___x_3267_ = l_Lean_stringToMessageData(v___x_3266_);
return v___x_3267_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__7(void){
_start:
{
lean_object* v___x_3269_; lean_object* v___x_3270_; 
v___x_3269_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__6));
v___x_3270_ = l_Lean_stringToMessageData(v___x_3269_);
return v___x_3270_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__9(void){
_start:
{
lean_object* v___x_3272_; lean_object* v___x_3273_; 
v___x_3272_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__8));
v___x_3273_ = l_Lean_stringToMessageData(v___x_3272_);
return v___x_3273_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__11(void){
_start:
{
lean_object* v___x_3275_; lean_object* v___x_3276_; 
v___x_3275_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__10));
v___x_3276_ = l_Lean_stringToMessageData(v___x_3275_);
return v___x_3276_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__13(void){
_start:
{
lean_object* v___x_3278_; lean_object* v___x_3279_; 
v___x_3278_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__12));
v___x_3279_ = l_Lean_stringToMessageData(v___x_3278_);
return v___x_3279_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__15(void){
_start:
{
lean_object* v___x_3281_; lean_object* v___x_3282_; 
v___x_3281_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__14));
v___x_3282_ = l_Lean_stringToMessageData(v___x_3281_);
return v___x_3282_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__17(void){
_start:
{
lean_object* v___x_3284_; lean_object* v___x_3285_; 
v___x_3284_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__16));
v___x_3285_ = l_Lean_stringToMessageData(v___x_3284_);
return v___x_3285_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__19(void){
_start:
{
lean_object* v___x_3287_; lean_object* v___x_3288_; 
v___x_3287_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__18));
v___x_3288_ = l_Lean_stringToMessageData(v___x_3287_);
return v___x_3288_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__21(void){
_start:
{
lean_object* v___x_3290_; lean_object* v___x_3291_; 
v___x_3290_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__20));
v___x_3291_ = l_Lean_stringToMessageData(v___x_3290_);
return v___x_3291_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg(lean_object* v_msg_3292_, lean_object* v_declHint_3293_, lean_object* v___y_3294_){
_start:
{
lean_object* v___x_3296_; lean_object* v___x_3297_; lean_object* v_env_3298_; uint8_t v___x_3299_; 
v___x_3296_ = lean_box(0);
v___x_3297_ = lean_st_ref_get(v___y_3294_);
v_env_3298_ = lean_ctor_get(v___x_3297_, 0);
lean_inc_ref(v_env_3298_);
lean_dec(v___x_3297_);
v___x_3299_ = l_Lean_Name_isAnonymous(v_declHint_3293_);
if (v___x_3299_ == 0)
{
uint8_t v_isExporting_3300_; 
v_isExporting_3300_ = lean_ctor_get_uint8(v_env_3298_, sizeof(void*)*13);
if (v_isExporting_3300_ == 0)
{
lean_object* v___x_3301_; 
lean_dec_ref(v_env_3298_);
lean_dec(v_declHint_3293_);
v___x_3301_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3301_, 0, v_msg_3292_);
return v___x_3301_;
}
else
{
lean_object* v___x_3302_; uint8_t v___x_3303_; 
lean_inc_ref(v_env_3298_);
v___x_3302_ = l_Lean_Environment_setExporting(v_env_3298_, v___x_3299_);
v___x_3303_ = l_Lean_Environment_contains(v___x_3302_, v_declHint_3293_, v_isExporting_3300_);
if (v___x_3303_ == 0)
{
lean_object* v___x_3304_; 
lean_dec_ref(v___x_3302_);
lean_dec_ref(v_env_3298_);
lean_dec(v_declHint_3293_);
v___x_3304_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3304_, 0, v_msg_3292_);
return v___x_3304_;
}
else
{
lean_object* v___x_3305_; lean_object* v___x_3306_; lean_object* v___x_3307_; lean_object* v___x_3308_; lean_object* v___x_3309_; lean_object* v_c_3310_; lean_object* v___x_3311_; 
v___x_3305_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__1);
v___x_3306_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__4);
v___x_3307_ = l_Lean_Options_empty;
lean_inc_ref(v___x_3302_);
v___x_3308_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3308_, 0, v___x_3302_);
lean_ctor_set(v___x_3308_, 1, v___x_3305_);
lean_ctor_set(v___x_3308_, 2, v___x_3306_);
lean_ctor_set(v___x_3308_, 3, v___x_3307_);
lean_inc(v_declHint_3293_);
v___x_3309_ = l_Lean_MessageData_ofConstName(v_declHint_3293_, v___x_3299_);
v_c_3310_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_c_3310_, 0, v___x_3308_);
lean_ctor_set(v_c_3310_, 1, v___x_3309_);
v___x_3311_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_3302_, v_declHint_3293_);
lean_dec_ref(v___x_3302_);
if (!lean_is_scalar(v___x_3311_))
{
lean_object* v_val_3319_; lean_object* v___x_3321_; uint8_t v_isShared_3322_; uint8_t v_isSharedCheck_3372_; 
v_val_3319_ = lean_ctor_get(v___x_3311_, 0);
v_isSharedCheck_3372_ = !lean_is_exclusive(v___x_3311_);
if (v_isSharedCheck_3372_ == 0)
{
v___x_3321_ = v___x_3311_;
v_isShared_3322_ = v_isSharedCheck_3372_;
goto v_resetjp_3320_;
}
else
{
lean_inc(v_val_3319_);
lean_dec(v___x_3311_);
v___x_3321_ = lean_box(0);
v_isShared_3322_ = v_isSharedCheck_3372_;
goto v_resetjp_3320_;
}
v_resetjp_3320_:
{
lean_object* v___x_3323_; lean_object* v_modules_3324_; lean_object* v_moduleNames_3325_; lean_object* v_mod_3326_; uint8_t v___x_3341_; 
v___x_3323_ = l_Lean_Environment_header(v_env_3298_);
lean_dec_ref(v_env_3298_);
v_modules_3324_ = lean_ctor_get(v___x_3323_, 3);
lean_inc_ref(v_modules_3324_);
v_moduleNames_3325_ = lean_ctor_get(v___x_3323_, 4);
lean_inc_ref(v_moduleNames_3325_);
lean_dec_ref(v___x_3323_);
v_mod_3326_ = lean_array_get(v___x_3296_, v_moduleNames_3325_, v_val_3319_);
lean_dec_ref(v_moduleNames_3325_);
v___x_3341_ = l_Lean_isPrivateName(v_declHint_3293_);
lean_dec(v_declHint_3293_);
if (v___x_3341_ == 0)
{
lean_object* v___x_3342_; uint8_t v___x_3343_; 
v___x_3342_ = lean_array_get_size(v_modules_3324_);
v___x_3343_ = lean_nat_dec_lt(v_val_3319_, v___x_3342_);
if (v___x_3343_ == 0)
{
lean_dec_ref(v_modules_3324_);
lean_dec(v_val_3319_);
goto v___jp_3327_;
}
else
{
lean_object* v___x_3344_; lean_object* v_toImport_3345_; uint8_t v_isExported_3346_; 
v___x_3344_ = lean_array_fget(v_modules_3324_, v_val_3319_);
lean_dec(v_val_3319_);
lean_dec_ref(v_modules_3324_);
v_toImport_3345_ = lean_ctor_get(v___x_3344_, 0);
lean_inc_ref(v_toImport_3345_);
lean_dec(v___x_3344_);
v_isExported_3346_ = lean_ctor_get_uint8(v_toImport_3345_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_3345_);
if (v_isExported_3346_ == 0)
{
goto v___jp_3327_;
}
else
{
lean_object* v___x_3347_; lean_object* v___x_3348_; lean_object* v___x_3349_; lean_object* v___x_3350_; lean_object* v___x_3351_; lean_object* v___x_3352_; lean_object* v___x_3353_; lean_object* v___x_3354_; lean_object* v___x_3355_; lean_object* v___x_3356_; lean_object* v___x_3357_; lean_object* v___x_3358_; lean_object* v___x_3359_; lean_object* v___x_3360_; 
lean_del_object(v___x_3321_);
v___x_3347_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__11, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__11_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__11);
v___x_3348_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3348_, 0, v___x_3347_);
lean_ctor_set(v___x_3348_, 1, v_c_3310_);
v___x_3349_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__13, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__13_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__13);
v___x_3350_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3350_, 0, v___x_3348_);
lean_ctor_set(v___x_3350_, 1, v___x_3349_);
v___x_3351_ = l_Lean_MessageData_ofName(v_mod_3326_);
lean_inc_ref(v___x_3351_);
v___x_3352_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3352_, 0, v___x_3350_);
lean_ctor_set(v___x_3352_, 1, v___x_3351_);
v___x_3353_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__15, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__15_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__15);
v___x_3354_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3354_, 0, v___x_3352_);
lean_ctor_set(v___x_3354_, 1, v___x_3353_);
v___x_3355_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3355_, 0, v___x_3354_);
lean_ctor_set(v___x_3355_, 1, v___x_3351_);
v___x_3356_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__17, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__17_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__17);
v___x_3357_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3357_, 0, v___x_3355_);
lean_ctor_set(v___x_3357_, 1, v___x_3356_);
v___x_3358_ = l_Lean_MessageData_note(v___x_3357_);
v___x_3359_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3359_, 0, v_msg_3292_);
lean_ctor_set(v___x_3359_, 1, v___x_3358_);
v___x_3360_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3360_, 0, v___x_3359_);
return v___x_3360_;
}
}
}
else
{
lean_object* v___x_3361_; lean_object* v___x_3362_; lean_object* v___x_3363_; lean_object* v___x_3364_; lean_object* v___x_3365_; lean_object* v___x_3366_; lean_object* v___x_3367_; lean_object* v___x_3368_; lean_object* v___x_3369_; lean_object* v___x_3370_; lean_object* v___x_3371_; 
lean_dec_ref(v_modules_3324_);
lean_del_object(v___x_3321_);
lean_dec(v_val_3319_);
v___x_3361_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__1);
v___x_3362_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3362_, 0, v___x_3361_);
lean_ctor_set(v___x_3362_, 1, v_c_3310_);
v___x_3363_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__19, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__19_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__19);
v___x_3364_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3364_, 0, v___x_3362_);
lean_ctor_set(v___x_3364_, 1, v___x_3363_);
v___x_3365_ = l_Lean_MessageData_ofName(v_mod_3326_);
v___x_3366_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3366_, 0, v___x_3364_);
lean_ctor_set(v___x_3366_, 1, v___x_3365_);
v___x_3367_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__21, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__21_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__21);
v___x_3368_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3368_, 0, v___x_3366_);
lean_ctor_set(v___x_3368_, 1, v___x_3367_);
v___x_3369_ = l_Lean_MessageData_note(v___x_3368_);
v___x_3370_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3370_, 0, v_msg_3292_);
lean_ctor_set(v___x_3370_, 1, v___x_3369_);
v___x_3371_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3371_, 0, v___x_3370_);
return v___x_3371_;
}
v___jp_3327_:
{
lean_object* v___x_3328_; lean_object* v___x_3329_; lean_object* v___x_3330_; lean_object* v___x_3331_; lean_object* v___x_3332_; lean_object* v___x_3333_; lean_object* v___x_3334_; lean_object* v___x_3335_; lean_object* v___x_3336_; lean_object* v___x_3337_; lean_object* v___x_3339_; 
v___x_3328_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__5, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__5_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__5);
v___x_3329_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3329_, 0, v___x_3328_);
lean_ctor_set(v___x_3329_, 1, v_c_3310_);
v___x_3330_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__7);
v___x_3331_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3331_, 0, v___x_3329_);
lean_ctor_set(v___x_3331_, 1, v___x_3330_);
v___x_3332_ = l_Lean_MessageData_ofName(v_mod_3326_);
v___x_3333_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3333_, 0, v___x_3331_);
lean_ctor_set(v___x_3333_, 1, v___x_3332_);
v___x_3334_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__9, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__9_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__9);
v___x_3335_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3335_, 0, v___x_3333_);
lean_ctor_set(v___x_3335_, 1, v___x_3334_);
v___x_3336_ = l_Lean_MessageData_note(v___x_3335_);
v___x_3337_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3337_, 0, v_msg_3292_);
lean_ctor_set(v___x_3337_, 1, v___x_3336_);
if (v_isShared_3322_ == 0)
{
lean_ctor_set_tag(v___x_3321_, 0);
lean_ctor_set(v___x_3321_, 0, v___x_3337_);
v___x_3339_ = v___x_3321_;
goto v_reusejp_3338_;
}
else
{
lean_object* v_reuseFailAlloc_3340_; 
v_reuseFailAlloc_3340_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3340_, 0, v___x_3337_);
v___x_3339_ = v_reuseFailAlloc_3340_;
goto v_reusejp_3338_;
}
v_reusejp_3338_:
{
return v___x_3339_;
}
}
}
}
else
{
lean_object* v___x_3312_; lean_object* v___x_3313_; lean_object* v___x_3314_; lean_object* v___x_3315_; lean_object* v___x_3316_; lean_object* v___x_3317_; lean_object* v___x_3318_; 
lean_dec_ref(v_env_3298_);
lean_dec(v_declHint_3293_);
v___x_3312_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__1);
v___x_3313_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3313_, 0, v___x_3312_);
lean_ctor_set(v___x_3313_, 1, v_c_3310_);
v___x_3314_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__3);
v___x_3315_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3315_, 0, v___x_3313_);
lean_ctor_set(v___x_3315_, 1, v___x_3314_);
v___x_3316_ = l_Lean_MessageData_note(v___x_3315_);
v___x_3317_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3317_, 0, v_msg_3292_);
lean_ctor_set(v___x_3317_, 1, v___x_3316_);
v___x_3318_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3318_, 0, v___x_3317_);
return v___x_3318_;
}
}
}
}
else
{
lean_object* v___x_3373_; 
lean_dec_ref(v_env_3298_);
lean_dec(v_declHint_3293_);
v___x_3373_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3373_, 0, v_msg_3292_);
return v___x_3373_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___boxed(lean_object* v_msg_3374_, lean_object* v_declHint_3375_, lean_object* v___y_3376_, lean_object* v___y_3377_){
_start:
{
lean_object* v_res_3378_; 
v_res_3378_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg(v_msg_3374_, v_declHint_3375_, v___y_3376_);
lean_dec(v___y_3376_);
return v_res_3378_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14(lean_object* v_msg_3379_, lean_object* v_declHint_3380_, lean_object* v___y_3381_, lean_object* v___y_3382_){
_start:
{
lean_object* v___x_3384_; lean_object* v_a_3385_; lean_object* v___x_3387_; uint8_t v_isShared_3388_; uint8_t v_isSharedCheck_3394_; 
v___x_3384_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg(v_msg_3379_, v_declHint_3380_, v___y_3382_);
v_a_3385_ = lean_ctor_get(v___x_3384_, 0);
v_isSharedCheck_3394_ = !lean_is_exclusive(v___x_3384_);
if (v_isSharedCheck_3394_ == 0)
{
v___x_3387_ = v___x_3384_;
v_isShared_3388_ = v_isSharedCheck_3394_;
goto v_resetjp_3386_;
}
else
{
lean_inc(v_a_3385_);
lean_dec(v___x_3384_);
v___x_3387_ = lean_box(0);
v_isShared_3388_ = v_isSharedCheck_3394_;
goto v_resetjp_3386_;
}
v_resetjp_3386_:
{
lean_object* v___x_3389_; lean_object* v___x_3390_; lean_object* v___x_3392_; 
v___x_3389_ = l_Lean_unknownIdentifierMessageTag;
v___x_3390_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_3390_, 0, v___x_3389_);
lean_ctor_set(v___x_3390_, 1, v_a_3385_);
if (v_isShared_3388_ == 0)
{
lean_ctor_set(v___x_3387_, 0, v___x_3390_);
v___x_3392_ = v___x_3387_;
goto v_reusejp_3391_;
}
else
{
lean_object* v_reuseFailAlloc_3393_; 
v_reuseFailAlloc_3393_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3393_, 0, v___x_3390_);
v___x_3392_ = v_reuseFailAlloc_3393_;
goto v_reusejp_3391_;
}
v_reusejp_3391_:
{
return v___x_3392_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14___boxed(lean_object* v_msg_3395_, lean_object* v_declHint_3396_, lean_object* v___y_3397_, lean_object* v___y_3398_, lean_object* v___y_3399_){
_start:
{
lean_object* v_res_3400_; 
v_res_3400_ = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14(v_msg_3395_, v_declHint_3396_, v___y_3397_, v___y_3398_);
lean_dec(v___y_3398_);
lean_dec_ref(v___y_3397_);
return v_res_3400_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13___redArg(lean_object* v_ref_3401_, lean_object* v_msg_3402_, lean_object* v_declHint_3403_, lean_object* v___y_3404_, lean_object* v___y_3405_){
_start:
{
lean_object* v___x_3407_; lean_object* v_a_3408_; lean_object* v___x_3409_; 
v___x_3407_ = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14(v_msg_3402_, v_declHint_3403_, v___y_3404_, v___y_3405_);
v_a_3408_ = lean_ctor_get(v___x_3407_, 0);
lean_inc(v_a_3408_);
lean_dec_ref(v___x_3407_);
v___x_3409_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15___redArg(v_ref_3401_, v_a_3408_, v___y_3404_, v___y_3405_);
return v___x_3409_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13___redArg___boxed(lean_object* v_ref_3410_, lean_object* v_msg_3411_, lean_object* v_declHint_3412_, lean_object* v___y_3413_, lean_object* v___y_3414_, lean_object* v___y_3415_){
_start:
{
lean_object* v_res_3416_; 
v_res_3416_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13___redArg(v_ref_3410_, v_msg_3411_, v_declHint_3412_, v___y_3413_, v___y_3414_);
lean_dec(v___y_3414_);
lean_dec_ref(v___y_3413_);
lean_dec(v_ref_3410_);
return v_res_3416_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg___closed__1(void){
_start:
{
lean_object* v___x_3418_; lean_object* v___x_3419_; 
v___x_3418_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg___closed__0));
v___x_3419_ = l_Lean_stringToMessageData(v___x_3418_);
return v___x_3419_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg___closed__2(void){
_start:
{
lean_object* v___x_3420_; lean_object* v___x_3421_; 
v___x_3420_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_describeSite___closed__1));
v___x_3421_ = l_Lean_stringToMessageData(v___x_3420_);
return v___x_3421_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg(lean_object* v_ref_3422_, lean_object* v_constName_3423_, lean_object* v___y_3424_, lean_object* v___y_3425_){
_start:
{
lean_object* v___x_3427_; uint8_t v___x_3428_; lean_object* v___x_3429_; lean_object* v___x_3430_; lean_object* v___x_3431_; lean_object* v___x_3432_; lean_object* v___x_3433_; 
v___x_3427_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg___closed__1);
v___x_3428_ = 0;
lean_inc(v_constName_3423_);
v___x_3429_ = l_Lean_MessageData_ofConstName(v_constName_3423_, v___x_3428_);
v___x_3430_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3430_, 0, v___x_3427_);
lean_ctor_set(v___x_3430_, 1, v___x_3429_);
v___x_3431_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg___closed__2, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg___closed__2_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg___closed__2);
v___x_3432_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3432_, 0, v___x_3430_);
lean_ctor_set(v___x_3432_, 1, v___x_3431_);
v___x_3433_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13___redArg(v_ref_3422_, v___x_3432_, v_constName_3423_, v___y_3424_, v___y_3425_);
return v___x_3433_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg___boxed(lean_object* v_ref_3434_, lean_object* v_constName_3435_, lean_object* v___y_3436_, lean_object* v___y_3437_, lean_object* v___y_3438_){
_start:
{
lean_object* v_res_3439_; 
v_res_3439_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg(v_ref_3434_, v_constName_3435_, v___y_3436_, v___y_3437_);
lean_dec(v___y_3437_);
lean_dec_ref(v___y_3436_);
lean_dec(v_ref_3434_);
return v_res_3439_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1___redArg(lean_object* v_constName_3440_, lean_object* v___y_3441_, lean_object* v___y_3442_){
_start:
{
lean_object* v_ref_3444_; lean_object* v___x_3445_; 
v_ref_3444_ = lean_ctor_get(v___y_3441_, 2);
v___x_3445_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg(v_ref_3444_, v_constName_3440_, v___y_3441_, v___y_3442_);
return v___x_3445_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_constName_3446_, lean_object* v___y_3447_, lean_object* v___y_3448_, lean_object* v___y_3449_){
_start:
{
lean_object* v_res_3450_; 
v_res_3450_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1___redArg(v_constName_3446_, v___y_3447_, v___y_3448_);
lean_dec(v___y_3448_);
lean_dec_ref(v___y_3447_);
return v_res_3450_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0(lean_object* v_constName_3451_, lean_object* v___y_3452_, lean_object* v___y_3453_){
_start:
{
lean_object* v___x_3455_; lean_object* v_env_3456_; uint8_t v___x_3457_; lean_object* v___x_3458_; 
v___x_3455_ = lean_st_ref_get(v___y_3453_);
v_env_3456_ = lean_ctor_get(v___x_3455_, 0);
lean_inc_ref(v_env_3456_);
lean_dec(v___x_3455_);
v___x_3457_ = 0;
v___x_3458_ = l_Lean_Environment_find_x3f(v_env_3456_, v_constName_3451_, v___x_3457_);
lean_dec_ref(v_env_3456_);
if (!lean_is_scalar(v___x_3458_))
{
lean_object* v_val_3460_; lean_object* v___x_3462_; uint8_t v_isShared_3463_; uint8_t v_isSharedCheck_3467_; 
lean_dec(v_constName_3451_);
v_val_3460_ = lean_ctor_get(v___x_3458_, 0);
v_isSharedCheck_3467_ = !lean_is_exclusive(v___x_3458_);
if (v_isSharedCheck_3467_ == 0)
{
v___x_3462_ = v___x_3458_;
v_isShared_3463_ = v_isSharedCheck_3467_;
goto v_resetjp_3461_;
}
else
{
lean_inc(v_val_3460_);
lean_dec(v___x_3458_);
v___x_3462_ = lean_box(0);
v_isShared_3463_ = v_isSharedCheck_3467_;
goto v_resetjp_3461_;
}
v_resetjp_3461_:
{
lean_object* v___x_3465_; 
if (v_isShared_3463_ == 0)
{
lean_ctor_set_tag(v___x_3462_, 0);
v___x_3465_ = v___x_3462_;
goto v_reusejp_3464_;
}
else
{
lean_object* v_reuseFailAlloc_3466_; 
v_reuseFailAlloc_3466_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3466_, 0, v_val_3460_);
v___x_3465_ = v_reuseFailAlloc_3466_;
goto v_reusejp_3464_;
}
v_reusejp_3464_:
{
return v___x_3465_;
}
}
}
else
{
lean_object* v___x_3459_; 
v___x_3459_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1___redArg(v_constName_3451_, v___y_3452_, v___y_3453_);
return v___x_3459_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0___boxed(lean_object* v_constName_3468_, lean_object* v___y_3469_, lean_object* v___y_3470_, lean_object* v___y_3471_){
_start:
{
lean_object* v_res_3472_; 
v_res_3472_ = l_Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0(v_constName_3468_, v___y_3469_, v___y_3470_);
lean_dec(v___y_3470_);
lean_dec_ref(v___y_3469_);
return v_res_3472_;
}
}
LEAN_EXPORT lean_object* l_Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0(lean_object* v_declName_3473_, lean_object* v___y_3474_, lean_object* v___y_3475_){
_start:
{
lean_object* v___x_3477_; lean_object* v___x_3478_; 
v___x_3477_ = lean_box(0);
lean_inc(v_declName_3473_);
v___x_3478_ = l_Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0(v_declName_3473_, v___y_3474_, v___y_3475_);
if (lean_ptr_tag(v___x_3478_) == 0)
{
lean_object* v___x_3480_; uint8_t v_isShared_3481_; uint8_t v_isSharedCheck_3504_; 
v_isSharedCheck_3504_ = !lean_is_exclusive(v___x_3478_);
if (v_isSharedCheck_3504_ == 0)
{
lean_object* v_unused_3505_; 
v_unused_3505_ = lean_ctor_get(v___x_3478_, 0);
lean_dec(v_unused_3505_);
v___x_3480_ = v___x_3478_;
v_isShared_3481_ = v_isSharedCheck_3504_;
goto v_resetjp_3479_;
}
else
{
lean_dec(v___x_3478_);
v___x_3480_ = lean_box(0);
v_isShared_3481_ = v_isSharedCheck_3504_;
goto v_resetjp_3479_;
}
v_resetjp_3479_:
{
lean_object* v___x_3482_; lean_object* v_env_3483_; lean_object* v___x_3484_; 
v___x_3482_ = lean_st_ref_get(v___y_3475_);
v_env_3483_ = lean_ctor_get(v___x_3482_, 0);
lean_inc_ref(v_env_3483_);
lean_dec(v___x_3482_);
v___x_3484_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_3483_, v_declName_3473_);
lean_dec(v_declName_3473_);
lean_dec_ref(v_env_3483_);
if (!lean_is_scalar(v___x_3484_))
{
lean_object* v_val_3489_; lean_object* v___x_3491_; uint8_t v_isShared_3492_; uint8_t v_isSharedCheck_3503_; 
v_val_3489_ = lean_ctor_get(v___x_3484_, 0);
v_isSharedCheck_3503_ = !lean_is_exclusive(v___x_3484_);
if (v_isSharedCheck_3503_ == 0)
{
v___x_3491_ = v___x_3484_;
v_isShared_3492_ = v_isSharedCheck_3503_;
goto v_resetjp_3490_;
}
else
{
lean_inc(v_val_3489_);
lean_dec(v___x_3484_);
v___x_3491_ = lean_box(0);
v_isShared_3492_ = v_isSharedCheck_3503_;
goto v_resetjp_3490_;
}
v_resetjp_3490_:
{
lean_object* v___x_3493_; lean_object* v_env_3494_; lean_object* v___x_3495_; lean_object* v___x_3496_; lean_object* v___x_3498_; 
v___x_3493_ = lean_st_ref_get(v___y_3475_);
v_env_3494_ = lean_ctor_get(v___x_3493_, 0);
lean_inc_ref(v_env_3494_);
lean_dec(v___x_3493_);
v___x_3495_ = l_Lean_Environment_allImportedModuleNames(v_env_3494_);
lean_dec_ref(v_env_3494_);
v___x_3496_ = lean_array_get(v___x_3477_, v___x_3495_, v_val_3489_);
lean_dec(v_val_3489_);
lean_dec_ref(v___x_3495_);
if (v_isShared_3492_ == 0)
{
lean_ctor_set(v___x_3491_, 0, v___x_3496_);
v___x_3498_ = v___x_3491_;
goto v_reusejp_3497_;
}
else
{
lean_object* v_reuseFailAlloc_3502_; 
v_reuseFailAlloc_3502_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3502_, 0, v___x_3496_);
v___x_3498_ = v_reuseFailAlloc_3502_;
goto v_reusejp_3497_;
}
v_reusejp_3497_:
{
lean_object* v___x_3500_; 
if (v_isShared_3481_ == 0)
{
lean_ctor_set(v___x_3480_, 0, v___x_3498_);
v___x_3500_ = v___x_3480_;
goto v_reusejp_3499_;
}
else
{
lean_object* v_reuseFailAlloc_3501_; 
v_reuseFailAlloc_3501_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3501_, 0, v___x_3498_);
v___x_3500_ = v_reuseFailAlloc_3501_;
goto v_reusejp_3499_;
}
v_reusejp_3499_:
{
return v___x_3500_;
}
}
}
}
else
{
lean_object* v___x_3485_; lean_object* v___x_3487_; 
v___x_3485_ = lean_box(0);
if (v_isShared_3481_ == 0)
{
lean_ctor_set(v___x_3480_, 0, v___x_3485_);
v___x_3487_ = v___x_3480_;
goto v_reusejp_3486_;
}
else
{
lean_object* v_reuseFailAlloc_3488_; 
v_reuseFailAlloc_3488_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3488_, 0, v___x_3485_);
v___x_3487_ = v_reuseFailAlloc_3488_;
goto v_reusejp_3486_;
}
v_reusejp_3486_:
{
return v___x_3487_;
}
}
}
}
else
{
lean_object* v_a_3506_; lean_object* v___x_3508_; uint8_t v_isShared_3509_; uint8_t v_isSharedCheck_3513_; 
lean_dec(v_declName_3473_);
v_a_3506_ = lean_ctor_get(v___x_3478_, 0);
v_isSharedCheck_3513_ = !lean_is_exclusive(v___x_3478_);
if (v_isSharedCheck_3513_ == 0)
{
v___x_3508_ = v___x_3478_;
v_isShared_3509_ = v_isSharedCheck_3513_;
goto v_resetjp_3507_;
}
else
{
lean_inc(v_a_3506_);
lean_dec(v___x_3478_);
v___x_3508_ = lean_box(0);
v_isShared_3509_ = v_isSharedCheck_3513_;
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
lean_object* v_reuseFailAlloc_3512_; 
v_reuseFailAlloc_3512_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3512_, 0, v_a_3506_);
v___x_3511_ = v_reuseFailAlloc_3512_;
goto v_reusejp_3510_;
}
v_reusejp_3510_:
{
return v___x_3511_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0___boxed(lean_object* v_declName_3514_, lean_object* v___y_3515_, lean_object* v___y_3516_, lean_object* v___y_3517_){
_start:
{
lean_object* v_res_3518_; 
v_res_3518_ = l_Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0(v_declName_3514_, v___y_3515_, v___y_3516_);
lean_dec(v___y_3516_);
lean_dec_ref(v___y_3515_);
return v_res_3518_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__1(lean_object* v_fst_3520_, lean_object* v_sp_3521_, lean_object* v___x_3522_, lean_object* v_as_3523_, size_t v_sz_3524_, size_t v_i_3525_, lean_object* v_b_3526_, lean_object* v___y_3527_, lean_object* v___y_3528_){
_start:
{
lean_object* v_a_3531_; uint8_t v___x_3535_; 
v___x_3535_ = lean_usize_dec_lt(v_i_3525_, v_sz_3524_);
if (v___x_3535_ == 0)
{
lean_object* v___x_3536_; 
lean_dec(v___x_3522_);
lean_dec(v_sp_3521_);
lean_dec_ref(v_fst_3520_);
v___x_3536_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3536_, 0, v_b_3526_);
return v___x_3536_;
}
else
{
lean_object* v_a_3537_; lean_object* v_fst_3538_; lean_object* v___x_3540_; uint8_t v_isShared_3541_; uint8_t v_isSharedCheck_3666_; 
v_a_3537_ = lean_array_uget(v_as_3523_, v_i_3525_);
v_fst_3538_ = lean_ctor_get(v_a_3537_, 0);
v_isSharedCheck_3666_ = !lean_is_exclusive(v_a_3537_);
if (v_isSharedCheck_3666_ == 0)
{
lean_object* v_unused_3667_; 
v_unused_3667_ = lean_ctor_get(v_a_3537_, 1);
lean_dec(v_unused_3667_);
v___x_3540_ = v_a_3537_;
v_isShared_3541_ = v_isSharedCheck_3666_;
goto v_resetjp_3539_;
}
else
{
lean_inc(v_fst_3538_);
lean_dec(v_a_3537_);
v___x_3540_ = lean_box(0);
v_isShared_3541_ = v_isSharedCheck_3666_;
goto v_resetjp_3539_;
}
v_resetjp_3539_:
{
lean_object* v_fst_3542_; lean_object* v_snd_3543_; lean_object* v___x_3545_; uint8_t v_isShared_3546_; uint8_t v_isSharedCheck_3665_; 
v_fst_3542_ = lean_ctor_get(v_b_3526_, 0);
v_snd_3543_ = lean_ctor_get(v_b_3526_, 1);
v_isSharedCheck_3665_ = !lean_is_exclusive(v_b_3526_);
if (v_isSharedCheck_3665_ == 0)
{
v___x_3545_ = v_b_3526_;
v_isShared_3546_ = v_isSharedCheck_3665_;
goto v_resetjp_3544_;
}
else
{
lean_inc(v_snd_3543_);
lean_inc(v_fst_3542_);
lean_dec(v_b_3526_);
v___x_3545_ = lean_box(0);
v_isShared_3546_ = v_isSharedCheck_3665_;
goto v_resetjp_3544_;
}
v_resetjp_3544_:
{
lean_object* v___x_3547_; 
lean_inc(v_fst_3538_);
v___x_3547_ = l_Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0(v_fst_3538_, v___y_3527_, v___y_3528_);
if (lean_ptr_tag(v___x_3547_) == 0)
{
lean_object* v_a_3548_; 
v_a_3548_ = lean_ctor_get(v___x_3547_, 0);
lean_inc(v_a_3548_);
lean_dec_ref_known(v___x_3547_, 1);
if (!lean_is_scalar(v_a_3548_))
{
lean_object* v_val_3579_; lean_object* v___x_3581_; uint8_t v_isShared_3582_; uint8_t v_isSharedCheck_3656_; 
v_val_3579_ = lean_ctor_get(v_a_3548_, 0);
v_isSharedCheck_3656_ = !lean_is_exclusive(v_a_3548_);
if (v_isSharedCheck_3656_ == 0)
{
v___x_3581_ = v_a_3548_;
v_isShared_3582_ = v_isSharedCheck_3656_;
goto v_resetjp_3580_;
}
else
{
lean_inc(v_val_3579_);
lean_dec(v_a_3548_);
v___x_3581_ = lean_box(0);
v_isShared_3582_ = v_isSharedCheck_3656_;
goto v_resetjp_3580_;
}
v_resetjp_3580_:
{
lean_object* v___x_3583_; 
v___x_3583_ = l_Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0(v_fst_3538_, v___y_3527_, v___y_3528_);
if (lean_ptr_tag(v___x_3583_) == 0)
{
lean_object* v_a_3584_; lean_object* v___y_3586_; 
v_a_3584_ = lean_ctor_get(v___x_3583_, 0);
lean_inc(v_a_3584_);
lean_dec_ref_known(v___x_3583_, 1);
if (!lean_is_scalar(v_a_3584_))
{
lean_object* v_val_3647_; 
v_val_3647_ = lean_ctor_get(v_a_3584_, 0);
lean_inc(v_val_3647_);
lean_dec_ref_known(v_a_3584_, 1);
v___y_3586_ = v_val_3647_;
goto v___jp_3585_;
}
else
{
lean_inc(v___x_3522_);
v___y_3586_ = v___x_3522_;
goto v___jp_3585_;
}
v___jp_3585_:
{
lean_object* v_ref_3587_; lean_object* v___x_3588_; lean_object* v___x_3589_; 
v_ref_3587_ = lean_ctor_get(v___y_3527_, 2);
v___x_3588_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__4));
lean_inc(v___y_3586_);
lean_inc(v_sp_3521_);
v___x_3589_ = l_Lean_SearchPath_findWithExt(v_sp_3521_, v___x_3588_, v___y_3586_);
if (lean_ptr_tag(v___x_3589_) == 0)
{
lean_object* v_a_3590_; 
v_a_3590_ = lean_ctor_get(v___x_3589_, 0);
lean_inc(v_a_3590_);
lean_dec_ref_known(v___x_3589_, 1);
if (!lean_is_scalar(v_a_3590_))
{
lean_object* v_range_3622_; lean_object* v_val_3623_; lean_object* v_pos_3624_; lean_object* v_optName_3625_; lean_object* v___x_3626_; lean_object* v___x_3627_; lean_object* v___x_3629_; 
lean_dec(v___y_3586_);
lean_del_object(v___x_3581_);
lean_del_object(v___x_3540_);
v_range_3622_ = lean_ctor_get(v_val_3579_, 0);
lean_inc_ref(v_range_3622_);
lean_dec(v_val_3579_);
v_val_3623_ = lean_ctor_get(v_a_3590_, 0);
lean_inc(v_val_3623_);
lean_dec_ref_known(v_a_3590_, 1);
v_pos_3624_ = lean_ctor_get(v_range_3622_, 0);
lean_inc_ref(v_pos_3624_);
lean_dec_ref(v_range_3622_);
v_optName_3625_ = lean_ctor_get(v_fst_3520_, 1);
lean_inc(v_optName_3625_);
v___x_3626_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3626_, 0, v_val_3623_);
lean_ctor_set(v___x_3626_, 1, v_pos_3624_);
lean_ctor_set(v___x_3626_, 2, v_optName_3625_);
v___x_3627_ = lean_array_push(v_fst_3542_, v___x_3626_);
if (v_isShared_3546_ == 0)
{
lean_ctor_set(v___x_3545_, 0, v___x_3627_);
v___x_3629_ = v___x_3545_;
goto v_reusejp_3628_;
}
else
{
lean_object* v_reuseFailAlloc_3630_; 
v_reuseFailAlloc_3630_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3630_, 0, v___x_3627_);
lean_ctor_set(v_reuseFailAlloc_3630_, 1, v_snd_3543_);
v___x_3629_ = v_reuseFailAlloc_3630_;
goto v_reusejp_3628_;
}
v_reusejp_3628_:
{
v_a_3531_ = v___x_3629_;
goto v___jp_3530_;
}
}
else
{
lean_object* v_optName_3591_; lean_object* v___x_3592_; lean_object* v___x_3593_; lean_object* v___x_3594_; lean_object* v___x_3595_; lean_object* v___x_3596_; lean_object* v___x_3597_; lean_object* v___x_3598_; lean_object* v___x_3599_; lean_object* v___x_3600_; lean_object* v___x_3601_; 
lean_dec(v_val_3579_);
lean_dec(v_snd_3543_);
v_optName_3591_ = lean_ctor_get(v_fst_3520_, 1);
v___x_3592_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__5));
v___x_3593_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___y_3586_, v___x_3535_);
v___x_3594_ = lean_string_append(v___x_3592_, v___x_3593_);
lean_dec_ref(v___x_3593_);
v___x_3595_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__6));
v___x_3596_ = lean_string_append(v___x_3594_, v___x_3595_);
lean_inc(v_optName_3591_);
v___x_3597_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_optName_3591_, v___x_3535_);
v___x_3598_ = lean_string_append(v___x_3596_, v___x_3597_);
lean_dec_ref(v___x_3597_);
v___x_3599_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__3));
v___x_3600_ = lean_string_append(v___x_3598_, v___x_3599_);
v___x_3601_ = l_IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17(v___x_3600_);
if (lean_ptr_tag(v___x_3601_) == 0)
{
lean_object* v___x_3602_; lean_object* v___x_3604_; 
lean_dec_ref_known(v___x_3601_, 1);
lean_del_object(v___x_3581_);
lean_del_object(v___x_3540_);
v___x_3602_ = lean_box(v___x_3535_);
if (v_isShared_3546_ == 0)
{
lean_ctor_set(v___x_3545_, 1, v___x_3602_);
v___x_3604_ = v___x_3545_;
goto v_reusejp_3603_;
}
else
{
lean_object* v_reuseFailAlloc_3605_; 
v_reuseFailAlloc_3605_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3605_, 0, v_fst_3542_);
lean_ctor_set(v_reuseFailAlloc_3605_, 1, v___x_3602_);
v___x_3604_ = v_reuseFailAlloc_3605_;
goto v_reusejp_3603_;
}
v_reusejp_3603_:
{
v_a_3531_ = v___x_3604_;
goto v___jp_3530_;
}
}
else
{
lean_object* v_a_3606_; lean_object* v___x_3608_; uint8_t v_isShared_3609_; uint8_t v_isSharedCheck_3621_; 
lean_del_object(v___x_3545_);
lean_dec(v_fst_3542_);
lean_dec(v___x_3522_);
lean_dec(v_sp_3521_);
lean_dec_ref(v_fst_3520_);
v_a_3606_ = lean_ctor_get(v___x_3601_, 0);
v_isSharedCheck_3621_ = !lean_is_exclusive(v___x_3601_);
if (v_isSharedCheck_3621_ == 0)
{
v___x_3608_ = v___x_3601_;
v_isShared_3609_ = v_isSharedCheck_3621_;
goto v_resetjp_3607_;
}
else
{
lean_inc(v_a_3606_);
lean_dec(v___x_3601_);
v___x_3608_ = lean_box(0);
v_isShared_3609_ = v_isSharedCheck_3621_;
goto v_resetjp_3607_;
}
v_resetjp_3607_:
{
lean_object* v___x_3610_; lean_object* v___x_3612_; 
v___x_3610_ = lean_io_error_to_string(v_a_3606_);
if (v_isShared_3582_ == 0)
{
lean_ctor_set_tag(v___x_3581_, 3);
lean_ctor_set(v___x_3581_, 0, v___x_3610_);
v___x_3612_ = v___x_3581_;
goto v_reusejp_3611_;
}
else
{
lean_object* v_reuseFailAlloc_3620_; 
v_reuseFailAlloc_3620_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3620_, 0, v___x_3610_);
v___x_3612_ = v_reuseFailAlloc_3620_;
goto v_reusejp_3611_;
}
v_reusejp_3611_:
{
lean_object* v___x_3613_; lean_object* v___x_3615_; 
v___x_3613_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3613_, 0, v___x_3612_);
lean_inc(v_ref_3587_);
if (v_isShared_3541_ == 0)
{
lean_ctor_set(v___x_3540_, 1, v___x_3613_);
lean_ctor_set(v___x_3540_, 0, v_ref_3587_);
v___x_3615_ = v___x_3540_;
goto v_reusejp_3614_;
}
else
{
lean_object* v_reuseFailAlloc_3619_; 
v_reuseFailAlloc_3619_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3619_, 0, v_ref_3587_);
lean_ctor_set(v_reuseFailAlloc_3619_, 1, v___x_3613_);
v___x_3615_ = v_reuseFailAlloc_3619_;
goto v_reusejp_3614_;
}
v_reusejp_3614_:
{
lean_object* v___x_3617_; 
if (v_isShared_3609_ == 0)
{
lean_ctor_set(v___x_3608_, 0, v___x_3615_);
v___x_3617_ = v___x_3608_;
goto v_reusejp_3616_;
}
else
{
lean_object* v_reuseFailAlloc_3618_; 
v_reuseFailAlloc_3618_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3618_, 0, v___x_3615_);
v___x_3617_ = v_reuseFailAlloc_3618_;
goto v_reusejp_3616_;
}
v_reusejp_3616_:
{
return v___x_3617_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_3631_; lean_object* v___x_3633_; uint8_t v_isShared_3634_; uint8_t v_isSharedCheck_3646_; 
lean_dec(v___y_3586_);
lean_dec(v_val_3579_);
lean_del_object(v___x_3545_);
lean_dec(v_snd_3543_);
lean_dec(v_fst_3542_);
lean_dec(v___x_3522_);
lean_dec(v_sp_3521_);
lean_dec_ref(v_fst_3520_);
v_a_3631_ = lean_ctor_get(v___x_3589_, 0);
v_isSharedCheck_3646_ = !lean_is_exclusive(v___x_3589_);
if (v_isSharedCheck_3646_ == 0)
{
v___x_3633_ = v___x_3589_;
v_isShared_3634_ = v_isSharedCheck_3646_;
goto v_resetjp_3632_;
}
else
{
lean_inc(v_a_3631_);
lean_dec(v___x_3589_);
v___x_3633_ = lean_box(0);
v_isShared_3634_ = v_isSharedCheck_3646_;
goto v_resetjp_3632_;
}
v_resetjp_3632_:
{
lean_object* v___x_3635_; lean_object* v___x_3637_; 
v___x_3635_ = lean_io_error_to_string(v_a_3631_);
if (v_isShared_3582_ == 0)
{
lean_ctor_set_tag(v___x_3581_, 3);
lean_ctor_set(v___x_3581_, 0, v___x_3635_);
v___x_3637_ = v___x_3581_;
goto v_reusejp_3636_;
}
else
{
lean_object* v_reuseFailAlloc_3645_; 
v_reuseFailAlloc_3645_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3645_, 0, v___x_3635_);
v___x_3637_ = v_reuseFailAlloc_3645_;
goto v_reusejp_3636_;
}
v_reusejp_3636_:
{
lean_object* v___x_3638_; lean_object* v___x_3640_; 
v___x_3638_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3638_, 0, v___x_3637_);
lean_inc(v_ref_3587_);
if (v_isShared_3541_ == 0)
{
lean_ctor_set(v___x_3540_, 1, v___x_3638_);
lean_ctor_set(v___x_3540_, 0, v_ref_3587_);
v___x_3640_ = v___x_3540_;
goto v_reusejp_3639_;
}
else
{
lean_object* v_reuseFailAlloc_3644_; 
v_reuseFailAlloc_3644_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3644_, 0, v_ref_3587_);
lean_ctor_set(v_reuseFailAlloc_3644_, 1, v___x_3638_);
v___x_3640_ = v_reuseFailAlloc_3644_;
goto v_reusejp_3639_;
}
v_reusejp_3639_:
{
lean_object* v___x_3642_; 
if (v_isShared_3634_ == 0)
{
lean_ctor_set(v___x_3633_, 0, v___x_3640_);
v___x_3642_ = v___x_3633_;
goto v_reusejp_3641_;
}
else
{
lean_object* v_reuseFailAlloc_3643_; 
v_reuseFailAlloc_3643_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3643_, 0, v___x_3640_);
v___x_3642_ = v_reuseFailAlloc_3643_;
goto v_reusejp_3641_;
}
v_reusejp_3641_:
{
return v___x_3642_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_3648_; lean_object* v___x_3650_; uint8_t v_isShared_3651_; uint8_t v_isSharedCheck_3655_; 
lean_del_object(v___x_3581_);
lean_dec(v_val_3579_);
lean_del_object(v___x_3545_);
lean_dec(v_snd_3543_);
lean_dec(v_fst_3542_);
lean_del_object(v___x_3540_);
lean_dec(v___x_3522_);
lean_dec(v_sp_3521_);
lean_dec_ref(v_fst_3520_);
v_a_3648_ = lean_ctor_get(v___x_3583_, 0);
v_isSharedCheck_3655_ = !lean_is_exclusive(v___x_3583_);
if (v_isSharedCheck_3655_ == 0)
{
v___x_3650_ = v___x_3583_;
v_isShared_3651_ = v_isSharedCheck_3655_;
goto v_resetjp_3649_;
}
else
{
lean_inc(v_a_3648_);
lean_dec(v___x_3583_);
v___x_3650_ = lean_box(0);
v_isShared_3651_ = v_isSharedCheck_3655_;
goto v_resetjp_3649_;
}
v_resetjp_3649_:
{
lean_object* v___x_3653_; 
if (v_isShared_3651_ == 0)
{
v___x_3653_ = v___x_3650_;
goto v_reusejp_3652_;
}
else
{
lean_object* v_reuseFailAlloc_3654_; 
v_reuseFailAlloc_3654_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3654_, 0, v_a_3648_);
v___x_3653_ = v_reuseFailAlloc_3654_;
goto v_reusejp_3652_;
}
v_reusejp_3652_:
{
return v___x_3653_;
}
}
}
}
}
else
{
lean_object* v_optName_3549_; lean_object* v_ref_3550_; lean_object* v___x_3551_; lean_object* v___x_3552_; lean_object* v___x_3553_; lean_object* v___x_3554_; lean_object* v___x_3555_; lean_object* v___x_3556_; lean_object* v___x_3557_; lean_object* v___x_3558_; lean_object* v___x_3559_; lean_object* v___x_3560_; 
lean_dec(v_snd_3543_);
v_optName_3549_ = lean_ctor_get(v_fst_3520_, 1);
v_ref_3550_ = lean_ctor_get(v___y_3527_, 2);
v___x_3551_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_fst_3538_, v___x_3535_);
v___x_3552_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__1___closed__0));
v___x_3553_ = lean_string_append(v___x_3552_, v___x_3551_);
lean_dec_ref(v___x_3551_);
v___x_3554_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__2));
v___x_3555_ = lean_string_append(v___x_3553_, v___x_3554_);
lean_inc(v_optName_3549_);
v___x_3556_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_optName_3549_, v___x_3535_);
v___x_3557_ = lean_string_append(v___x_3555_, v___x_3556_);
lean_dec_ref(v___x_3556_);
v___x_3558_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__3));
v___x_3559_ = lean_string_append(v___x_3557_, v___x_3558_);
v___x_3560_ = l_IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17(v___x_3559_);
if (lean_ptr_tag(v___x_3560_) == 0)
{
lean_object* v___x_3561_; lean_object* v___x_3563_; 
lean_dec_ref_known(v___x_3560_, 1);
lean_del_object(v___x_3540_);
v___x_3561_ = lean_box(v___x_3535_);
if (v_isShared_3546_ == 0)
{
lean_ctor_set(v___x_3545_, 1, v___x_3561_);
v___x_3563_ = v___x_3545_;
goto v_reusejp_3562_;
}
else
{
lean_object* v_reuseFailAlloc_3564_; 
v_reuseFailAlloc_3564_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3564_, 0, v_fst_3542_);
lean_ctor_set(v_reuseFailAlloc_3564_, 1, v___x_3561_);
v___x_3563_ = v_reuseFailAlloc_3564_;
goto v_reusejp_3562_;
}
v_reusejp_3562_:
{
v_a_3531_ = v___x_3563_;
goto v___jp_3530_;
}
}
else
{
lean_object* v_a_3565_; lean_object* v___x_3567_; uint8_t v_isShared_3568_; uint8_t v_isSharedCheck_3578_; 
lean_del_object(v___x_3545_);
lean_dec(v_fst_3542_);
lean_dec(v___x_3522_);
lean_dec(v_sp_3521_);
lean_dec_ref(v_fst_3520_);
v_a_3565_ = lean_ctor_get(v___x_3560_, 0);
v_isSharedCheck_3578_ = !lean_is_exclusive(v___x_3560_);
if (v_isSharedCheck_3578_ == 0)
{
v___x_3567_ = v___x_3560_;
v_isShared_3568_ = v_isSharedCheck_3578_;
goto v_resetjp_3566_;
}
else
{
lean_inc(v_a_3565_);
lean_dec(v___x_3560_);
v___x_3567_ = lean_box(0);
v_isShared_3568_ = v_isSharedCheck_3578_;
goto v_resetjp_3566_;
}
v_resetjp_3566_:
{
lean_object* v___x_3569_; lean_object* v___x_3570_; lean_object* v___x_3571_; lean_object* v___x_3573_; 
v___x_3569_ = lean_io_error_to_string(v_a_3565_);
v___x_3570_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3570_, 0, v___x_3569_);
v___x_3571_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3571_, 0, v___x_3570_);
lean_inc(v_ref_3550_);
if (v_isShared_3541_ == 0)
{
lean_ctor_set(v___x_3540_, 1, v___x_3571_);
lean_ctor_set(v___x_3540_, 0, v_ref_3550_);
v___x_3573_ = v___x_3540_;
goto v_reusejp_3572_;
}
else
{
lean_object* v_reuseFailAlloc_3577_; 
v_reuseFailAlloc_3577_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3577_, 0, v_ref_3550_);
lean_ctor_set(v_reuseFailAlloc_3577_, 1, v___x_3571_);
v___x_3573_ = v_reuseFailAlloc_3577_;
goto v_reusejp_3572_;
}
v_reusejp_3572_:
{
lean_object* v___x_3575_; 
if (v_isShared_3568_ == 0)
{
lean_ctor_set(v___x_3567_, 0, v___x_3573_);
v___x_3575_ = v___x_3567_;
goto v_reusejp_3574_;
}
else
{
lean_object* v_reuseFailAlloc_3576_; 
v_reuseFailAlloc_3576_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3576_, 0, v___x_3573_);
v___x_3575_ = v_reuseFailAlloc_3576_;
goto v_reusejp_3574_;
}
v_reusejp_3574_:
{
return v___x_3575_;
}
}
}
}
}
}
else
{
lean_object* v_a_3657_; lean_object* v___x_3659_; uint8_t v_isShared_3660_; uint8_t v_isSharedCheck_3664_; 
lean_del_object(v___x_3545_);
lean_dec(v_snd_3543_);
lean_dec(v_fst_3542_);
lean_del_object(v___x_3540_);
lean_dec(v_fst_3538_);
lean_dec(v___x_3522_);
lean_dec(v_sp_3521_);
lean_dec_ref(v_fst_3520_);
v_a_3657_ = lean_ctor_get(v___x_3547_, 0);
v_isSharedCheck_3664_ = !lean_is_exclusive(v___x_3547_);
if (v_isSharedCheck_3664_ == 0)
{
v___x_3659_ = v___x_3547_;
v_isShared_3660_ = v_isSharedCheck_3664_;
goto v_resetjp_3658_;
}
else
{
lean_inc(v_a_3657_);
lean_dec(v___x_3547_);
v___x_3659_ = lean_box(0);
v_isShared_3660_ = v_isSharedCheck_3664_;
goto v_resetjp_3658_;
}
v_resetjp_3658_:
{
lean_object* v___x_3662_; 
if (v_isShared_3660_ == 0)
{
v___x_3662_ = v___x_3659_;
goto v_reusejp_3661_;
}
else
{
lean_object* v_reuseFailAlloc_3663_; 
v_reuseFailAlloc_3663_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3663_, 0, v_a_3657_);
v___x_3662_ = v_reuseFailAlloc_3663_;
goto v_reusejp_3661_;
}
v_reusejp_3661_:
{
return v___x_3662_;
}
}
}
}
}
}
v___jp_3530_:
{
size_t v___x_3532_; size_t v___x_3533_; 
v___x_3532_ = ((size_t)1ULL);
v___x_3533_ = lean_usize_add(v_i_3525_, v___x_3532_);
v_i_3525_ = v___x_3533_;
v_b_3526_ = v_a_3531_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__1___boxed(lean_object* v_fst_3668_, lean_object* v_sp_3669_, lean_object* v___x_3670_, lean_object* v_as_3671_, lean_object* v_sz_3672_, lean_object* v_i_3673_, lean_object* v_b_3674_, lean_object* v___y_3675_, lean_object* v___y_3676_, lean_object* v___y_3677_){
_start:
{
size_t v_sz_boxed_3678_; size_t v_i_boxed_3679_; lean_object* v_res_3680_; 
v_sz_boxed_3678_ = lean_unbox_usize(v_sz_3672_);
lean_dec(v_sz_3672_);
v_i_boxed_3679_ = lean_unbox_usize(v_i_3673_);
lean_dec(v_i_3673_);
v_res_3680_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__1(v_fst_3668_, v_sp_3669_, v___x_3670_, v_as_3671_, v_sz_boxed_3678_, v_i_boxed_3679_, v_b_3674_, v___y_3675_, v___y_3676_);
lean_dec(v___y_3676_);
lean_dec_ref(v___y_3675_);
lean_dec_ref(v_as_3671_);
return v_res_3680_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__2(lean_object* v_x_3681_, lean_object* v_x_3682_){
_start:
{
if (!lean_is_scalar(v_x_3682_))
{
lean_object* v_key_3683_; lean_object* v_value_3684_; lean_object* v_tail_3685_; lean_object* v___x_3686_; lean_object* v___x_3687_; 
v_key_3683_ = lean_ctor_get(v_x_3682_, 0);
v_value_3684_ = lean_ctor_get(v_x_3682_, 1);
v_tail_3685_ = lean_ctor_get(v_x_3682_, 2);
lean_inc(v_value_3684_);
lean_inc(v_key_3683_);
v___x_3686_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3686_, 0, v_key_3683_);
lean_ctor_set(v___x_3686_, 1, v_value_3684_);
v___x_3687_ = lean_array_push(v_x_3681_, v___x_3686_);
v_x_3681_ = v___x_3687_;
v_x_3682_ = v_tail_3685_;
goto _start;
}
else
{
return v_x_3681_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__2___boxed(lean_object* v_x_3689_, lean_object* v_x_3690_){
_start:
{
lean_object* v_res_3691_; 
v_res_3691_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__2(v_x_3689_, v_x_3690_);
lean_dec(v_x_3690_);
return v_res_3691_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__3(lean_object* v_as_3692_, size_t v_i_3693_, size_t v_stop_3694_, lean_object* v_b_3695_){
_start:
{
uint8_t v___x_3696_; 
v___x_3696_ = lean_usize_dec_eq(v_i_3693_, v_stop_3694_);
if (v___x_3696_ == 0)
{
lean_object* v___x_3697_; lean_object* v___x_3698_; size_t v___x_3699_; size_t v___x_3700_; 
v___x_3697_ = lean_array_uget_borrowed(v_as_3692_, v_i_3693_);
v___x_3698_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__2(v_b_3695_, v___x_3697_);
v___x_3699_ = ((size_t)1ULL);
v___x_3700_ = lean_usize_add(v_i_3693_, v___x_3699_);
v_i_3693_ = v___x_3700_;
v_b_3695_ = v___x_3698_;
goto _start;
}
else
{
return v_b_3695_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__3___boxed(lean_object* v_as_3702_, lean_object* v_i_3703_, lean_object* v_stop_3704_, lean_object* v_b_3705_){
_start:
{
size_t v_i_boxed_3706_; size_t v_stop_boxed_3707_; lean_object* v_res_3708_; 
v_i_boxed_3706_ = lean_unbox_usize(v_i_3703_);
lean_dec(v_i_3703_);
v_stop_boxed_3707_ = lean_unbox_usize(v_stop_3704_);
lean_dec(v_stop_3704_);
v_res_3708_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__3(v_as_3702_, v_i_boxed_3706_, v_stop_boxed_3707_, v_b_3705_);
lean_dec_ref(v_as_3702_);
return v_res_3708_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__4(lean_object* v_sp_3709_, lean_object* v___x_3710_, lean_object* v_as_3711_, size_t v_sz_3712_, size_t v_i_3713_, lean_object* v_b_3714_, lean_object* v___y_3715_, lean_object* v___y_3716_){
_start:
{
uint8_t v___x_3718_; 
v___x_3718_ = lean_usize_dec_lt(v_i_3713_, v_sz_3712_);
if (v___x_3718_ == 0)
{
lean_object* v___x_3719_; 
lean_dec(v___x_3710_);
lean_dec(v_sp_3709_);
v___x_3719_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3719_, 0, v_b_3714_);
return v___x_3719_;
}
else
{
lean_object* v_a_3720_; lean_object* v_fst_3721_; lean_object* v_snd_3722_; lean_object* v_fst_3723_; lean_object* v_snd_3724_; lean_object* v___x_3726_; uint8_t v_isShared_3727_; uint8_t v_isSharedCheck_3758_; 
v_a_3720_ = lean_array_uget_borrowed(v_as_3711_, v_i_3713_);
v_fst_3721_ = lean_ctor_get(v_a_3720_, 0);
v_snd_3722_ = lean_ctor_get(v_a_3720_, 1);
v_fst_3723_ = lean_ctor_get(v_b_3714_, 0);
v_snd_3724_ = lean_ctor_get(v_b_3714_, 1);
v_isSharedCheck_3758_ = !lean_is_exclusive(v_b_3714_);
if (v_isSharedCheck_3758_ == 0)
{
v___x_3726_ = v_b_3714_;
v_isShared_3727_ = v_isSharedCheck_3758_;
goto v_resetjp_3725_;
}
else
{
lean_inc(v_snd_3724_);
lean_inc(v_fst_3723_);
lean_dec(v_b_3714_);
v___x_3726_ = lean_box(0);
v_isShared_3727_ = v_isSharedCheck_3758_;
goto v_resetjp_3725_;
}
v_resetjp_3725_:
{
lean_object* v___y_3729_; lean_object* v_size_3749_; lean_object* v_buckets_3750_; lean_object* v___x_3751_; lean_object* v___x_3752_; lean_object* v___x_3753_; uint8_t v___x_3754_; 
v_size_3749_ = lean_ctor_get(v_snd_3722_, 0);
v_buckets_3750_ = lean_ctor_get(v_snd_3722_, 1);
v___x_3751_ = lean_mk_empty_array_with_capacity(v_size_3749_);
v___x_3752_ = lean_unsigned_to_nat(0u);
v___x_3753_ = lean_array_get_size(v_buckets_3750_);
v___x_3754_ = lean_nat_dec_lt(v___x_3752_, v___x_3753_);
if (v___x_3754_ == 0)
{
v___y_3729_ = v___x_3751_;
goto v___jp_3728_;
}
else
{
size_t v___x_3755_; size_t v___x_3756_; lean_object* v___x_3757_; 
v___x_3755_ = ((size_t)0ULL);
v___x_3756_ = lean_usize_of_nat(v___x_3753_);
v___x_3757_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__3(v_buckets_3750_, v___x_3755_, v___x_3756_, v___x_3751_);
v___y_3729_ = v___x_3757_;
goto v___jp_3728_;
}
v___jp_3728_:
{
lean_object* v___x_3731_; 
if (v_isShared_3727_ == 0)
{
v___x_3731_ = v___x_3726_;
goto v_reusejp_3730_;
}
else
{
lean_object* v_reuseFailAlloc_3748_; 
v_reuseFailAlloc_3748_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3748_, 0, v_fst_3723_);
lean_ctor_set(v_reuseFailAlloc_3748_, 1, v_snd_3724_);
v___x_3731_ = v_reuseFailAlloc_3748_;
goto v_reusejp_3730_;
}
v_reusejp_3730_:
{
size_t v_sz_3732_; size_t v___x_3733_; lean_object* v___x_3734_; 
v_sz_3732_ = lean_array_size(v___y_3729_);
v___x_3733_ = ((size_t)0ULL);
lean_inc(v___x_3710_);
lean_inc(v_sp_3709_);
lean_inc(v_fst_3721_);
v___x_3734_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__1(v_fst_3721_, v_sp_3709_, v___x_3710_, v___y_3729_, v_sz_3732_, v___x_3733_, v___x_3731_, v___y_3715_, v___y_3716_);
lean_dec_ref(v___y_3729_);
if (lean_ptr_tag(v___x_3734_) == 0)
{
lean_object* v_a_3735_; lean_object* v_fst_3736_; lean_object* v_snd_3737_; lean_object* v___x_3739_; uint8_t v_isShared_3740_; uint8_t v_isSharedCheck_3747_; 
v_a_3735_ = lean_ctor_get(v___x_3734_, 0);
lean_inc(v_a_3735_);
lean_dec_ref_known(v___x_3734_, 1);
v_fst_3736_ = lean_ctor_get(v_a_3735_, 0);
v_snd_3737_ = lean_ctor_get(v_a_3735_, 1);
v_isSharedCheck_3747_ = !lean_is_exclusive(v_a_3735_);
if (v_isSharedCheck_3747_ == 0)
{
v___x_3739_ = v_a_3735_;
v_isShared_3740_ = v_isSharedCheck_3747_;
goto v_resetjp_3738_;
}
else
{
lean_inc(v_snd_3737_);
lean_inc(v_fst_3736_);
lean_dec(v_a_3735_);
v___x_3739_ = lean_box(0);
v_isShared_3740_ = v_isSharedCheck_3747_;
goto v_resetjp_3738_;
}
v_resetjp_3738_:
{
lean_object* v___x_3742_; 
if (v_isShared_3740_ == 0)
{
v___x_3742_ = v___x_3739_;
goto v_reusejp_3741_;
}
else
{
lean_object* v_reuseFailAlloc_3746_; 
v_reuseFailAlloc_3746_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3746_, 0, v_fst_3736_);
lean_ctor_set(v_reuseFailAlloc_3746_, 1, v_snd_3737_);
v___x_3742_ = v_reuseFailAlloc_3746_;
goto v_reusejp_3741_;
}
v_reusejp_3741_:
{
size_t v___x_3743_; size_t v___x_3744_; 
v___x_3743_ = ((size_t)1ULL);
v___x_3744_ = lean_usize_add(v_i_3713_, v___x_3743_);
v_i_3713_ = v___x_3744_;
v_b_3714_ = v___x_3742_;
goto _start;
}
}
}
else
{
lean_dec(v___x_3710_);
lean_dec(v_sp_3709_);
return v___x_3734_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__4___boxed(lean_object* v_sp_3759_, lean_object* v___x_3760_, lean_object* v_as_3761_, lean_object* v_sz_3762_, lean_object* v_i_3763_, lean_object* v_b_3764_, lean_object* v___y_3765_, lean_object* v___y_3766_, lean_object* v___y_3767_){
_start:
{
size_t v_sz_boxed_3768_; size_t v_i_boxed_3769_; lean_object* v_res_3770_; 
v_sz_boxed_3768_ = lean_unbox_usize(v_sz_3762_);
lean_dec(v_sz_3762_);
v_i_boxed_3769_ = lean_unbox_usize(v_i_3763_);
lean_dec(v_i_3763_);
v_res_3770_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__4(v_sp_3759_, v___x_3760_, v_as_3761_, v_sz_boxed_3768_, v_i_boxed_3769_, v_b_3764_, v___y_3765_, v___y_3766_);
lean_dec(v___y_3766_);
lean_dec_ref(v___y_3765_);
lean_dec_ref(v_as_3761_);
return v_res_3770_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__10(uint8_t v___y_3771_, lean_object* v_as_3772_, size_t v_i_3773_, size_t v_stop_3774_){
_start:
{
uint8_t v___x_3775_; 
v___x_3775_ = lean_usize_dec_eq(v_i_3773_, v_stop_3774_);
if (v___x_3775_ == 0)
{
lean_object* v___x_3776_; lean_object* v_snd_3777_; lean_object* v_size_3778_; uint8_t v___x_3779_; lean_object* v___x_3780_; uint8_t v___x_3781_; 
v___x_3776_ = lean_array_uget_borrowed(v_as_3772_, v_i_3773_);
v_snd_3777_ = lean_ctor_get(v___x_3776_, 1);
v_size_3778_ = lean_ctor_get(v_snd_3777_, 0);
v___x_3779_ = 1;
v___x_3780_ = lean_unsigned_to_nat(0u);
v___x_3781_ = lean_nat_dec_eq(v_size_3778_, v___x_3780_);
if (v___x_3781_ == 0)
{
return v___x_3779_;
}
else
{
if (v___y_3771_ == 0)
{
size_t v___x_3782_; size_t v___x_3783_; 
v___x_3782_ = ((size_t)1ULL);
v___x_3783_ = lean_usize_add(v_i_3773_, v___x_3782_);
v_i_3773_ = v___x_3783_;
goto _start;
}
else
{
return v___x_3779_;
}
}
}
else
{
uint8_t v___x_3785_; 
v___x_3785_ = 0;
return v___x_3785_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__10___boxed(lean_object* v___y_3786_, lean_object* v_as_3787_, lean_object* v_i_3788_, lean_object* v_stop_3789_){
_start:
{
uint8_t v___y_15656__boxed_3790_; size_t v_i_boxed_3791_; size_t v_stop_boxed_3792_; uint8_t v_res_3793_; lean_object* v_r_3794_; 
v___y_15656__boxed_3790_ = lean_unbox(v___y_3786_);
v_i_boxed_3791_ = lean_unbox_usize(v_i_3788_);
lean_dec(v_i_3788_);
v_stop_boxed_3792_ = lean_unbox_usize(v_stop_3789_);
lean_dec(v_stop_3789_);
v_res_3793_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__10(v___y_15656__boxed_3790_, v_as_3787_, v_i_boxed_3791_, v_stop_boxed_3792_);
lean_dec_ref(v_as_3787_);
v_r_3794_ = lean_box(v_res_3793_);
return v_r_3794_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__6___redArg(lean_object* v_k_3795_, lean_object* v_v_3796_, lean_object* v_t_3797_){
_start:
{
lean_object* v___y_3799_; lean_object* v___y_3800_; lean_object* v___y_3801_; lean_object* v___y_3802_; lean_object* v___y_3803_; lean_object* v___y_3804_; lean_object* v___y_3805_; lean_object* v___y_3806_; lean_object* v___y_3807_; lean_object* v___y_3808_; 
if (!lean_is_scalar(v_t_3797_))
{
lean_object* v_size_3812_; lean_object* v_k_3813_; lean_object* v_v_3814_; lean_object* v_l_3815_; lean_object* v_r_3816_; lean_object* v___x_3818_; uint8_t v_isShared_3819_; uint8_t v_isSharedCheck_4076_; 
v_size_3812_ = lean_ctor_get(v_t_3797_, 0);
v_k_3813_ = lean_ctor_get(v_t_3797_, 1);
v_v_3814_ = lean_ctor_get(v_t_3797_, 2);
v_l_3815_ = lean_ctor_get(v_t_3797_, 3);
v_r_3816_ = lean_ctor_get(v_t_3797_, 4);
v_isSharedCheck_4076_ = !lean_is_exclusive(v_t_3797_);
if (v_isSharedCheck_4076_ == 0)
{
v___x_3818_ = v_t_3797_;
v_isShared_3819_ = v_isSharedCheck_4076_;
goto v_resetjp_3817_;
}
else
{
lean_inc(v_r_3816_);
lean_inc(v_l_3815_);
lean_inc(v_v_3814_);
lean_inc(v_k_3813_);
lean_inc(v_size_3812_);
lean_dec(v_t_3797_);
v___x_3818_ = lean_box(0);
v_isShared_3819_ = v_isSharedCheck_4076_;
goto v_resetjp_3817_;
}
v_resetjp_3817_:
{
lean_object* v___y_3821_; lean_object* v___y_3822_; lean_object* v___y_3823_; lean_object* v___y_3824_; lean_object* v___y_3825_; lean_object* v___y_3826_; lean_object* v___y_3827_; lean_object* v___y_3834_; lean_object* v___y_3835_; lean_object* v___y_3836_; lean_object* v___y_3837_; lean_object* v___y_3838_; lean_object* v___y_3839_; lean_object* v___y_3840_; lean_object* v___y_3841_; lean_object* v___y_3842_; lean_object* v___y_3843_; lean_object* v___y_3844_; lean_object* v___y_3845_; lean_object* v___y_3852_; lean_object* v___y_3853_; lean_object* v___y_3854_; lean_object* v___y_3855_; lean_object* v___y_3856_; lean_object* v___y_3857_; lean_object* v___y_3858_; lean_object* v___y_3859_; lean_object* v___y_3860_; lean_object* v___y_3861_; lean_object* v___y_3862_; lean_object* v___y_3863_; uint8_t v___y_3870_; lean_object* v_fst_4070_; lean_object* v_snd_4071_; lean_object* v_fst_4072_; lean_object* v_snd_4073_; uint8_t v___x_4074_; 
v_fst_4070_ = lean_ctor_get(v_k_3795_, 0);
v_snd_4071_ = lean_ctor_get(v_k_3795_, 1);
v_fst_4072_ = lean_ctor_get(v_k_3813_, 0);
v_snd_4073_ = lean_ctor_get(v_k_3813_, 1);
v___x_4074_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_fst_4070_, v_fst_4072_);
if (v___x_4074_ == 1)
{
uint8_t v___x_4075_; 
v___x_4075_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_snd_4071_, v_snd_4073_);
v___y_3870_ = v___x_4075_;
goto v___jp_3869_;
}
else
{
v___y_3870_ = v___x_4074_;
goto v___jp_3869_;
}
v___jp_3820_:
{
lean_object* v___x_3828_; lean_object* v___x_3830_; 
v___x_3828_ = lean_nat_add(v___y_3826_, v___y_3827_);
lean_dec(v___y_3827_);
lean_dec(v___y_3826_);
if (v_isShared_3819_ == 0)
{
lean_ctor_set(v___x_3818_, 3, v___y_3825_);
lean_ctor_set(v___x_3818_, 0, v___x_3828_);
v___x_3830_ = v___x_3818_;
goto v_reusejp_3829_;
}
else
{
lean_object* v_reuseFailAlloc_3832_; 
v_reuseFailAlloc_3832_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3832_, 0, v___x_3828_);
lean_ctor_set(v_reuseFailAlloc_3832_, 1, v_k_3813_);
lean_ctor_set(v_reuseFailAlloc_3832_, 2, v_v_3814_);
lean_ctor_set(v_reuseFailAlloc_3832_, 3, v___y_3825_);
lean_ctor_set(v_reuseFailAlloc_3832_, 4, v_r_3816_);
v___x_3830_ = v_reuseFailAlloc_3832_;
goto v_reusejp_3829_;
}
v_reusejp_3829_:
{
lean_object* v___x_3831_; 
v___x_3831_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3831_, 0, v___y_3821_);
lean_ctor_set(v___x_3831_, 1, v___y_3824_);
lean_ctor_set(v___x_3831_, 2, v___y_3823_);
lean_ctor_set(v___x_3831_, 3, v___y_3822_);
lean_ctor_set(v___x_3831_, 4, v___x_3830_);
return v___x_3831_;
}
}
v___jp_3833_:
{
lean_object* v___x_3846_; lean_object* v___x_3847_; lean_object* v___x_3848_; 
v___x_3846_ = lean_nat_add(v___y_3844_, v___y_3845_);
lean_dec(v___y_3845_);
lean_dec(v___y_3844_);
v___x_3847_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3847_, 0, v___x_3846_);
lean_ctor_set(v___x_3847_, 1, v___y_3839_);
lean_ctor_set(v___x_3847_, 2, v___y_3840_);
lean_ctor_set(v___x_3847_, 3, v___y_3843_);
lean_ctor_set(v___x_3847_, 4, v___y_3835_);
v___x_3848_ = lean_nat_add(v___y_3842_, v___y_3841_);
lean_dec(v___y_3841_);
if (!lean_is_scalar(v___y_3838_))
{
lean_object* v_size_3849_; 
v_size_3849_ = lean_ctor_get(v___y_3838_, 0);
lean_inc(v_size_3849_);
v___y_3821_ = v___y_3834_;
v___y_3822_ = v___x_3847_;
v___y_3823_ = v___y_3837_;
v___y_3824_ = v___y_3836_;
v___y_3825_ = v___y_3838_;
v___y_3826_ = v___x_3848_;
v___y_3827_ = v_size_3849_;
goto v___jp_3820_;
}
else
{
lean_object* v___x_3850_; 
v___x_3850_ = lean_unsigned_to_nat(0u);
v___y_3821_ = v___y_3834_;
v___y_3822_ = v___x_3847_;
v___y_3823_ = v___y_3837_;
v___y_3824_ = v___y_3836_;
v___y_3825_ = v___y_3838_;
v___y_3826_ = v___x_3848_;
v___y_3827_ = v___x_3850_;
goto v___jp_3820_;
}
}
v___jp_3851_:
{
lean_object* v___x_3864_; lean_object* v___x_3865_; lean_object* v___x_3866_; 
v___x_3864_ = lean_nat_add(v___y_3857_, v___y_3863_);
lean_dec(v___y_3863_);
lean_dec(v___y_3857_);
v___x_3865_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3865_, 0, v___x_3864_);
lean_ctor_set(v___x_3865_, 1, v_k_3813_);
lean_ctor_set(v___x_3865_, 2, v_v_3814_);
lean_ctor_set(v___x_3865_, 3, v_l_3815_);
lean_ctor_set(v___x_3865_, 4, v___y_3861_);
v___x_3866_ = lean_nat_add(v___y_3852_, v___y_3856_);
lean_dec(v___y_3856_);
if (!lean_is_scalar(v___y_3853_))
{
lean_object* v_size_3867_; 
v_size_3867_ = lean_ctor_get(v___y_3853_, 0);
lean_inc(v_size_3867_);
v___y_3799_ = v___y_3853_;
v___y_3800_ = v___y_3855_;
v___y_3801_ = v___y_3854_;
v___y_3802_ = v___x_3865_;
v___y_3803_ = v___y_3859_;
v___y_3804_ = v___y_3858_;
v___y_3805_ = v___x_3866_;
v___y_3806_ = v___y_3860_;
v___y_3807_ = v___y_3862_;
v___y_3808_ = v_size_3867_;
goto v___jp_3798_;
}
else
{
lean_object* v___x_3868_; 
v___x_3868_ = lean_unsigned_to_nat(0u);
v___y_3799_ = v___y_3853_;
v___y_3800_ = v___y_3855_;
v___y_3801_ = v___y_3854_;
v___y_3802_ = v___x_3865_;
v___y_3803_ = v___y_3859_;
v___y_3804_ = v___y_3858_;
v___y_3805_ = v___x_3866_;
v___y_3806_ = v___y_3860_;
v___y_3807_ = v___y_3862_;
v___y_3808_ = v___x_3868_;
goto v___jp_3798_;
}
}
v___jp_3869_:
{
switch(v___y_3870_)
{
case 0:
{
lean_object* v_impl_3871_; lean_object* v___x_3872_; 
lean_dec(v_size_3812_);
v_impl_3871_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__6___redArg(v_k_3795_, v_v_3796_, v_l_3815_);
v___x_3872_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_3816_))
{
lean_object* v_size_3873_; lean_object* v_size_3874_; lean_object* v_k_3875_; lean_object* v_v_3876_; lean_object* v_l_3877_; lean_object* v_r_3878_; lean_object* v___x_3879_; lean_object* v___x_3880_; uint8_t v___x_3881_; 
v_size_3873_ = lean_ctor_get(v_r_3816_, 0);
v_size_3874_ = lean_ctor_get(v_impl_3871_, 0);
v_k_3875_ = lean_ctor_get(v_impl_3871_, 1);
v_v_3876_ = lean_ctor_get(v_impl_3871_, 2);
v_l_3877_ = lean_ctor_get(v_impl_3871_, 3);
v_r_3878_ = lean_ctor_get(v_impl_3871_, 4);
v___x_3879_ = lean_unsigned_to_nat(3u);
v___x_3880_ = lean_nat_mul(v___x_3879_, v_size_3873_);
v___x_3881_ = lean_nat_dec_lt(v___x_3880_, v_size_3874_);
lean_dec(v___x_3880_);
if (v___x_3881_ == 0)
{
lean_object* v___x_3882_; lean_object* v___x_3883_; lean_object* v___x_3884_; 
lean_del_object(v___x_3818_);
v___x_3882_ = lean_nat_add(v___x_3872_, v_size_3874_);
v___x_3883_ = lean_nat_add(v___x_3882_, v_size_3873_);
lean_dec(v___x_3882_);
v___x_3884_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3884_, 0, v___x_3883_);
lean_ctor_set(v___x_3884_, 1, v_k_3813_);
lean_ctor_set(v___x_3884_, 2, v_v_3814_);
lean_ctor_set(v___x_3884_, 3, v_impl_3871_);
lean_ctor_set(v___x_3884_, 4, v_r_3816_);
return v___x_3884_;
}
else
{
lean_object* v___x_3886_; uint8_t v_isShared_3887_; uint8_t v_isSharedCheck_3921_; 
lean_inc(v_r_3878_);
lean_inc(v_l_3877_);
lean_inc(v_v_3876_);
lean_inc(v_k_3875_);
lean_inc(v_size_3874_);
v_isSharedCheck_3921_ = !lean_is_exclusive(v_impl_3871_);
if (v_isSharedCheck_3921_ == 0)
{
lean_object* v_unused_3922_; lean_object* v_unused_3923_; lean_object* v_unused_3924_; lean_object* v_unused_3925_; lean_object* v_unused_3926_; 
v_unused_3922_ = lean_ctor_get(v_impl_3871_, 4);
lean_dec(v_unused_3922_);
v_unused_3923_ = lean_ctor_get(v_impl_3871_, 3);
lean_dec(v_unused_3923_);
v_unused_3924_ = lean_ctor_get(v_impl_3871_, 2);
lean_dec(v_unused_3924_);
v_unused_3925_ = lean_ctor_get(v_impl_3871_, 1);
lean_dec(v_unused_3925_);
v_unused_3926_ = lean_ctor_get(v_impl_3871_, 0);
lean_dec(v_unused_3926_);
v___x_3886_ = v_impl_3871_;
v_isShared_3887_ = v_isSharedCheck_3921_;
goto v_resetjp_3885_;
}
else
{
lean_dec(v_impl_3871_);
v___x_3886_ = lean_box(0);
v_isShared_3887_ = v_isSharedCheck_3921_;
goto v_resetjp_3885_;
}
v_resetjp_3885_:
{
lean_object* v_size_3888_; lean_object* v_size_3889_; lean_object* v_k_3890_; lean_object* v_v_3891_; lean_object* v_l_3892_; lean_object* v_r_3893_; lean_object* v___x_3894_; lean_object* v___x_3895_; uint8_t v___x_3896_; 
v_size_3888_ = lean_ctor_get(v_l_3877_, 0);
v_size_3889_ = lean_ctor_get(v_r_3878_, 0);
v_k_3890_ = lean_ctor_get(v_r_3878_, 1);
v_v_3891_ = lean_ctor_get(v_r_3878_, 2);
v_l_3892_ = lean_ctor_get(v_r_3878_, 3);
v_r_3893_ = lean_ctor_get(v_r_3878_, 4);
v___x_3894_ = lean_unsigned_to_nat(2u);
v___x_3895_ = lean_nat_mul(v___x_3894_, v_size_3888_);
v___x_3896_ = lean_nat_dec_lt(v_size_3889_, v___x_3895_);
lean_dec(v___x_3895_);
if (v___x_3896_ == 0)
{
lean_object* v___x_3897_; lean_object* v___x_3898_; lean_object* v___x_3899_; 
lean_inc(v_r_3893_);
lean_inc(v_l_3892_);
lean_inc(v_v_3891_);
lean_inc(v_k_3890_);
lean_del_object(v___x_3886_);
lean_dec(v_r_3878_);
v___x_3897_ = lean_nat_add(v___x_3872_, v_size_3874_);
lean_dec(v_size_3874_);
v___x_3898_ = lean_nat_add(v___x_3897_, v_size_3873_);
lean_dec(v___x_3897_);
v___x_3899_ = lean_nat_add(v___x_3872_, v_size_3888_);
if (!lean_is_scalar(v_l_3892_))
{
lean_object* v_size_3900_; 
v_size_3900_ = lean_ctor_get(v_l_3892_, 0);
lean_inc(v_size_3900_);
lean_inc(v_size_3873_);
v___y_3834_ = v___x_3898_;
v___y_3835_ = v_l_3892_;
v___y_3836_ = v_k_3890_;
v___y_3837_ = v_v_3891_;
v___y_3838_ = v_r_3893_;
v___y_3839_ = v_k_3875_;
v___y_3840_ = v_v_3876_;
v___y_3841_ = v_size_3873_;
v___y_3842_ = v___x_3872_;
v___y_3843_ = v_l_3877_;
v___y_3844_ = v___x_3899_;
v___y_3845_ = v_size_3900_;
goto v___jp_3833_;
}
else
{
lean_object* v___x_3901_; 
v___x_3901_ = lean_unsigned_to_nat(0u);
lean_inc(v_size_3873_);
v___y_3834_ = v___x_3898_;
v___y_3835_ = v_l_3892_;
v___y_3836_ = v_k_3890_;
v___y_3837_ = v_v_3891_;
v___y_3838_ = v_r_3893_;
v___y_3839_ = v_k_3875_;
v___y_3840_ = v_v_3876_;
v___y_3841_ = v_size_3873_;
v___y_3842_ = v___x_3872_;
v___y_3843_ = v_l_3877_;
v___y_3844_ = v___x_3899_;
v___y_3845_ = v___x_3901_;
goto v___jp_3833_;
}
}
else
{
lean_object* v___x_3902_; lean_object* v___x_3903_; lean_object* v___x_3904_; lean_object* v___x_3905_; lean_object* v___x_3907_; 
lean_del_object(v___x_3818_);
v___x_3902_ = lean_nat_add(v___x_3872_, v_size_3874_);
lean_dec(v_size_3874_);
v___x_3903_ = lean_nat_add(v___x_3902_, v_size_3873_);
lean_dec(v___x_3902_);
v___x_3904_ = lean_nat_add(v___x_3872_, v_size_3873_);
v___x_3905_ = lean_nat_add(v___x_3904_, v_size_3889_);
lean_dec(v___x_3904_);
lean_inc_ref(v_r_3816_);
if (v_isShared_3887_ == 0)
{
lean_ctor_set(v___x_3886_, 4, v_r_3816_);
lean_ctor_set(v___x_3886_, 3, v_r_3878_);
lean_ctor_set(v___x_3886_, 2, v_v_3814_);
lean_ctor_set(v___x_3886_, 1, v_k_3813_);
lean_ctor_set(v___x_3886_, 0, v___x_3905_);
v___x_3907_ = v___x_3886_;
goto v_reusejp_3906_;
}
else
{
lean_object* v_reuseFailAlloc_3920_; 
v_reuseFailAlloc_3920_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3920_, 0, v___x_3905_);
lean_ctor_set(v_reuseFailAlloc_3920_, 1, v_k_3813_);
lean_ctor_set(v_reuseFailAlloc_3920_, 2, v_v_3814_);
lean_ctor_set(v_reuseFailAlloc_3920_, 3, v_r_3878_);
lean_ctor_set(v_reuseFailAlloc_3920_, 4, v_r_3816_);
v___x_3907_ = v_reuseFailAlloc_3920_;
goto v_reusejp_3906_;
}
v_reusejp_3906_:
{
lean_object* v___x_3909_; uint8_t v_isShared_3910_; uint8_t v_isSharedCheck_3914_; 
v_isSharedCheck_3914_ = !lean_is_exclusive(v_r_3816_);
if (v_isSharedCheck_3914_ == 0)
{
lean_object* v_unused_3915_; lean_object* v_unused_3916_; lean_object* v_unused_3917_; lean_object* v_unused_3918_; lean_object* v_unused_3919_; 
v_unused_3915_ = lean_ctor_get(v_r_3816_, 4);
lean_dec(v_unused_3915_);
v_unused_3916_ = lean_ctor_get(v_r_3816_, 3);
lean_dec(v_unused_3916_);
v_unused_3917_ = lean_ctor_get(v_r_3816_, 2);
lean_dec(v_unused_3917_);
v_unused_3918_ = lean_ctor_get(v_r_3816_, 1);
lean_dec(v_unused_3918_);
v_unused_3919_ = lean_ctor_get(v_r_3816_, 0);
lean_dec(v_unused_3919_);
v___x_3909_ = v_r_3816_;
v_isShared_3910_ = v_isSharedCheck_3914_;
goto v_resetjp_3908_;
}
else
{
lean_dec(v_r_3816_);
v___x_3909_ = lean_box(0);
v_isShared_3910_ = v_isSharedCheck_3914_;
goto v_resetjp_3908_;
}
v_resetjp_3908_:
{
lean_object* v___x_3912_; 
if (v_isShared_3910_ == 0)
{
lean_ctor_set(v___x_3909_, 4, v___x_3907_);
lean_ctor_set(v___x_3909_, 3, v_l_3877_);
lean_ctor_set(v___x_3909_, 2, v_v_3876_);
lean_ctor_set(v___x_3909_, 1, v_k_3875_);
lean_ctor_set(v___x_3909_, 0, v___x_3903_);
v___x_3912_ = v___x_3909_;
goto v_reusejp_3911_;
}
else
{
lean_object* v_reuseFailAlloc_3913_; 
v_reuseFailAlloc_3913_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3913_, 0, v___x_3903_);
lean_ctor_set(v_reuseFailAlloc_3913_, 1, v_k_3875_);
lean_ctor_set(v_reuseFailAlloc_3913_, 2, v_v_3876_);
lean_ctor_set(v_reuseFailAlloc_3913_, 3, v_l_3877_);
lean_ctor_set(v_reuseFailAlloc_3913_, 4, v___x_3907_);
v___x_3912_ = v_reuseFailAlloc_3913_;
goto v_reusejp_3911_;
}
v_reusejp_3911_:
{
return v___x_3912_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_3927_; 
lean_del_object(v___x_3818_);
v_l_3927_ = lean_ctor_get(v_impl_3871_, 3);
if (!lean_is_scalar(v_l_3927_))
{
lean_object* v_r_3928_; lean_object* v_k_3929_; lean_object* v_v_3930_; lean_object* v___x_3932_; uint8_t v_isShared_3933_; uint8_t v_isSharedCheck_3939_; 
lean_inc_ref(v_l_3927_);
v_r_3928_ = lean_ctor_get(v_impl_3871_, 4);
v_k_3929_ = lean_ctor_get(v_impl_3871_, 1);
v_v_3930_ = lean_ctor_get(v_impl_3871_, 2);
v_isSharedCheck_3939_ = !lean_is_exclusive(v_impl_3871_);
if (v_isSharedCheck_3939_ == 0)
{
lean_object* v_unused_3940_; lean_object* v_unused_3941_; 
v_unused_3940_ = lean_ctor_get(v_impl_3871_, 3);
lean_dec(v_unused_3940_);
v_unused_3941_ = lean_ctor_get(v_impl_3871_, 0);
lean_dec(v_unused_3941_);
v___x_3932_ = v_impl_3871_;
v_isShared_3933_ = v_isSharedCheck_3939_;
goto v_resetjp_3931_;
}
else
{
lean_inc(v_r_3928_);
lean_inc(v_v_3930_);
lean_inc(v_k_3929_);
lean_dec(v_impl_3871_);
v___x_3932_ = lean_box(0);
v_isShared_3933_ = v_isSharedCheck_3939_;
goto v_resetjp_3931_;
}
v_resetjp_3931_:
{
lean_object* v___x_3934_; lean_object* v___x_3936_; 
v___x_3934_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_3928_);
if (v_isShared_3933_ == 0)
{
lean_ctor_set(v___x_3932_, 3, v_r_3928_);
lean_ctor_set(v___x_3932_, 2, v_v_3814_);
lean_ctor_set(v___x_3932_, 1, v_k_3813_);
lean_ctor_set(v___x_3932_, 0, v___x_3872_);
v___x_3936_ = v___x_3932_;
goto v_reusejp_3935_;
}
else
{
lean_object* v_reuseFailAlloc_3938_; 
v_reuseFailAlloc_3938_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3938_, 0, v___x_3872_);
lean_ctor_set(v_reuseFailAlloc_3938_, 1, v_k_3813_);
lean_ctor_set(v_reuseFailAlloc_3938_, 2, v_v_3814_);
lean_ctor_set(v_reuseFailAlloc_3938_, 3, v_r_3928_);
lean_ctor_set(v_reuseFailAlloc_3938_, 4, v_r_3928_);
v___x_3936_ = v_reuseFailAlloc_3938_;
goto v_reusejp_3935_;
}
v_reusejp_3935_:
{
lean_object* v___x_3937_; 
v___x_3937_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3937_, 0, v___x_3934_);
lean_ctor_set(v___x_3937_, 1, v_k_3929_);
lean_ctor_set(v___x_3937_, 2, v_v_3930_);
lean_ctor_set(v___x_3937_, 3, v_l_3927_);
lean_ctor_set(v___x_3937_, 4, v___x_3936_);
return v___x_3937_;
}
}
}
else
{
lean_object* v_r_3942_; 
v_r_3942_ = lean_ctor_get(v_impl_3871_, 4);
lean_inc(v_r_3942_);
if (!lean_is_scalar(v_r_3942_))
{
lean_object* v_k_3943_; lean_object* v_v_3944_; lean_object* v___x_3946_; uint8_t v_isShared_3947_; uint8_t v_isSharedCheck_3965_; 
lean_inc(v_l_3927_);
v_k_3943_ = lean_ctor_get(v_impl_3871_, 1);
v_v_3944_ = lean_ctor_get(v_impl_3871_, 2);
v_isSharedCheck_3965_ = !lean_is_exclusive(v_impl_3871_);
if (v_isSharedCheck_3965_ == 0)
{
lean_object* v_unused_3966_; lean_object* v_unused_3967_; lean_object* v_unused_3968_; 
v_unused_3966_ = lean_ctor_get(v_impl_3871_, 4);
lean_dec(v_unused_3966_);
v_unused_3967_ = lean_ctor_get(v_impl_3871_, 3);
lean_dec(v_unused_3967_);
v_unused_3968_ = lean_ctor_get(v_impl_3871_, 0);
lean_dec(v_unused_3968_);
v___x_3946_ = v_impl_3871_;
v_isShared_3947_ = v_isSharedCheck_3965_;
goto v_resetjp_3945_;
}
else
{
lean_inc(v_v_3944_);
lean_inc(v_k_3943_);
lean_dec(v_impl_3871_);
v___x_3946_ = lean_box(0);
v_isShared_3947_ = v_isSharedCheck_3965_;
goto v_resetjp_3945_;
}
v_resetjp_3945_:
{
lean_object* v_k_3948_; lean_object* v_v_3949_; lean_object* v___x_3951_; uint8_t v_isShared_3952_; uint8_t v_isSharedCheck_3961_; 
v_k_3948_ = lean_ctor_get(v_r_3942_, 1);
v_v_3949_ = lean_ctor_get(v_r_3942_, 2);
v_isSharedCheck_3961_ = !lean_is_exclusive(v_r_3942_);
if (v_isSharedCheck_3961_ == 0)
{
lean_object* v_unused_3962_; lean_object* v_unused_3963_; lean_object* v_unused_3964_; 
v_unused_3962_ = lean_ctor_get(v_r_3942_, 4);
lean_dec(v_unused_3962_);
v_unused_3963_ = lean_ctor_get(v_r_3942_, 3);
lean_dec(v_unused_3963_);
v_unused_3964_ = lean_ctor_get(v_r_3942_, 0);
lean_dec(v_unused_3964_);
v___x_3951_ = v_r_3942_;
v_isShared_3952_ = v_isSharedCheck_3961_;
goto v_resetjp_3950_;
}
else
{
lean_inc(v_v_3949_);
lean_inc(v_k_3948_);
lean_dec(v_r_3942_);
v___x_3951_ = lean_box(0);
v_isShared_3952_ = v_isSharedCheck_3961_;
goto v_resetjp_3950_;
}
v_resetjp_3950_:
{
lean_object* v___x_3953_; lean_object* v___x_3955_; 
v___x_3953_ = lean_unsigned_to_nat(3u);
if (v_isShared_3952_ == 0)
{
lean_ctor_set(v___x_3951_, 4, v_l_3927_);
lean_ctor_set(v___x_3951_, 3, v_l_3927_);
lean_ctor_set(v___x_3951_, 2, v_v_3944_);
lean_ctor_set(v___x_3951_, 1, v_k_3943_);
lean_ctor_set(v___x_3951_, 0, v___x_3872_);
v___x_3955_ = v___x_3951_;
goto v_reusejp_3954_;
}
else
{
lean_object* v_reuseFailAlloc_3960_; 
v_reuseFailAlloc_3960_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3960_, 0, v___x_3872_);
lean_ctor_set(v_reuseFailAlloc_3960_, 1, v_k_3943_);
lean_ctor_set(v_reuseFailAlloc_3960_, 2, v_v_3944_);
lean_ctor_set(v_reuseFailAlloc_3960_, 3, v_l_3927_);
lean_ctor_set(v_reuseFailAlloc_3960_, 4, v_l_3927_);
v___x_3955_ = v_reuseFailAlloc_3960_;
goto v_reusejp_3954_;
}
v_reusejp_3954_:
{
lean_object* v___x_3957_; 
if (v_isShared_3947_ == 0)
{
lean_ctor_set(v___x_3946_, 4, v_l_3927_);
lean_ctor_set(v___x_3946_, 2, v_v_3814_);
lean_ctor_set(v___x_3946_, 1, v_k_3813_);
lean_ctor_set(v___x_3946_, 0, v___x_3872_);
v___x_3957_ = v___x_3946_;
goto v_reusejp_3956_;
}
else
{
lean_object* v_reuseFailAlloc_3959_; 
v_reuseFailAlloc_3959_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3959_, 0, v___x_3872_);
lean_ctor_set(v_reuseFailAlloc_3959_, 1, v_k_3813_);
lean_ctor_set(v_reuseFailAlloc_3959_, 2, v_v_3814_);
lean_ctor_set(v_reuseFailAlloc_3959_, 3, v_l_3927_);
lean_ctor_set(v_reuseFailAlloc_3959_, 4, v_l_3927_);
v___x_3957_ = v_reuseFailAlloc_3959_;
goto v_reusejp_3956_;
}
v_reusejp_3956_:
{
lean_object* v___x_3958_; 
v___x_3958_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3958_, 0, v___x_3953_);
lean_ctor_set(v___x_3958_, 1, v_k_3948_);
lean_ctor_set(v___x_3958_, 2, v_v_3949_);
lean_ctor_set(v___x_3958_, 3, v___x_3955_);
lean_ctor_set(v___x_3958_, 4, v___x_3957_);
return v___x_3958_;
}
}
}
}
}
else
{
lean_object* v___x_3969_; lean_object* v___x_3970_; 
v___x_3969_ = lean_unsigned_to_nat(2u);
v___x_3970_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3970_, 0, v___x_3969_);
lean_ctor_set(v___x_3970_, 1, v_k_3813_);
lean_ctor_set(v___x_3970_, 2, v_v_3814_);
lean_ctor_set(v___x_3970_, 3, v_impl_3871_);
lean_ctor_set(v___x_3970_, 4, v_r_3942_);
return v___x_3970_;
}
}
}
}
case 1:
{
lean_object* v___x_3971_; 
lean_del_object(v___x_3818_);
lean_dec(v_v_3814_);
lean_dec(v_k_3813_);
v___x_3971_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3971_, 0, v_size_3812_);
lean_ctor_set(v___x_3971_, 1, v_k_3795_);
lean_ctor_set(v___x_3971_, 2, v_v_3796_);
lean_ctor_set(v___x_3971_, 3, v_l_3815_);
lean_ctor_set(v___x_3971_, 4, v_r_3816_);
return v___x_3971_;
}
case 2:
{
lean_object* v_impl_3972_; lean_object* v___x_3973_; 
lean_del_object(v___x_3818_);
lean_dec(v_size_3812_);
v_impl_3972_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__6___redArg(v_k_3795_, v_v_3796_, v_r_3816_);
v___x_3973_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_3815_))
{
lean_object* v_size_3974_; lean_object* v_size_3975_; lean_object* v_k_3976_; lean_object* v_v_3977_; lean_object* v_l_3978_; lean_object* v_r_3979_; lean_object* v___x_3980_; lean_object* v___x_3981_; uint8_t v___x_3982_; 
v_size_3974_ = lean_ctor_get(v_l_3815_, 0);
v_size_3975_ = lean_ctor_get(v_impl_3972_, 0);
v_k_3976_ = lean_ctor_get(v_impl_3972_, 1);
v_v_3977_ = lean_ctor_get(v_impl_3972_, 2);
v_l_3978_ = lean_ctor_get(v_impl_3972_, 3);
v_r_3979_ = lean_ctor_get(v_impl_3972_, 4);
v___x_3980_ = lean_unsigned_to_nat(3u);
v___x_3981_ = lean_nat_mul(v___x_3980_, v_size_3974_);
v___x_3982_ = lean_nat_dec_lt(v___x_3981_, v_size_3975_);
lean_dec(v___x_3981_);
if (v___x_3982_ == 0)
{
lean_object* v___x_3983_; lean_object* v___x_3984_; lean_object* v___x_3985_; 
v___x_3983_ = lean_nat_add(v___x_3973_, v_size_3974_);
v___x_3984_ = lean_nat_add(v___x_3983_, v_size_3975_);
lean_dec(v___x_3983_);
v___x_3985_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3985_, 0, v___x_3984_);
lean_ctor_set(v___x_3985_, 1, v_k_3813_);
lean_ctor_set(v___x_3985_, 2, v_v_3814_);
lean_ctor_set(v___x_3985_, 3, v_l_3815_);
lean_ctor_set(v___x_3985_, 4, v_impl_3972_);
return v___x_3985_;
}
else
{
lean_object* v___x_3987_; uint8_t v_isShared_3988_; uint8_t v_isSharedCheck_4020_; 
lean_inc(v_r_3979_);
lean_inc(v_l_3978_);
lean_inc(v_v_3977_);
lean_inc(v_k_3976_);
lean_inc(v_size_3975_);
v_isSharedCheck_4020_ = !lean_is_exclusive(v_impl_3972_);
if (v_isSharedCheck_4020_ == 0)
{
lean_object* v_unused_4021_; lean_object* v_unused_4022_; lean_object* v_unused_4023_; lean_object* v_unused_4024_; lean_object* v_unused_4025_; 
v_unused_4021_ = lean_ctor_get(v_impl_3972_, 4);
lean_dec(v_unused_4021_);
v_unused_4022_ = lean_ctor_get(v_impl_3972_, 3);
lean_dec(v_unused_4022_);
v_unused_4023_ = lean_ctor_get(v_impl_3972_, 2);
lean_dec(v_unused_4023_);
v_unused_4024_ = lean_ctor_get(v_impl_3972_, 1);
lean_dec(v_unused_4024_);
v_unused_4025_ = lean_ctor_get(v_impl_3972_, 0);
lean_dec(v_unused_4025_);
v___x_3987_ = v_impl_3972_;
v_isShared_3988_ = v_isSharedCheck_4020_;
goto v_resetjp_3986_;
}
else
{
lean_dec(v_impl_3972_);
v___x_3987_ = lean_box(0);
v_isShared_3988_ = v_isSharedCheck_4020_;
goto v_resetjp_3986_;
}
v_resetjp_3986_:
{
lean_object* v_size_3989_; lean_object* v_k_3990_; lean_object* v_v_3991_; lean_object* v_l_3992_; lean_object* v_r_3993_; lean_object* v_size_3994_; lean_object* v___x_3995_; lean_object* v___x_3996_; uint8_t v___x_3997_; 
v_size_3989_ = lean_ctor_get(v_l_3978_, 0);
v_k_3990_ = lean_ctor_get(v_l_3978_, 1);
v_v_3991_ = lean_ctor_get(v_l_3978_, 2);
v_l_3992_ = lean_ctor_get(v_l_3978_, 3);
v_r_3993_ = lean_ctor_get(v_l_3978_, 4);
v_size_3994_ = lean_ctor_get(v_r_3979_, 0);
v___x_3995_ = lean_unsigned_to_nat(2u);
v___x_3996_ = lean_nat_mul(v___x_3995_, v_size_3994_);
v___x_3997_ = lean_nat_dec_lt(v_size_3989_, v___x_3996_);
lean_dec(v___x_3996_);
if (v___x_3997_ == 0)
{
lean_object* v___x_3998_; lean_object* v___x_3999_; 
lean_inc(v_size_3994_);
lean_inc(v_r_3993_);
lean_inc(v_l_3992_);
lean_inc(v_v_3991_);
lean_inc(v_k_3990_);
lean_del_object(v___x_3987_);
lean_dec(v_l_3978_);
v___x_3998_ = lean_nat_add(v___x_3973_, v_size_3974_);
v___x_3999_ = lean_nat_add(v___x_3998_, v_size_3975_);
lean_dec(v_size_3975_);
if (!lean_is_scalar(v_l_3992_))
{
lean_object* v_size_4000_; 
v_size_4000_ = lean_ctor_get(v_l_3992_, 0);
lean_inc(v_size_4000_);
v___y_3852_ = v___x_3973_;
v___y_3853_ = v_r_3993_;
v___y_3854_ = v_k_3976_;
v___y_3855_ = v___x_3999_;
v___y_3856_ = v_size_3994_;
v___y_3857_ = v___x_3998_;
v___y_3858_ = v_r_3979_;
v___y_3859_ = v_v_3991_;
v___y_3860_ = v_v_3977_;
v___y_3861_ = v_l_3992_;
v___y_3862_ = v_k_3990_;
v___y_3863_ = v_size_4000_;
goto v___jp_3851_;
}
else
{
lean_object* v___x_4001_; 
v___x_4001_ = lean_unsigned_to_nat(0u);
v___y_3852_ = v___x_3973_;
v___y_3853_ = v_r_3993_;
v___y_3854_ = v_k_3976_;
v___y_3855_ = v___x_3999_;
v___y_3856_ = v_size_3994_;
v___y_3857_ = v___x_3998_;
v___y_3858_ = v_r_3979_;
v___y_3859_ = v_v_3991_;
v___y_3860_ = v_v_3977_;
v___y_3861_ = v_l_3992_;
v___y_3862_ = v_k_3990_;
v___y_3863_ = v___x_4001_;
goto v___jp_3851_;
}
}
else
{
lean_object* v___x_4002_; lean_object* v___x_4003_; lean_object* v___x_4004_; lean_object* v___x_4006_; 
v___x_4002_ = lean_nat_add(v___x_3973_, v_size_3974_);
v___x_4003_ = lean_nat_add(v___x_4002_, v_size_3975_);
lean_dec(v_size_3975_);
v___x_4004_ = lean_nat_add(v___x_4002_, v_size_3989_);
lean_dec(v___x_4002_);
lean_inc_ref(v_l_3815_);
if (v_isShared_3988_ == 0)
{
lean_ctor_set(v___x_3987_, 4, v_l_3978_);
lean_ctor_set(v___x_3987_, 3, v_l_3815_);
lean_ctor_set(v___x_3987_, 2, v_v_3814_);
lean_ctor_set(v___x_3987_, 1, v_k_3813_);
lean_ctor_set(v___x_3987_, 0, v___x_4004_);
v___x_4006_ = v___x_3987_;
goto v_reusejp_4005_;
}
else
{
lean_object* v_reuseFailAlloc_4019_; 
v_reuseFailAlloc_4019_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4019_, 0, v___x_4004_);
lean_ctor_set(v_reuseFailAlloc_4019_, 1, v_k_3813_);
lean_ctor_set(v_reuseFailAlloc_4019_, 2, v_v_3814_);
lean_ctor_set(v_reuseFailAlloc_4019_, 3, v_l_3815_);
lean_ctor_set(v_reuseFailAlloc_4019_, 4, v_l_3978_);
v___x_4006_ = v_reuseFailAlloc_4019_;
goto v_reusejp_4005_;
}
v_reusejp_4005_:
{
lean_object* v___x_4008_; uint8_t v_isShared_4009_; uint8_t v_isSharedCheck_4013_; 
v_isSharedCheck_4013_ = !lean_is_exclusive(v_l_3815_);
if (v_isSharedCheck_4013_ == 0)
{
lean_object* v_unused_4014_; lean_object* v_unused_4015_; lean_object* v_unused_4016_; lean_object* v_unused_4017_; lean_object* v_unused_4018_; 
v_unused_4014_ = lean_ctor_get(v_l_3815_, 4);
lean_dec(v_unused_4014_);
v_unused_4015_ = lean_ctor_get(v_l_3815_, 3);
lean_dec(v_unused_4015_);
v_unused_4016_ = lean_ctor_get(v_l_3815_, 2);
lean_dec(v_unused_4016_);
v_unused_4017_ = lean_ctor_get(v_l_3815_, 1);
lean_dec(v_unused_4017_);
v_unused_4018_ = lean_ctor_get(v_l_3815_, 0);
lean_dec(v_unused_4018_);
v___x_4008_ = v_l_3815_;
v_isShared_4009_ = v_isSharedCheck_4013_;
goto v_resetjp_4007_;
}
else
{
lean_dec(v_l_3815_);
v___x_4008_ = lean_box(0);
v_isShared_4009_ = v_isSharedCheck_4013_;
goto v_resetjp_4007_;
}
v_resetjp_4007_:
{
lean_object* v___x_4011_; 
if (v_isShared_4009_ == 0)
{
lean_ctor_set(v___x_4008_, 4, v_r_3979_);
lean_ctor_set(v___x_4008_, 3, v___x_4006_);
lean_ctor_set(v___x_4008_, 2, v_v_3977_);
lean_ctor_set(v___x_4008_, 1, v_k_3976_);
lean_ctor_set(v___x_4008_, 0, v___x_4003_);
v___x_4011_ = v___x_4008_;
goto v_reusejp_4010_;
}
else
{
lean_object* v_reuseFailAlloc_4012_; 
v_reuseFailAlloc_4012_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4012_, 0, v___x_4003_);
lean_ctor_set(v_reuseFailAlloc_4012_, 1, v_k_3976_);
lean_ctor_set(v_reuseFailAlloc_4012_, 2, v_v_3977_);
lean_ctor_set(v_reuseFailAlloc_4012_, 3, v___x_4006_);
lean_ctor_set(v_reuseFailAlloc_4012_, 4, v_r_3979_);
v___x_4011_ = v_reuseFailAlloc_4012_;
goto v_reusejp_4010_;
}
v_reusejp_4010_:
{
return v___x_4011_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_4026_; 
v_l_4026_ = lean_ctor_get(v_impl_3972_, 3);
lean_inc(v_l_4026_);
if (!lean_is_scalar(v_l_4026_))
{
lean_object* v_r_4027_; lean_object* v_k_4028_; lean_object* v_v_4029_; lean_object* v___x_4031_; uint8_t v_isShared_4032_; uint8_t v_isSharedCheck_4050_; 
v_r_4027_ = lean_ctor_get(v_impl_3972_, 4);
v_k_4028_ = lean_ctor_get(v_impl_3972_, 1);
v_v_4029_ = lean_ctor_get(v_impl_3972_, 2);
v_isSharedCheck_4050_ = !lean_is_exclusive(v_impl_3972_);
if (v_isSharedCheck_4050_ == 0)
{
lean_object* v_unused_4051_; lean_object* v_unused_4052_; 
v_unused_4051_ = lean_ctor_get(v_impl_3972_, 3);
lean_dec(v_unused_4051_);
v_unused_4052_ = lean_ctor_get(v_impl_3972_, 0);
lean_dec(v_unused_4052_);
v___x_4031_ = v_impl_3972_;
v_isShared_4032_ = v_isSharedCheck_4050_;
goto v_resetjp_4030_;
}
else
{
lean_inc(v_r_4027_);
lean_inc(v_v_4029_);
lean_inc(v_k_4028_);
lean_dec(v_impl_3972_);
v___x_4031_ = lean_box(0);
v_isShared_4032_ = v_isSharedCheck_4050_;
goto v_resetjp_4030_;
}
v_resetjp_4030_:
{
lean_object* v_k_4033_; lean_object* v_v_4034_; lean_object* v___x_4036_; uint8_t v_isShared_4037_; uint8_t v_isSharedCheck_4046_; 
v_k_4033_ = lean_ctor_get(v_l_4026_, 1);
v_v_4034_ = lean_ctor_get(v_l_4026_, 2);
v_isSharedCheck_4046_ = !lean_is_exclusive(v_l_4026_);
if (v_isSharedCheck_4046_ == 0)
{
lean_object* v_unused_4047_; lean_object* v_unused_4048_; lean_object* v_unused_4049_; 
v_unused_4047_ = lean_ctor_get(v_l_4026_, 4);
lean_dec(v_unused_4047_);
v_unused_4048_ = lean_ctor_get(v_l_4026_, 3);
lean_dec(v_unused_4048_);
v_unused_4049_ = lean_ctor_get(v_l_4026_, 0);
lean_dec(v_unused_4049_);
v___x_4036_ = v_l_4026_;
v_isShared_4037_ = v_isSharedCheck_4046_;
goto v_resetjp_4035_;
}
else
{
lean_inc(v_v_4034_);
lean_inc(v_k_4033_);
lean_dec(v_l_4026_);
v___x_4036_ = lean_box(0);
v_isShared_4037_ = v_isSharedCheck_4046_;
goto v_resetjp_4035_;
}
v_resetjp_4035_:
{
lean_object* v___x_4038_; lean_object* v___x_4040_; 
v___x_4038_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_4027_, 2);
if (v_isShared_4037_ == 0)
{
lean_ctor_set(v___x_4036_, 4, v_r_4027_);
lean_ctor_set(v___x_4036_, 3, v_r_4027_);
lean_ctor_set(v___x_4036_, 2, v_v_3814_);
lean_ctor_set(v___x_4036_, 1, v_k_3813_);
lean_ctor_set(v___x_4036_, 0, v___x_3973_);
v___x_4040_ = v___x_4036_;
goto v_reusejp_4039_;
}
else
{
lean_object* v_reuseFailAlloc_4045_; 
v_reuseFailAlloc_4045_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4045_, 0, v___x_3973_);
lean_ctor_set(v_reuseFailAlloc_4045_, 1, v_k_3813_);
lean_ctor_set(v_reuseFailAlloc_4045_, 2, v_v_3814_);
lean_ctor_set(v_reuseFailAlloc_4045_, 3, v_r_4027_);
lean_ctor_set(v_reuseFailAlloc_4045_, 4, v_r_4027_);
v___x_4040_ = v_reuseFailAlloc_4045_;
goto v_reusejp_4039_;
}
v_reusejp_4039_:
{
lean_object* v___x_4042_; 
lean_inc(v_r_4027_);
if (v_isShared_4032_ == 0)
{
lean_ctor_set(v___x_4031_, 3, v_r_4027_);
lean_ctor_set(v___x_4031_, 0, v___x_3973_);
v___x_4042_ = v___x_4031_;
goto v_reusejp_4041_;
}
else
{
lean_object* v_reuseFailAlloc_4044_; 
v_reuseFailAlloc_4044_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4044_, 0, v___x_3973_);
lean_ctor_set(v_reuseFailAlloc_4044_, 1, v_k_4028_);
lean_ctor_set(v_reuseFailAlloc_4044_, 2, v_v_4029_);
lean_ctor_set(v_reuseFailAlloc_4044_, 3, v_r_4027_);
lean_ctor_set(v_reuseFailAlloc_4044_, 4, v_r_4027_);
v___x_4042_ = v_reuseFailAlloc_4044_;
goto v_reusejp_4041_;
}
v_reusejp_4041_:
{
lean_object* v___x_4043_; 
v___x_4043_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4043_, 0, v___x_4038_);
lean_ctor_set(v___x_4043_, 1, v_k_4033_);
lean_ctor_set(v___x_4043_, 2, v_v_4034_);
lean_ctor_set(v___x_4043_, 3, v___x_4040_);
lean_ctor_set(v___x_4043_, 4, v___x_4042_);
return v___x_4043_;
}
}
}
}
}
else
{
lean_object* v_r_4053_; 
v_r_4053_ = lean_ctor_get(v_impl_3972_, 4);
lean_inc(v_r_4053_);
if (!lean_is_scalar(v_r_4053_))
{
lean_object* v_k_4054_; lean_object* v_v_4055_; lean_object* v___x_4057_; uint8_t v_isShared_4058_; uint8_t v_isSharedCheck_4064_; 
v_k_4054_ = lean_ctor_get(v_impl_3972_, 1);
v_v_4055_ = lean_ctor_get(v_impl_3972_, 2);
v_isSharedCheck_4064_ = !lean_is_exclusive(v_impl_3972_);
if (v_isSharedCheck_4064_ == 0)
{
lean_object* v_unused_4065_; lean_object* v_unused_4066_; lean_object* v_unused_4067_; 
v_unused_4065_ = lean_ctor_get(v_impl_3972_, 4);
lean_dec(v_unused_4065_);
v_unused_4066_ = lean_ctor_get(v_impl_3972_, 3);
lean_dec(v_unused_4066_);
v_unused_4067_ = lean_ctor_get(v_impl_3972_, 0);
lean_dec(v_unused_4067_);
v___x_4057_ = v_impl_3972_;
v_isShared_4058_ = v_isSharedCheck_4064_;
goto v_resetjp_4056_;
}
else
{
lean_inc(v_v_4055_);
lean_inc(v_k_4054_);
lean_dec(v_impl_3972_);
v___x_4057_ = lean_box(0);
v_isShared_4058_ = v_isSharedCheck_4064_;
goto v_resetjp_4056_;
}
v_resetjp_4056_:
{
lean_object* v___x_4059_; lean_object* v___x_4061_; 
v___x_4059_ = lean_unsigned_to_nat(3u);
if (v_isShared_4058_ == 0)
{
lean_ctor_set(v___x_4057_, 4, v_l_4026_);
lean_ctor_set(v___x_4057_, 2, v_v_3814_);
lean_ctor_set(v___x_4057_, 1, v_k_3813_);
lean_ctor_set(v___x_4057_, 0, v___x_3973_);
v___x_4061_ = v___x_4057_;
goto v_reusejp_4060_;
}
else
{
lean_object* v_reuseFailAlloc_4063_; 
v_reuseFailAlloc_4063_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4063_, 0, v___x_3973_);
lean_ctor_set(v_reuseFailAlloc_4063_, 1, v_k_3813_);
lean_ctor_set(v_reuseFailAlloc_4063_, 2, v_v_3814_);
lean_ctor_set(v_reuseFailAlloc_4063_, 3, v_l_4026_);
lean_ctor_set(v_reuseFailAlloc_4063_, 4, v_l_4026_);
v___x_4061_ = v_reuseFailAlloc_4063_;
goto v_reusejp_4060_;
}
v_reusejp_4060_:
{
lean_object* v___x_4062_; 
v___x_4062_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4062_, 0, v___x_4059_);
lean_ctor_set(v___x_4062_, 1, v_k_4054_);
lean_ctor_set(v___x_4062_, 2, v_v_4055_);
lean_ctor_set(v___x_4062_, 3, v___x_4061_);
lean_ctor_set(v___x_4062_, 4, v_r_4053_);
return v___x_4062_;
}
}
}
else
{
lean_object* v___x_4068_; lean_object* v___x_4069_; 
v___x_4068_ = lean_unsigned_to_nat(2u);
v___x_4069_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4069_, 0, v___x_4068_);
lean_ctor_set(v___x_4069_, 1, v_k_3813_);
lean_ctor_set(v___x_4069_, 2, v_v_3814_);
lean_ctor_set(v___x_4069_, 3, v_r_4053_);
lean_ctor_set(v___x_4069_, 4, v_impl_3972_);
return v___x_4069_;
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
lean_object* v___x_4077_; lean_object* v___x_4078_; 
v___x_4077_ = lean_unsigned_to_nat(1u);
v___x_4078_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4078_, 0, v___x_4077_);
lean_ctor_set(v___x_4078_, 1, v_k_3795_);
lean_ctor_set(v___x_4078_, 2, v_v_3796_);
lean_ctor_set(v___x_4078_, 3, v_t_3797_);
lean_ctor_set(v___x_4078_, 4, v_t_3797_);
return v___x_4078_;
}
v___jp_3798_:
{
lean_object* v___x_3809_; lean_object* v___x_3810_; lean_object* v___x_3811_; 
v___x_3809_ = lean_nat_add(v___y_3805_, v___y_3808_);
lean_dec(v___y_3808_);
lean_dec(v___y_3805_);
v___x_3810_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3810_, 0, v___x_3809_);
lean_ctor_set(v___x_3810_, 1, v___y_3801_);
lean_ctor_set(v___x_3810_, 2, v___y_3806_);
lean_ctor_set(v___x_3810_, 3, v___y_3799_);
lean_ctor_set(v___x_3810_, 4, v___y_3804_);
v___x_3811_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3811_, 0, v___y_3800_);
lean_ctor_set(v___x_3811_, 1, v___y_3807_);
lean_ctor_set(v___x_3811_, 2, v___y_3803_);
lean_ctor_set(v___x_3811_, 3, v___y_3802_);
lean_ctor_set(v___x_3811_, 4, v___x_3810_);
return v___x_3811_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__5___redArg(lean_object* v_t_4079_, lean_object* v_k_4080_, lean_object* v_fallback_4081_){
_start:
{
if (!lean_is_scalar(v_t_4079_))
{
lean_object* v_k_4082_; lean_object* v_v_4083_; lean_object* v_l_4084_; lean_object* v_r_4085_; uint8_t v___y_4087_; lean_object* v_fst_4090_; lean_object* v_snd_4091_; lean_object* v_fst_4092_; lean_object* v_snd_4093_; uint8_t v___x_4094_; 
v_k_4082_ = lean_ctor_get(v_t_4079_, 1);
v_v_4083_ = lean_ctor_get(v_t_4079_, 2);
v_l_4084_ = lean_ctor_get(v_t_4079_, 3);
v_r_4085_ = lean_ctor_get(v_t_4079_, 4);
v_fst_4090_ = lean_ctor_get(v_k_4080_, 0);
v_snd_4091_ = lean_ctor_get(v_k_4080_, 1);
v_fst_4092_ = lean_ctor_get(v_k_4082_, 0);
v_snd_4093_ = lean_ctor_get(v_k_4082_, 1);
v___x_4094_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_fst_4090_, v_fst_4092_);
if (v___x_4094_ == 1)
{
uint8_t v___x_4095_; 
v___x_4095_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_snd_4091_, v_snd_4093_);
v___y_4087_ = v___x_4095_;
goto v___jp_4086_;
}
else
{
v___y_4087_ = v___x_4094_;
goto v___jp_4086_;
}
v___jp_4086_:
{
switch(v___y_4087_)
{
case 0:
{
v_t_4079_ = v_l_4084_;
goto _start;
}
case 1:
{
lean_inc(v_v_4083_);
return v_v_4083_;
}
case 2:
{
v_t_4079_ = v_r_4085_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_inc(v_fallback_4081_);
return v_fallback_4081_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__5___redArg___boxed(lean_object* v_t_4096_, lean_object* v_k_4097_, lean_object* v_fallback_4098_){
_start:
{
lean_object* v_res_4099_; 
v_res_4099_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__5___redArg(v_t_4096_, v_k_4097_, v_fallback_4098_);
lean_dec(v_fallback_4098_);
lean_dec_ref(v_k_4097_);
lean_dec(v_t_4096_);
return v_res_4099_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__7(lean_object* v___x_4100_, lean_object* v_as_4101_, size_t v_sz_4102_, size_t v_i_4103_, lean_object* v_b_4104_, lean_object* v___y_4105_, lean_object* v___y_4106_){
_start:
{
uint8_t v___x_4108_; 
v___x_4108_ = lean_usize_dec_lt(v_i_4103_, v_sz_4102_);
if (v___x_4108_ == 0)
{
lean_object* v___x_4109_; 
lean_dec(v___x_4100_);
v___x_4109_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4109_, 0, v_b_4104_);
return v___x_4109_;
}
else
{
lean_object* v_a_4110_; lean_object* v_fst_4111_; lean_object* v___x_4113_; uint8_t v_isShared_4114_; uint8_t v_isSharedCheck_4139_; 
v_a_4110_ = lean_array_uget(v_as_4101_, v_i_4103_);
v_fst_4111_ = lean_ctor_get(v_a_4110_, 0);
v_isSharedCheck_4139_ = !lean_is_exclusive(v_a_4110_);
if (v_isSharedCheck_4139_ == 0)
{
lean_object* v_unused_4140_; 
v_unused_4140_ = lean_ctor_get(v_a_4110_, 1);
lean_dec(v_unused_4140_);
v___x_4113_ = v_a_4110_;
v_isShared_4114_ = v_isSharedCheck_4139_;
goto v_resetjp_4112_;
}
else
{
lean_inc(v_fst_4111_);
lean_dec(v_a_4110_);
v___x_4113_ = lean_box(0);
v_isShared_4114_ = v_isSharedCheck_4139_;
goto v_resetjp_4112_;
}
v_resetjp_4112_:
{
lean_object* v___x_4115_; lean_object* v___x_4116_; 
v___x_4115_ = lean_unsigned_to_nat(0u);
lean_inc(v_fst_4111_);
v___x_4116_ = l_Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0(v_fst_4111_, v___y_4105_, v___y_4106_);
if (lean_ptr_tag(v___x_4116_) == 0)
{
lean_object* v_a_4117_; lean_object* v___y_4119_; 
v_a_4117_ = lean_ctor_get(v___x_4116_, 0);
lean_inc(v_a_4117_);
lean_dec_ref_known(v___x_4116_, 1);
if (!lean_is_scalar(v_a_4117_))
{
lean_object* v_val_4130_; 
v_val_4130_ = lean_ctor_get(v_a_4117_, 0);
lean_inc(v_val_4130_);
lean_dec_ref_known(v_a_4117_, 1);
v___y_4119_ = v_val_4130_;
goto v___jp_4118_;
}
else
{
lean_inc(v___x_4100_);
v___y_4119_ = v___x_4100_;
goto v___jp_4118_;
}
v___jp_4118_:
{
lean_object* v___x_4121_; 
if (v_isShared_4114_ == 0)
{
lean_ctor_set(v___x_4113_, 1, v_fst_4111_);
lean_ctor_set(v___x_4113_, 0, v___y_4119_);
v___x_4121_ = v___x_4113_;
goto v_reusejp_4120_;
}
else
{
lean_object* v_reuseFailAlloc_4129_; 
v_reuseFailAlloc_4129_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4129_, 0, v___y_4119_);
lean_ctor_set(v_reuseFailAlloc_4129_, 1, v_fst_4111_);
v___x_4121_ = v_reuseFailAlloc_4129_;
goto v_reusejp_4120_;
}
v_reusejp_4120_:
{
lean_object* v___x_4122_; lean_object* v___x_4123_; lean_object* v___x_4124_; lean_object* v___x_4125_; size_t v___x_4126_; size_t v___x_4127_; 
v___x_4122_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__5___redArg(v_b_4104_, v___x_4121_, v___x_4115_);
v___x_4123_ = lean_unsigned_to_nat(1u);
v___x_4124_ = lean_nat_add(v___x_4122_, v___x_4123_);
lean_dec(v___x_4122_);
v___x_4125_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__6___redArg(v___x_4121_, v___x_4124_, v_b_4104_);
v___x_4126_ = ((size_t)1ULL);
v___x_4127_ = lean_usize_add(v_i_4103_, v___x_4126_);
v_i_4103_ = v___x_4127_;
v_b_4104_ = v___x_4125_;
goto _start;
}
}
}
else
{
lean_object* v_a_4131_; lean_object* v___x_4133_; uint8_t v_isShared_4134_; uint8_t v_isSharedCheck_4138_; 
lean_del_object(v___x_4113_);
lean_dec(v_fst_4111_);
lean_dec(v_b_4104_);
lean_dec(v___x_4100_);
v_a_4131_ = lean_ctor_get(v___x_4116_, 0);
v_isSharedCheck_4138_ = !lean_is_exclusive(v___x_4116_);
if (v_isSharedCheck_4138_ == 0)
{
v___x_4133_ = v___x_4116_;
v_isShared_4134_ = v_isSharedCheck_4138_;
goto v_resetjp_4132_;
}
else
{
lean_inc(v_a_4131_);
lean_dec(v___x_4116_);
v___x_4133_ = lean_box(0);
v_isShared_4134_ = v_isSharedCheck_4138_;
goto v_resetjp_4132_;
}
v_resetjp_4132_:
{
lean_object* v___x_4136_; 
if (v_isShared_4134_ == 0)
{
v___x_4136_ = v___x_4133_;
goto v_reusejp_4135_;
}
else
{
lean_object* v_reuseFailAlloc_4137_; 
v_reuseFailAlloc_4137_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4137_, 0, v_a_4131_);
v___x_4136_ = v_reuseFailAlloc_4137_;
goto v_reusejp_4135_;
}
v_reusejp_4135_:
{
return v___x_4136_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__7___boxed(lean_object* v___x_4141_, lean_object* v_as_4142_, lean_object* v_sz_4143_, lean_object* v_i_4144_, lean_object* v_b_4145_, lean_object* v___y_4146_, lean_object* v___y_4147_, lean_object* v___y_4148_){
_start:
{
size_t v_sz_boxed_4149_; size_t v_i_boxed_4150_; lean_object* v_res_4151_; 
v_sz_boxed_4149_ = lean_unbox_usize(v_sz_4143_);
lean_dec(v_sz_4143_);
v_i_boxed_4150_ = lean_unbox_usize(v_i_4144_);
lean_dec(v_i_4144_);
v_res_4151_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__7(v___x_4141_, v_as_4142_, v_sz_boxed_4149_, v_i_boxed_4150_, v_b_4145_, v___y_4146_, v___y_4147_);
lean_dec(v___y_4147_);
lean_dec_ref(v___y_4146_);
lean_dec_ref(v_as_4142_);
return v_res_4151_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__8___redArg(lean_object* v_fst_4152_, lean_object* v_init_4153_, lean_object* v_x_4154_){
_start:
{
if (!lean_is_scalar(v_x_4154_))
{
lean_object* v_k_4156_; lean_object* v_v_4157_; lean_object* v_l_4158_; lean_object* v_r_4159_; uint8_t v___x_4160_; lean_object* v___x_4161_; lean_object* v_a_4162_; lean_object* v_a_4163_; lean_object* v_fst_4164_; lean_object* v_snd_4165_; lean_object* v___x_4167_; uint8_t v_isShared_4168_; uint8_t v_isSharedCheck_4179_; 
v_k_4156_ = lean_ctor_get(v_x_4154_, 1);
lean_inc(v_k_4156_);
v_v_4157_ = lean_ctor_get(v_x_4154_, 2);
lean_inc(v_v_4157_);
v_l_4158_ = lean_ctor_get(v_x_4154_, 3);
lean_inc(v_l_4158_);
v_r_4159_ = lean_ctor_get(v_x_4154_, 4);
lean_inc(v_r_4159_);
lean_dec_ref_known(v_x_4154_, 5);
v___x_4160_ = 1;
lean_inc_ref(v_fst_4152_);
v___x_4161_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__8___redArg(v_fst_4152_, v_init_4153_, v_l_4158_);
v_a_4162_ = lean_ctor_get(v___x_4161_, 0);
lean_inc(v_a_4162_);
lean_dec_ref(v___x_4161_);
v_a_4163_ = lean_ctor_get(v_a_4162_, 0);
lean_inc(v_a_4163_);
lean_dec(v_a_4162_);
v_fst_4164_ = lean_ctor_get(v_k_4156_, 0);
v_snd_4165_ = lean_ctor_get(v_k_4156_, 1);
v_isSharedCheck_4179_ = !lean_is_exclusive(v_k_4156_);
if (v_isSharedCheck_4179_ == 0)
{
v___x_4167_ = v_k_4156_;
v_isShared_4168_ = v_isSharedCheck_4179_;
goto v_resetjp_4166_;
}
else
{
lean_inc(v_snd_4165_);
lean_inc(v_fst_4164_);
lean_dec(v_k_4156_);
v___x_4167_ = lean_box(0);
v_isShared_4168_ = v_isSharedCheck_4179_;
goto v_resetjp_4166_;
}
v_resetjp_4166_:
{
lean_object* v_optName_4169_; lean_object* v___x_4170_; lean_object* v___x_4172_; 
v_optName_4169_ = lean_ctor_get(v_fst_4152_, 1);
lean_inc(v_optName_4169_);
v___x_4170_ = l_Lean_Name_toString(v_optName_4169_, v___x_4160_);
if (v_isShared_4168_ == 0)
{
lean_ctor_set_tag(v___x_4167_, 1);
v___x_4172_ = v___x_4167_;
goto v_reusejp_4171_;
}
else
{
lean_object* v_reuseFailAlloc_4178_; 
v_reuseFailAlloc_4178_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4178_, 0, v_fst_4164_);
lean_ctor_set(v_reuseFailAlloc_4178_, 1, v_snd_4165_);
v___x_4172_ = v_reuseFailAlloc_4178_;
goto v_reusejp_4171_;
}
v_reusejp_4171_:
{
double v___x_4173_; lean_object* v___x_4174_; lean_object* v___x_4175_; lean_object* v___x_4176_; 
v___x_4173_ = lean_float_of_nat(v_v_4157_);
lean_dec(v_v_4157_);
v___x_4174_ = lean_alloc_ctor(0, 0, 8);
lean_ctor_set_float(v___x_4174_, 0, v___x_4173_);
v___x_4175_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4175_, 0, v___x_4170_);
lean_ctor_set(v___x_4175_, 1, v___x_4172_);
lean_ctor_set(v___x_4175_, 2, v___x_4174_);
v___x_4176_ = lean_array_push(v_a_4163_, v___x_4175_);
v_init_4153_ = v___x_4176_;
v_x_4154_ = v_r_4159_;
goto _start;
}
}
}
else
{
lean_object* v___x_4180_; lean_object* v___x_4181_; 
lean_dec_ref(v_fst_4152_);
v___x_4180_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4180_, 0, v_init_4153_);
v___x_4181_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4181_, 0, v___x_4180_);
return v___x_4181_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__8___redArg___boxed(lean_object* v_fst_4182_, lean_object* v_init_4183_, lean_object* v_x_4184_, lean_object* v___y_4185_){
_start:
{
lean_object* v_res_4186_; 
v_res_4186_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__8___redArg(v_fst_4182_, v_init_4183_, v_x_4184_);
return v_res_4186_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__9(lean_object* v___x_4187_, lean_object* v_as_4188_, size_t v_sz_4189_, size_t v_i_4190_, lean_object* v_b_4191_, lean_object* v___y_4192_, lean_object* v___y_4193_){
_start:
{
lean_object* v_a_4196_; uint8_t v___x_4200_; 
v___x_4200_ = lean_usize_dec_lt(v_i_4190_, v_sz_4189_);
if (v___x_4200_ == 0)
{
lean_object* v___x_4201_; 
lean_dec(v___x_4187_);
v___x_4201_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4201_, 0, v_b_4191_);
return v___x_4201_;
}
else
{
lean_object* v_a_4202_; lean_object* v_snd_4203_; lean_object* v_fst_4204_; lean_object* v_size_4205_; lean_object* v_buckets_4206_; lean_object* v___x_4207_; lean_object* v___y_4209_; lean_object* v___x_4233_; lean_object* v___x_4234_; lean_object* v___x_4235_; uint8_t v___x_4236_; 
v_a_4202_ = lean_array_uget_borrowed(v_as_4188_, v_i_4190_);
v_snd_4203_ = lean_ctor_get(v_a_4202_, 1);
v_fst_4204_ = lean_ctor_get(v_a_4202_, 0);
v_size_4205_ = lean_ctor_get(v_snd_4203_, 0);
v_buckets_4206_ = lean_ctor_get(v_snd_4203_, 1);
v___x_4207_ = lean_box(1);
v___x_4233_ = lean_mk_empty_array_with_capacity(v_size_4205_);
v___x_4234_ = lean_unsigned_to_nat(0u);
v___x_4235_ = lean_array_get_size(v_buckets_4206_);
v___x_4236_ = lean_nat_dec_lt(v___x_4234_, v___x_4235_);
if (v___x_4236_ == 0)
{
v___y_4209_ = v___x_4233_;
goto v___jp_4208_;
}
else
{
size_t v___x_4237_; size_t v___x_4238_; lean_object* v___x_4239_; 
v___x_4237_ = ((size_t)0ULL);
v___x_4238_ = lean_usize_of_nat(v___x_4235_);
v___x_4239_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__3(v_buckets_4206_, v___x_4237_, v___x_4238_, v___x_4233_);
v___y_4209_ = v___x_4239_;
goto v___jp_4208_;
}
v___jp_4208_:
{
size_t v_sz_4210_; size_t v___x_4211_; lean_object* v___x_4212_; 
v_sz_4210_ = lean_array_size(v___y_4209_);
v___x_4211_ = ((size_t)0ULL);
lean_inc(v___x_4187_);
v___x_4212_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__7(v___x_4187_, v___y_4209_, v_sz_4210_, v___x_4211_, v___x_4207_, v___y_4192_, v___y_4193_);
lean_dec_ref(v___y_4209_);
if (lean_ptr_tag(v___x_4212_) == 0)
{
lean_object* v_a_4213_; lean_object* v___x_4214_; 
v_a_4213_ = lean_ctor_get(v___x_4212_, 0);
lean_inc(v_a_4213_);
lean_dec_ref_known(v___x_4212_, 1);
lean_inc(v_fst_4204_);
v___x_4214_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__8___redArg(v_fst_4204_, v_b_4191_, v_a_4213_);
if (lean_ptr_tag(v___x_4214_) == 0)
{
lean_object* v_a_4215_; lean_object* v_a_4216_; 
v_a_4215_ = lean_ctor_get(v___x_4214_, 0);
lean_inc(v_a_4215_);
lean_dec_ref_known(v___x_4214_, 1);
v_a_4216_ = lean_ctor_get(v_a_4215_, 0);
lean_inc(v_a_4216_);
lean_dec(v_a_4215_);
v_a_4196_ = v_a_4216_;
goto v___jp_4195_;
}
else
{
lean_object* v_a_4217_; lean_object* v___x_4219_; uint8_t v_isShared_4220_; uint8_t v_isSharedCheck_4224_; 
lean_dec(v___x_4187_);
v_a_4217_ = lean_ctor_get(v___x_4214_, 0);
v_isSharedCheck_4224_ = !lean_is_exclusive(v___x_4214_);
if (v_isSharedCheck_4224_ == 0)
{
v___x_4219_ = v___x_4214_;
v_isShared_4220_ = v_isSharedCheck_4224_;
goto v_resetjp_4218_;
}
else
{
lean_inc(v_a_4217_);
lean_dec(v___x_4214_);
v___x_4219_ = lean_box(0);
v_isShared_4220_ = v_isSharedCheck_4224_;
goto v_resetjp_4218_;
}
v_resetjp_4218_:
{
lean_object* v___x_4222_; 
if (v_isShared_4220_ == 0)
{
v___x_4222_ = v___x_4219_;
goto v_reusejp_4221_;
}
else
{
lean_object* v_reuseFailAlloc_4223_; 
v_reuseFailAlloc_4223_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4223_, 0, v_a_4217_);
v___x_4222_ = v_reuseFailAlloc_4223_;
goto v_reusejp_4221_;
}
v_reusejp_4221_:
{
return v___x_4222_;
}
}
}
}
else
{
lean_object* v_a_4225_; lean_object* v___x_4227_; uint8_t v_isShared_4228_; uint8_t v_isSharedCheck_4232_; 
lean_dec_ref(v_b_4191_);
lean_dec(v___x_4187_);
v_a_4225_ = lean_ctor_get(v___x_4212_, 0);
v_isSharedCheck_4232_ = !lean_is_exclusive(v___x_4212_);
if (v_isSharedCheck_4232_ == 0)
{
v___x_4227_ = v___x_4212_;
v_isShared_4228_ = v_isSharedCheck_4232_;
goto v_resetjp_4226_;
}
else
{
lean_inc(v_a_4225_);
lean_dec(v___x_4212_);
v___x_4227_ = lean_box(0);
v_isShared_4228_ = v_isSharedCheck_4232_;
goto v_resetjp_4226_;
}
v_resetjp_4226_:
{
lean_object* v___x_4230_; 
if (v_isShared_4228_ == 0)
{
v___x_4230_ = v___x_4227_;
goto v_reusejp_4229_;
}
else
{
lean_object* v_reuseFailAlloc_4231_; 
v_reuseFailAlloc_4231_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4231_, 0, v_a_4225_);
v___x_4230_ = v_reuseFailAlloc_4231_;
goto v_reusejp_4229_;
}
v_reusejp_4229_:
{
return v___x_4230_;
}
}
}
}
}
v___jp_4195_:
{
size_t v___x_4197_; size_t v___x_4198_; 
v___x_4197_ = ((size_t)1ULL);
v___x_4198_ = lean_usize_add(v_i_4190_, v___x_4197_);
v_i_4190_ = v___x_4198_;
v_b_4191_ = v_a_4196_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__9___boxed(lean_object* v___x_4240_, lean_object* v_as_4241_, lean_object* v_sz_4242_, lean_object* v_i_4243_, lean_object* v_b_4244_, lean_object* v___y_4245_, lean_object* v___y_4246_, lean_object* v___y_4247_){
_start:
{
size_t v_sz_boxed_4248_; size_t v_i_boxed_4249_; lean_object* v_res_4250_; 
v_sz_boxed_4248_ = lean_unbox_usize(v_sz_4242_);
lean_dec(v_sz_4242_);
v_i_boxed_4249_ = lean_unbox_usize(v_i_4243_);
lean_dec(v_i_4243_);
v_res_4250_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__9(v___x_4240_, v_as_4241_, v_sz_boxed_4248_, v_i_boxed_4249_, v_b_4244_, v___y_4245_, v___y_4246_);
lean_dec(v___y_4246_);
lean_dec_ref(v___y_4245_);
lean_dec_ref(v_as_4241_);
return v_res_4250_;
}
}
static lean_object* _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___closed__5(void){
_start:
{
lean_object* v___x_4257_; lean_object* v___x_4258_; lean_object* v___x_4259_; 
v___x_4257_ = l_Lean_maxRecDepth;
v___x_4258_ = l_Lean_Options_empty;
v___x_4259_ = l_Lean_Option_get___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__2(v___x_4258_, v___x_4257_);
return v___x_4259_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters(lean_object* v_args_4260_, lean_object* v_linterOpts_4261_, lean_object* v_sp_4262_, lean_object* v_env_4263_, lean_object* v_mod_4264_){
_start:
{
lean_object* v_a_4267_; lean_object* v_msg_4271_; lean_object* v_a_4276_; lean_object* v___x_4290_; lean_object* v___x_4291_; lean_object* v___x_4292_; lean_object* v___x_4293_; lean_object* v___x_4294_; lean_object* v___x_4295_; lean_object* v___x_4296_; lean_object* v___x_4297_; lean_object* v___x_4298_; lean_object* v___x_4299_; lean_object* v___x_4300_; uint16_t v___x_4301_; uint8_t v___x_4302_; uint8_t v___x_4303_; lean_object* v___x_4304_; lean_object* v___x_4305_; lean_object* v___x_4306_; lean_object* v___x_4307_; lean_object* v___x_4308_; lean_object* v___x_4309_; lean_object* v___x_4310_; lean_object* v___x_4311_; uint8_t v___x_4312_; lean_object* v___x_4313_; lean_object* v___x_4314_; lean_object* v___x_4315_; lean_object* v___x_4316_; lean_object* v_a_4318_; lean_object* v___y_4322_; lean_object* v___y_4325_; lean_object* v___y_4326_; lean_object* v___y_4327_; lean_object* v___y_4328_; uint8_t v___y_4329_; lean_object* v___y_4330_; uint8_t v___y_4331_; uint8_t v___y_4332_; lean_object* v___y_4408_; lean_object* v___y_4409_; uint8_t v___y_4410_; lean_object* v___y_4411_; lean_object* v___y_4412_; uint8_t v___y_4413_; lean_object* v___y_4423_; lean_object* v___y_4424_; uint8_t v___y_4425_; lean_object* v___y_4426_; lean_object* v___y_4427_; lean_object* v_fileName_4459_; lean_object* v_fileMap_4460_; lean_object* v_currNamespace_4461_; lean_object* v_openDecls_4462_; lean_object* v_initHeartbeats_4463_; lean_object* v_maxHeartbeats_4464_; lean_object* v_quotContext_4465_; lean_object* v_currMacroScope_4466_; lean_object* v_cancelTk_x3f_4467_; lean_object* v_inheritedTraceOptions_4468_; lean_object* v_currRecDepth_4469_; lean_object* v_ref_4470_; uint8_t v_suppressElabErrors_4471_; uint8_t v_checkDeprecated_4472_; uint8_t v_isRecordingDeps_4473_; lean_object* v___x_4491_; lean_object* v___x_4492_; lean_object* v___x_4493_; uint8_t v___y_4495_; lean_object* v_env_4516_; uint8_t v___x_4517_; uint8_t v___x_4518_; 
v___x_4290_ = l_Lean_Name_getRoot(v_mod_4264_);
v___x_4291_ = ((lean_object*)(l_Lake_BuiltinLint_instInhabitedExceptionRecord_default___closed__0));
v___x_4292_ = l_Lean_instInhabitedFileMap_default;
v___x_4293_ = l_Lean_Options_empty;
v___x_4294_ = lean_box(0);
v___x_4295_ = lean_box(0);
v___x_4296_ = lean_unsigned_to_nat(0u);
v___x_4297_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__5, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__5_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__5);
v___x_4298_ = l_Lean_firstFrontendMacroScope;
v___x_4299_ = lean_box(0);
v___x_4300_ = lean_box(0);
v___x_4301_ = lean_uint16_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__6, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__6_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__6);
v___x_4302_ = 0;
v___x_4303_ = 0;
v___x_4304_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__7, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__7_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__7);
v___x_4305_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__10));
v___x_4306_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__11));
v___x_4307_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__14, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__14_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__14);
v___x_4308_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__17, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__17_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__17);
v___x_4309_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__6___closed__0));
v___x_4310_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__18, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__18_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__18);
v___x_4311_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__19, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__19_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__19);
v___x_4312_ = 1;
v___x_4313_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__20, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__20_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__20);
v___x_4314_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_4314_, 0, v_env_4263_);
lean_ctor_set(v___x_4314_, 1, v___x_4304_);
lean_ctor_set(v___x_4314_, 2, v___x_4305_);
lean_ctor_set(v___x_4314_, 3, v___x_4306_);
lean_ctor_set(v___x_4314_, 4, v___x_4307_);
lean_ctor_set(v___x_4314_, 5, v___x_4308_);
lean_ctor_set(v___x_4314_, 6, v___x_4310_);
lean_ctor_set(v___x_4314_, 7, v___x_4311_);
lean_ctor_set(v___x_4314_, 8, v___x_4313_);
lean_ctor_set(v___x_4314_, 9, v___x_4309_);
v___x_4315_ = lean_io_get_num_heartbeats();
v___x_4316_ = lean_st_mk_ref(v___x_4314_);
v___x_4491_ = l_Lean_inheritedTraceOptions;
v___x_4492_ = lean_st_ref_get(v___x_4491_);
v___x_4493_ = lean_st_ref_get(v___x_4316_);
v_env_4516_ = lean_ctor_get(v___x_4493_, 0);
lean_inc_ref(v_env_4516_);
lean_dec(v___x_4493_);
v___x_4517_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_4516_);
lean_dec_ref(v_env_4516_);
v___x_4518_ = lean_uint8_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__22, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__22_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__22);
if (v___x_4518_ == 0)
{
if (v___x_4517_ == 0)
{
v___y_4495_ = v___x_4312_;
goto v___jp_4494_;
}
else
{
v_fileName_4459_ = v___x_4291_;
v_fileMap_4460_ = v___x_4292_;
v_currNamespace_4461_ = v___x_4294_;
v_openDecls_4462_ = v___x_4295_;
v_initHeartbeats_4463_ = v___x_4315_;
v_maxHeartbeats_4464_ = v___x_4297_;
v_quotContext_4465_ = v___x_4294_;
v_currMacroScope_4466_ = v___x_4298_;
v_cancelTk_x3f_4467_ = v___x_4299_;
v_inheritedTraceOptions_4468_ = v___x_4492_;
v_currRecDepth_4469_ = v___x_4296_;
v_ref_4470_ = v___x_4300_;
v_suppressElabErrors_4471_ = v___x_4302_;
v_checkDeprecated_4472_ = v___x_4303_;
v_isRecordingDeps_4473_ = v___x_4302_;
goto v___jp_4458_;
}
}
else
{
if (v___x_4517_ == 0)
{
v_fileName_4459_ = v___x_4291_;
v_fileMap_4460_ = v___x_4292_;
v_currNamespace_4461_ = v___x_4294_;
v_openDecls_4462_ = v___x_4295_;
v_initHeartbeats_4463_ = v___x_4315_;
v_maxHeartbeats_4464_ = v___x_4297_;
v_quotContext_4465_ = v___x_4294_;
v_currMacroScope_4466_ = v___x_4298_;
v_cancelTk_x3f_4467_ = v___x_4299_;
v_inheritedTraceOptions_4468_ = v___x_4492_;
v_currRecDepth_4469_ = v___x_4296_;
v_ref_4470_ = v___x_4300_;
v_suppressElabErrors_4471_ = v___x_4302_;
v_checkDeprecated_4472_ = v___x_4303_;
v_isRecordingDeps_4473_ = v___x_4302_;
goto v___jp_4458_;
}
else
{
v___y_4495_ = v___x_4302_;
goto v___jp_4494_;
}
}
v___jp_4266_:
{
lean_object* v___x_4268_; lean_object* v___x_4269_; 
v___x_4268_ = lean_mk_io_user_error(v_a_4267_);
v___x_4269_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4269_, 0, v___x_4268_);
return v___x_4269_;
}
v___jp_4270_:
{
lean_object* v___x_4272_; lean_object* v___x_4273_; lean_object* v___x_4274_; 
v___x_4272_ = l_Lean_MessageData_toString(v_msg_4271_);
v___x_4273_ = lean_mk_io_user_error(v___x_4272_);
v___x_4274_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4274_, 0, v___x_4273_);
return v___x_4274_;
}
v___jp_4275_:
{
if (lean_ptr_tag(v_a_4276_) == 0)
{
lean_object* v_msg_4277_; 
v_msg_4277_ = lean_ctor_get(v_a_4276_, 1);
lean_inc_ref(v_msg_4277_);
lean_dec_ref_known(v_a_4276_, 2);
v_msg_4271_ = v_msg_4277_;
goto v___jp_4270_;
}
else
{
lean_object* v_id_4278_; lean_object* v___x_4279_; 
v_id_4278_ = lean_ctor_get(v_a_4276_, 0);
lean_inc(v_id_4278_);
lean_dec_ref_known(v_a_4276_, 2);
v___x_4279_ = l_Lean_InternalExceptionId_getName(v_id_4278_);
if (lean_ptr_tag(v___x_4279_) == 0)
{
lean_object* v_a_4280_; lean_object* v___x_4281_; uint8_t v___x_4282_; lean_object* v___x_4283_; lean_object* v___x_4284_; 
lean_dec(v_id_4278_);
v_a_4280_ = lean_ctor_get(v___x_4279_, 0);
lean_inc(v_a_4280_);
lean_dec_ref_known(v___x_4279_, 1);
v___x_4281_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__0));
v___x_4282_ = 1;
v___x_4283_ = l_Lean_Name_toString(v_a_4280_, v___x_4282_);
v___x_4284_ = lean_string_append(v___x_4281_, v___x_4283_);
lean_dec_ref(v___x_4283_);
v_a_4267_ = v___x_4284_;
goto v___jp_4266_;
}
else
{
lean_object* v___x_4285_; lean_object* v___x_4286_; lean_object* v___x_4287_; lean_object* v___x_4288_; lean_object* v___x_4289_; 
lean_dec_ref_known(v___x_4279_, 1);
v___x_4285_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__1));
v___x_4286_ = l_Nat_reprFast(v_id_4278_);
lean_dec(v_id_4278_);
v___x_4287_ = lean_string_append(v___x_4285_, v___x_4286_);
lean_dec_ref(v___x_4286_);
v___x_4288_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__2));
v___x_4289_ = lean_string_append(v___x_4287_, v___x_4288_);
v_a_4267_ = v___x_4289_;
goto v___jp_4266_;
}
}
}
v___jp_4317_:
{
lean_object* v___x_4319_; lean_object* v___x_4320_; 
v___x_4319_ = lean_st_ref_get(v___x_4316_);
lean_dec(v___x_4316_);
lean_dec(v___x_4319_);
v___x_4320_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4320_, 0, v_a_4318_);
return v___x_4320_;
}
v___jp_4321_:
{
lean_object* v_a_4323_; 
v_a_4323_ = lean_ctor_get(v___y_4322_, 0);
lean_inc(v_a_4323_);
lean_dec_ref(v___y_4322_);
v_a_4318_ = v_a_4323_;
goto v___jp_4317_;
}
v___jp_4324_:
{
switch(v___y_4329_)
{
case 0:
{
lean_dec(v_sp_4262_);
if (v___y_4332_ == 0)
{
lean_object* v___x_4333_; lean_object* v___x_4334_; lean_object* v___x_4335_; lean_object* v___x_4336_; lean_object* v___x_4337_; lean_object* v___x_4338_; 
lean_dec_ref(v___y_4330_);
lean_dec_ref(v___y_4327_);
lean_dec_ref(v___y_4325_);
v___x_4333_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___closed__0));
v___x_4334_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_mod_4264_, v___x_4312_);
v___x_4335_ = lean_string_append(v___x_4333_, v___x_4334_);
lean_dec_ref(v___x_4334_);
v___x_4336_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___closed__1));
v___x_4337_ = lean_string_append(v___x_4335_, v___x_4336_);
v___x_4338_ = l_IO_println___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__13(v___x_4337_);
if (lean_ptr_tag(v___x_4338_) == 0)
{
lean_object* v_a_4339_; lean_object* v___x_4340_; 
v_a_4339_ = lean_ctor_get(v___x_4338_, 0);
lean_inc(v_a_4339_);
lean_dec_ref_known(v___x_4338_, 1);
v___x_4340_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___lam__0(v___y_4332_, v_a_4339_, v___y_4326_, v___y_4328_);
lean_dec(v___y_4328_);
lean_dec_ref(v___y_4326_);
v___y_4322_ = v___x_4340_;
goto v___jp_4321_;
}
else
{
lean_object* v_a_4341_; lean_object* v___x_4343_; uint8_t v_isShared_4344_; uint8_t v_isSharedCheck_4350_; 
lean_dec(v___y_4328_);
lean_dec_ref(v___y_4326_);
lean_dec(v___x_4316_);
v_a_4341_ = lean_ctor_get(v___x_4338_, 0);
v_isSharedCheck_4350_ = !lean_is_exclusive(v___x_4338_);
if (v_isSharedCheck_4350_ == 0)
{
v___x_4343_ = v___x_4338_;
v_isShared_4344_ = v_isSharedCheck_4350_;
goto v_resetjp_4342_;
}
else
{
lean_inc(v_a_4341_);
lean_dec(v___x_4338_);
v___x_4343_ = lean_box(0);
v_isShared_4344_ = v_isSharedCheck_4350_;
goto v_resetjp_4342_;
}
v_resetjp_4342_:
{
lean_object* v___x_4345_; lean_object* v___x_4347_; 
v___x_4345_ = lean_io_error_to_string(v_a_4341_);
if (v_isShared_4344_ == 0)
{
lean_ctor_set_tag(v___x_4343_, 3);
lean_ctor_set(v___x_4343_, 0, v___x_4345_);
v___x_4347_ = v___x_4343_;
goto v_reusejp_4346_;
}
else
{
lean_object* v_reuseFailAlloc_4349_; 
v_reuseFailAlloc_4349_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4349_, 0, v___x_4345_);
v___x_4347_ = v_reuseFailAlloc_4349_;
goto v_reusejp_4346_;
}
v_reusejp_4346_:
{
lean_object* v___x_4348_; 
v___x_4348_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4348_, 0, v___x_4347_);
v_msg_4271_ = v___x_4348_;
goto v___jp_4270_;
}
}
}
}
else
{
lean_object* v___x_4351_; lean_object* v___x_4352_; lean_object* v___x_4353_; lean_object* v___x_4354_; lean_object* v___x_4355_; 
v___x_4351_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___closed__2));
v___x_4352_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_mod_4264_, v___y_4332_);
v___x_4353_ = lean_string_append(v___x_4351_, v___x_4352_);
lean_dec_ref(v___x_4352_);
v___x_4354_ = lean_array_get_size(v___y_4327_);
lean_dec_ref(v___y_4327_);
v___x_4355_ = l_Lean_Linter_EnvLinter_formatLinterResults(v___y_4330_, v___y_4325_, v___x_4312_, v___x_4353_, v___x_4354_, v___x_4312_, v___y_4326_, v___y_4328_);
lean_dec_ref(v___y_4325_);
if (lean_ptr_tag(v___x_4355_) == 0)
{
lean_object* v_a_4356_; lean_object* v___x_4358_; uint8_t v_isShared_4359_; uint8_t v_isSharedCheck_4376_; 
v_a_4356_ = lean_ctor_get(v___x_4355_, 0);
v_isSharedCheck_4376_ = !lean_is_exclusive(v___x_4355_);
if (v_isSharedCheck_4376_ == 0)
{
v___x_4358_ = v___x_4355_;
v_isShared_4359_ = v_isSharedCheck_4376_;
goto v_resetjp_4357_;
}
else
{
lean_inc(v_a_4356_);
lean_dec(v___x_4355_);
v___x_4358_ = lean_box(0);
v_isShared_4359_ = v_isSharedCheck_4376_;
goto v_resetjp_4357_;
}
v_resetjp_4357_:
{
lean_object* v___x_4360_; lean_object* v___x_4361_; 
v___x_4360_ = l_Lean_MessageData_toString(v_a_4356_);
v___x_4361_ = l_IO_print___at___00IO_println___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__13_spec__22(v___x_4360_);
if (lean_ptr_tag(v___x_4361_) == 0)
{
lean_object* v_a_4362_; lean_object* v___x_4363_; 
lean_del_object(v___x_4358_);
v_a_4362_ = lean_ctor_get(v___x_4361_, 0);
lean_inc(v_a_4362_);
lean_dec_ref_known(v___x_4361_, 1);
v___x_4363_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___lam__0(v___y_4332_, v_a_4362_, v___y_4326_, v___y_4328_);
lean_dec(v___y_4328_);
lean_dec_ref(v___y_4326_);
v___y_4322_ = v___x_4363_;
goto v___jp_4321_;
}
else
{
lean_object* v_a_4364_; lean_object* v___x_4366_; uint8_t v_isShared_4367_; uint8_t v_isSharedCheck_4375_; 
lean_dec(v___y_4328_);
lean_dec_ref(v___y_4326_);
lean_dec(v___x_4316_);
v_a_4364_ = lean_ctor_get(v___x_4361_, 0);
v_isSharedCheck_4375_ = !lean_is_exclusive(v___x_4361_);
if (v_isSharedCheck_4375_ == 0)
{
v___x_4366_ = v___x_4361_;
v_isShared_4367_ = v_isSharedCheck_4375_;
goto v_resetjp_4365_;
}
else
{
lean_inc(v_a_4364_);
lean_dec(v___x_4361_);
v___x_4366_ = lean_box(0);
v_isShared_4367_ = v_isSharedCheck_4375_;
goto v_resetjp_4365_;
}
v_resetjp_4365_:
{
lean_object* v___x_4368_; lean_object* v___x_4370_; 
v___x_4368_ = lean_io_error_to_string(v_a_4364_);
if (v_isShared_4367_ == 0)
{
lean_ctor_set_tag(v___x_4366_, 3);
lean_ctor_set(v___x_4366_, 0, v___x_4368_);
v___x_4370_ = v___x_4366_;
goto v_reusejp_4369_;
}
else
{
lean_object* v_reuseFailAlloc_4374_; 
v_reuseFailAlloc_4374_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4374_, 0, v___x_4368_);
v___x_4370_ = v_reuseFailAlloc_4374_;
goto v_reusejp_4369_;
}
v_reusejp_4369_:
{
lean_object* v___x_4372_; 
if (v_isShared_4359_ == 0)
{
lean_ctor_set(v___x_4358_, 0, v___x_4370_);
v___x_4372_ = v___x_4358_;
goto v_reusejp_4371_;
}
else
{
lean_object* v_reuseFailAlloc_4373_; 
v_reuseFailAlloc_4373_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4373_, 0, v___x_4370_);
v___x_4372_ = v_reuseFailAlloc_4373_;
goto v_reusejp_4371_;
}
v_reusejp_4371_:
{
v_msg_4271_ = v___x_4372_;
goto v___jp_4270_;
}
}
}
}
}
}
else
{
lean_object* v_a_4377_; 
lean_dec(v___y_4328_);
lean_dec_ref(v___y_4326_);
lean_dec(v___x_4316_);
v_a_4377_ = lean_ctor_get(v___x_4355_, 0);
lean_inc(v_a_4377_);
lean_dec_ref_known(v___x_4355_, 1);
v_a_4276_ = v_a_4377_;
goto v___jp_4275_;
}
}
}
case 1:
{
lean_object* v___x_4378_; lean_object* v_env_4379_; lean_object* v___x_4380_; lean_object* v___x_4381_; lean_object* v___x_4382_; size_t v_sz_4383_; size_t v___x_4384_; lean_object* v___x_4385_; 
lean_dec_ref(v___y_4327_);
lean_dec_ref(v___y_4325_);
lean_dec(v_mod_4264_);
v___x_4378_ = lean_st_ref_get(v___y_4328_);
v_env_4379_ = lean_ctor_get(v___x_4378_, 0);
lean_inc_ref(v_env_4379_);
lean_dec(v___x_4378_);
v___x_4380_ = l_Lean_Environment_mainModule(v_env_4379_);
lean_dec_ref(v_env_4379_);
v___x_4381_ = lean_box(v___y_4331_);
v___x_4382_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4382_, 0, v___x_4309_);
lean_ctor_set(v___x_4382_, 1, v___x_4381_);
v_sz_4383_ = lean_array_size(v___y_4330_);
v___x_4384_ = ((size_t)0ULL);
v___x_4385_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__4(v_sp_4262_, v___x_4380_, v___y_4330_, v_sz_4383_, v___x_4384_, v___x_4382_, v___y_4326_, v___y_4328_);
lean_dec(v___y_4328_);
lean_dec_ref(v___y_4326_);
lean_dec_ref(v___y_4330_);
if (lean_ptr_tag(v___x_4385_) == 0)
{
lean_object* v_a_4386_; lean_object* v_fst_4387_; lean_object* v_snd_4388_; lean_object* v___x_4389_; uint8_t v___x_4390_; 
v_a_4386_ = lean_ctor_get(v___x_4385_, 0);
lean_inc(v_a_4386_);
lean_dec_ref_known(v___x_4385_, 1);
v_fst_4387_ = lean_ctor_get(v_a_4386_, 0);
lean_inc(v_fst_4387_);
v_snd_4388_ = lean_ctor_get(v_a_4386_, 1);
lean_inc(v_snd_4388_);
lean_dec(v_a_4386_);
v___x_4389_ = lean_alloc_ctor(1, 1, 1);
lean_ctor_set(v___x_4389_, 0, v_fst_4387_);
v___x_4390_ = lean_unbox(v_snd_4388_);
lean_dec(v_snd_4388_);
lean_ctor_set_uint8(v___x_4389_, sizeof(void*)*1, v___x_4390_);
v_a_4318_ = v___x_4389_;
goto v___jp_4317_;
}
else
{
lean_object* v_a_4391_; 
lean_dec(v___x_4316_);
v_a_4391_ = lean_ctor_get(v___x_4385_, 0);
lean_inc(v_a_4391_);
lean_dec_ref_known(v___x_4385_, 1);
v_a_4276_ = v_a_4391_;
goto v___jp_4275_;
}
}
case 2:
{
lean_object* v___x_4392_; lean_object* v_env_4393_; lean_object* v___x_4394_; size_t v_sz_4395_; size_t v___x_4396_; lean_object* v___x_4397_; 
lean_dec_ref(v___y_4327_);
lean_dec_ref(v___y_4325_);
lean_dec(v_mod_4264_);
lean_dec(v_sp_4262_);
v___x_4392_ = lean_st_ref_get(v___y_4328_);
v_env_4393_ = lean_ctor_get(v___x_4392_, 0);
lean_inc_ref(v_env_4393_);
lean_dec(v___x_4392_);
v___x_4394_ = l_Lean_Environment_mainModule(v_env_4393_);
lean_dec_ref(v_env_4393_);
v_sz_4395_ = lean_array_size(v___y_4330_);
v___x_4396_ = ((size_t)0ULL);
v___x_4397_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__9(v___x_4394_, v___y_4330_, v_sz_4395_, v___x_4396_, v___x_4309_, v___y_4326_, v___y_4328_);
lean_dec(v___y_4328_);
lean_dec_ref(v___y_4326_);
lean_dec_ref(v___y_4330_);
if (lean_ptr_tag(v___x_4397_) == 0)
{
lean_object* v_a_4398_; lean_object* v___x_4400_; uint8_t v_isShared_4401_; uint8_t v_isSharedCheck_4405_; 
v_a_4398_ = lean_ctor_get(v___x_4397_, 0);
v_isSharedCheck_4405_ = !lean_is_exclusive(v___x_4397_);
if (v_isSharedCheck_4405_ == 0)
{
v___x_4400_ = v___x_4397_;
v_isShared_4401_ = v_isSharedCheck_4405_;
goto v_resetjp_4399_;
}
else
{
lean_inc(v_a_4398_);
lean_dec(v___x_4397_);
v___x_4400_ = lean_box(0);
v_isShared_4401_ = v_isSharedCheck_4405_;
goto v_resetjp_4399_;
}
v_resetjp_4399_:
{
lean_object* v___x_4403_; 
if (v_isShared_4401_ == 0)
{
lean_ctor_set_tag(v___x_4400_, 2);
v___x_4403_ = v___x_4400_;
goto v_reusejp_4402_;
}
else
{
lean_object* v_reuseFailAlloc_4404_; 
v_reuseFailAlloc_4404_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4404_, 0, v_a_4398_);
v___x_4403_ = v_reuseFailAlloc_4404_;
goto v_reusejp_4402_;
}
v_reusejp_4402_:
{
v_a_4318_ = v___x_4403_;
goto v___jp_4317_;
}
}
}
else
{
lean_object* v_a_4406_; 
lean_dec(v___x_4316_);
v_a_4406_ = lean_ctor_get(v___x_4397_, 0);
lean_inc(v_a_4406_);
lean_dec_ref_known(v___x_4397_, 1);
v_a_4276_ = v_a_4406_;
goto v___jp_4275_;
}
}
default: LEAN_UNREACHABLE();
}
}
v___jp_4407_:
{
lean_object* v___x_4414_; 
lean_inc_ref(v___y_4412_);
v___x_4414_ = l_Lean_Linter_EnvLinter_lintCore(v___y_4409_, v___y_4412_, v___y_4408_, v___y_4411_);
if (lean_ptr_tag(v___x_4414_) == 0)
{
lean_object* v_a_4415_; lean_object* v___x_4416_; uint8_t v___x_4417_; 
v_a_4415_ = lean_ctor_get(v___x_4414_, 0);
lean_inc(v_a_4415_);
lean_dec_ref_known(v___x_4414_, 1);
v___x_4416_ = lean_array_get_size(v_a_4415_);
v___x_4417_ = lean_nat_dec_lt(v___x_4296_, v___x_4416_);
if (v___x_4417_ == 0)
{
v___y_4325_ = v___y_4409_;
v___y_4326_ = v___y_4408_;
v___y_4327_ = v___y_4412_;
v___y_4328_ = v___y_4411_;
v___y_4329_ = v___y_4410_;
v___y_4330_ = v_a_4415_;
v___y_4331_ = v___y_4413_;
v___y_4332_ = v___x_4417_;
goto v___jp_4324_;
}
else
{
if (v___x_4417_ == 0)
{
v___y_4325_ = v___y_4409_;
v___y_4326_ = v___y_4408_;
v___y_4327_ = v___y_4412_;
v___y_4328_ = v___y_4411_;
v___y_4329_ = v___y_4410_;
v___y_4330_ = v_a_4415_;
v___y_4331_ = v___y_4413_;
v___y_4332_ = v___x_4417_;
goto v___jp_4324_;
}
else
{
size_t v___x_4418_; size_t v___x_4419_; uint8_t v___x_4420_; 
v___x_4418_ = ((size_t)0ULL);
v___x_4419_ = lean_usize_of_nat(v___x_4416_);
v___x_4420_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__10(v___y_4413_, v_a_4415_, v___x_4418_, v___x_4419_);
v___y_4325_ = v___y_4409_;
v___y_4326_ = v___y_4408_;
v___y_4327_ = v___y_4412_;
v___y_4328_ = v___y_4411_;
v___y_4329_ = v___y_4410_;
v___y_4330_ = v_a_4415_;
v___y_4331_ = v___y_4413_;
v___y_4332_ = v___x_4420_;
goto v___jp_4324_;
}
}
}
else
{
lean_object* v_a_4421_; 
lean_dec_ref(v___y_4412_);
lean_dec(v___y_4411_);
lean_dec_ref(v___y_4409_);
lean_dec_ref(v___y_4408_);
lean_dec(v___x_4316_);
lean_dec(v_mod_4264_);
lean_dec(v_sp_4262_);
v_a_4421_ = lean_ctor_get(v___x_4414_, 0);
lean_inc(v_a_4421_);
lean_dec_ref_known(v___x_4414_, 1);
v_a_4276_ = v_a_4421_;
goto v___jp_4275_;
}
}
v___jp_4422_:
{
lean_object* v___x_4428_; 
v___x_4428_ = l_Lean_Linter_EnvLinter_getEnvLinters(v___y_4427_, v___y_4424_, v___y_4426_);
lean_dec(v___y_4427_);
if (lean_ptr_tag(v___x_4428_) == 0)
{
lean_object* v_a_4429_; lean_object* v___x_4431_; uint8_t v_isShared_4432_; uint8_t v_isSharedCheck_4456_; 
v_a_4429_ = lean_ctor_get(v___x_4428_, 0);
v_isSharedCheck_4456_ = !lean_is_exclusive(v___x_4428_);
if (v_isSharedCheck_4456_ == 0)
{
v___x_4431_ = v___x_4428_;
v_isShared_4432_ = v_isSharedCheck_4456_;
goto v_resetjp_4430_;
}
else
{
lean_inc(v_a_4429_);
lean_dec(v___x_4428_);
v___x_4431_ = lean_box(0);
v_isShared_4432_ = v_isSharedCheck_4456_;
goto v_resetjp_4430_;
}
v_resetjp_4430_:
{
lean_object* v___x_4433_; uint8_t v___x_4434_; 
v___x_4433_ = lean_array_get_size(v_a_4429_);
v___x_4434_ = lean_nat_dec_eq(v___x_4433_, v___x_4296_);
if (v___x_4434_ == 0)
{
lean_del_object(v___x_4431_);
v___y_4408_ = v___y_4424_;
v___y_4409_ = v___y_4423_;
v___y_4410_ = v___y_4425_;
v___y_4411_ = v___y_4426_;
v___y_4412_ = v_a_4429_;
v___y_4413_ = v___x_4434_;
goto v___jp_4407_;
}
else
{
uint8_t v___x_4435_; uint8_t v___x_4436_; 
v___x_4435_ = 0;
v___x_4436_ = l_Lake_BuiltinLint_instBEqMode_beq(v___y_4425_, v___x_4435_);
if (v___x_4436_ == 0)
{
lean_del_object(v___x_4431_);
v___y_4408_ = v___y_4424_;
v___y_4409_ = v___y_4423_;
v___y_4410_ = v___y_4425_;
v___y_4411_ = v___y_4426_;
v___y_4412_ = v_a_4429_;
v___y_4413_ = v___x_4436_;
goto v___jp_4407_;
}
else
{
lean_object* v___x_4437_; lean_object* v___x_4438_; lean_object* v___x_4439_; lean_object* v___x_4440_; lean_object* v___x_4441_; lean_object* v___x_4442_; 
lean_dec(v_a_4429_);
lean_dec(v___y_4426_);
lean_dec_ref(v___y_4424_);
lean_dec_ref(v___y_4423_);
lean_dec(v_sp_4262_);
v___x_4437_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___closed__3));
v___x_4438_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_mod_4264_, v___x_4436_);
v___x_4439_ = lean_string_append(v___x_4437_, v___x_4438_);
lean_dec_ref(v___x_4438_);
v___x_4440_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___closed__1));
v___x_4441_ = lean_string_append(v___x_4439_, v___x_4440_);
v___x_4442_ = l_IO_println___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__13(v___x_4441_);
if (lean_ptr_tag(v___x_4442_) == 0)
{
lean_object* v___x_4443_; 
lean_dec_ref_known(v___x_4442_, 1);
lean_del_object(v___x_4431_);
v___x_4443_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___closed__4));
v_a_4318_ = v___x_4443_;
goto v___jp_4317_;
}
else
{
lean_object* v_a_4444_; lean_object* v___x_4446_; uint8_t v_isShared_4447_; uint8_t v_isSharedCheck_4455_; 
lean_dec(v___x_4316_);
v_a_4444_ = lean_ctor_get(v___x_4442_, 0);
v_isSharedCheck_4455_ = !lean_is_exclusive(v___x_4442_);
if (v_isSharedCheck_4455_ == 0)
{
v___x_4446_ = v___x_4442_;
v_isShared_4447_ = v_isSharedCheck_4455_;
goto v_resetjp_4445_;
}
else
{
lean_inc(v_a_4444_);
lean_dec(v___x_4442_);
v___x_4446_ = lean_box(0);
v_isShared_4447_ = v_isSharedCheck_4455_;
goto v_resetjp_4445_;
}
v_resetjp_4445_:
{
lean_object* v___x_4448_; lean_object* v___x_4450_; 
v___x_4448_ = lean_io_error_to_string(v_a_4444_);
if (v_isShared_4447_ == 0)
{
lean_ctor_set_tag(v___x_4446_, 3);
lean_ctor_set(v___x_4446_, 0, v___x_4448_);
v___x_4450_ = v___x_4446_;
goto v_reusejp_4449_;
}
else
{
lean_object* v_reuseFailAlloc_4454_; 
v_reuseFailAlloc_4454_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4454_, 0, v___x_4448_);
v___x_4450_ = v_reuseFailAlloc_4454_;
goto v_reusejp_4449_;
}
v_reusejp_4449_:
{
lean_object* v___x_4452_; 
if (v_isShared_4432_ == 0)
{
lean_ctor_set(v___x_4431_, 0, v___x_4450_);
v___x_4452_ = v___x_4431_;
goto v_reusejp_4451_;
}
else
{
lean_object* v_reuseFailAlloc_4453_; 
v_reuseFailAlloc_4453_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4453_, 0, v___x_4450_);
v___x_4452_ = v_reuseFailAlloc_4453_;
goto v_reusejp_4451_;
}
v_reusejp_4451_:
{
v_msg_4271_ = v___x_4452_;
goto v___jp_4270_;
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
lean_object* v_a_4457_; 
lean_dec(v___y_4426_);
lean_dec_ref(v___y_4424_);
lean_dec_ref(v___y_4423_);
lean_dec(v___x_4316_);
lean_dec(v_mod_4264_);
lean_dec(v_sp_4262_);
v_a_4457_ = lean_ctor_get(v___x_4428_, 0);
lean_inc(v_a_4457_);
lean_dec_ref_known(v___x_4428_, 1);
v_a_4276_ = v_a_4457_;
goto v___jp_4275_;
}
}
v___jp_4458_:
{
lean_object* v___x_4474_; lean_object* v___x_4475_; lean_object* v___x_4476_; lean_object* v___x_4477_; 
v___x_4474_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___closed__5, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___closed__5_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___closed__5);
lean_inc(v_currMacroScope_4466_);
lean_inc(v_quotContext_4465_);
lean_inc(v_maxHeartbeats_4464_);
lean_inc(v_openDecls_4462_);
lean_inc(v_currNamespace_4461_);
lean_inc_ref(v_fileMap_4460_);
lean_inc_ref(v_fileName_4459_);
v___x_4475_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_4475_, 0, v_fileName_4459_);
lean_ctor_set(v___x_4475_, 1, v_fileMap_4460_);
lean_ctor_set(v___x_4475_, 2, v___x_4293_);
lean_ctor_set(v___x_4475_, 3, v___x_4474_);
lean_ctor_set(v___x_4475_, 4, v_currNamespace_4461_);
lean_ctor_set(v___x_4475_, 5, v_openDecls_4462_);
lean_ctor_set(v___x_4475_, 6, v_initHeartbeats_4463_);
lean_ctor_set(v___x_4475_, 7, v_maxHeartbeats_4464_);
lean_ctor_set(v___x_4475_, 8, v_quotContext_4465_);
lean_ctor_set(v___x_4475_, 9, v_currMacroScope_4466_);
lean_ctor_set(v___x_4475_, 10, v_cancelTk_x3f_4467_);
lean_ctor_set(v___x_4475_, 11, v_inheritedTraceOptions_4468_);
lean_inc(v_ref_4470_);
v___x_4476_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_4476_, 0, v___x_4475_);
lean_ctor_set(v___x_4476_, 1, v_currRecDepth_4469_);
lean_ctor_set(v___x_4476_, 2, v_ref_4470_);
lean_ctor_set_uint16(v___x_4476_, sizeof(void*)*3, v___x_4301_);
lean_ctor_set_uint8(v___x_4476_, sizeof(void*)*3 + 2, v_suppressElabErrors_4471_);
lean_ctor_set_uint8(v___x_4476_, sizeof(void*)*3 + 3, v_checkDeprecated_4472_);
lean_ctor_set_uint8(v___x_4476_, sizeof(void*)*3 + 4, v_isRecordingDeps_4473_);
v___x_4477_ = l_Lean_Linter_EnvLinter_getDeclsInPackage___redArg(v___x_4290_, v___x_4316_);
lean_dec(v___x_4290_);
if (lean_ptr_tag(v___x_4477_) == 0)
{
uint8_t v_lintOnly_4478_; 
v_lintOnly_4478_ = lean_ctor_get_uint8(v_args_4260_, sizeof(void*)*4);
if (v_lintOnly_4478_ == 0)
{
lean_object* v_a_4479_; uint8_t v_mode_4480_; 
lean_dec_ref(v_linterOpts_4261_);
v_a_4479_ = lean_ctor_get(v___x_4477_, 0);
lean_inc(v_a_4479_);
lean_dec_ref_known(v___x_4477_, 1);
v_mode_4480_ = lean_ctor_get_uint8(v_args_4260_, sizeof(void*)*4 + 1);
lean_inc(v___x_4316_);
v___y_4423_ = v_a_4479_;
v___y_4424_ = v___x_4476_;
v___y_4425_ = v_mode_4480_;
v___y_4426_ = v___x_4316_;
v___y_4427_ = v___x_4299_;
goto v___jp_4422_;
}
else
{
lean_object* v_a_4481_; lean_object* v___x_4483_; uint8_t v_isShared_4484_; uint8_t v_isSharedCheck_4489_; 
v_a_4481_ = lean_ctor_get(v___x_4477_, 0);
v_isSharedCheck_4489_ = !lean_is_exclusive(v___x_4477_);
if (v_isSharedCheck_4489_ == 0)
{
v___x_4483_ = v___x_4477_;
v_isShared_4484_ = v_isSharedCheck_4489_;
goto v_resetjp_4482_;
}
else
{
lean_inc(v_a_4481_);
lean_dec(v___x_4477_);
v___x_4483_ = lean_box(0);
v_isShared_4484_ = v_isSharedCheck_4489_;
goto v_resetjp_4482_;
}
v_resetjp_4482_:
{
uint8_t v_mode_4485_; lean_object* v___x_4487_; 
v_mode_4485_ = lean_ctor_get_uint8(v_args_4260_, sizeof(void*)*4 + 1);
if (v_isShared_4484_ == 0)
{
lean_ctor_set_tag(v___x_4483_, 1);
lean_ctor_set(v___x_4483_, 0, v_linterOpts_4261_);
v___x_4487_ = v___x_4483_;
goto v_reusejp_4486_;
}
else
{
lean_object* v_reuseFailAlloc_4488_; 
v_reuseFailAlloc_4488_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4488_, 0, v_linterOpts_4261_);
v___x_4487_ = v_reuseFailAlloc_4488_;
goto v_reusejp_4486_;
}
v_reusejp_4486_:
{
lean_inc(v___x_4316_);
v___y_4423_ = v_a_4481_;
v___y_4424_ = v___x_4476_;
v___y_4425_ = v_mode_4485_;
v___y_4426_ = v___x_4316_;
v___y_4427_ = v___x_4487_;
goto v___jp_4422_;
}
}
}
}
else
{
lean_object* v_a_4490_; 
lean_dec_ref_known(v___x_4476_, 3);
lean_dec(v___x_4316_);
lean_dec(v_mod_4264_);
lean_dec(v_sp_4262_);
lean_dec_ref(v_linterOpts_4261_);
v_a_4490_ = lean_ctor_get(v___x_4477_, 0);
lean_inc(v_a_4490_);
lean_dec_ref_known(v___x_4477_, 1);
v_a_4276_ = v_a_4490_;
goto v___jp_4275_;
}
}
v___jp_4494_:
{
lean_object* v___x_4496_; lean_object* v_env_4497_; lean_object* v_nextMacroScope_4498_; lean_object* v_ngen_4499_; lean_object* v_auxDeclNGen_4500_; lean_object* v_traceState_4501_; lean_object* v_recordedDeps_4502_; lean_object* v_messages_4503_; lean_object* v_infoState_4504_; lean_object* v_snapshotTasks_4505_; lean_object* v___x_4507_; uint8_t v_isShared_4508_; uint8_t v_isSharedCheck_4514_; 
v___x_4496_ = lean_st_ref_take(v___x_4316_);
v_env_4497_ = lean_ctor_get(v___x_4496_, 0);
v_nextMacroScope_4498_ = lean_ctor_get(v___x_4496_, 1);
v_ngen_4499_ = lean_ctor_get(v___x_4496_, 2);
v_auxDeclNGen_4500_ = lean_ctor_get(v___x_4496_, 3);
v_traceState_4501_ = lean_ctor_get(v___x_4496_, 4);
v_recordedDeps_4502_ = lean_ctor_get(v___x_4496_, 6);
v_messages_4503_ = lean_ctor_get(v___x_4496_, 7);
v_infoState_4504_ = lean_ctor_get(v___x_4496_, 8);
v_snapshotTasks_4505_ = lean_ctor_get(v___x_4496_, 9);
v_isSharedCheck_4514_ = !lean_is_exclusive(v___x_4496_);
if (v_isSharedCheck_4514_ == 0)
{
lean_object* v_unused_4515_; 
v_unused_4515_ = lean_ctor_get(v___x_4496_, 5);
lean_dec(v_unused_4515_);
v___x_4507_ = v___x_4496_;
v_isShared_4508_ = v_isSharedCheck_4514_;
goto v_resetjp_4506_;
}
else
{
lean_inc(v_snapshotTasks_4505_);
lean_inc(v_infoState_4504_);
lean_inc(v_messages_4503_);
lean_inc(v_recordedDeps_4502_);
lean_inc(v_traceState_4501_);
lean_inc(v_auxDeclNGen_4500_);
lean_inc(v_ngen_4499_);
lean_inc(v_nextMacroScope_4498_);
lean_inc(v_env_4497_);
lean_dec(v___x_4496_);
v___x_4507_ = lean_box(0);
v_isShared_4508_ = v_isSharedCheck_4514_;
goto v_resetjp_4506_;
}
v_resetjp_4506_:
{
lean_object* v___x_4509_; lean_object* v___x_4511_; 
v___x_4509_ = l_Lean_Kernel_enableDiag(v_env_4497_, v___y_4495_);
if (v_isShared_4508_ == 0)
{
lean_ctor_set(v___x_4507_, 5, v___x_4308_);
lean_ctor_set(v___x_4507_, 0, v___x_4509_);
v___x_4511_ = v___x_4507_;
goto v_reusejp_4510_;
}
else
{
lean_object* v_reuseFailAlloc_4513_; 
v_reuseFailAlloc_4513_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4513_, 0, v___x_4509_);
lean_ctor_set(v_reuseFailAlloc_4513_, 1, v_nextMacroScope_4498_);
lean_ctor_set(v_reuseFailAlloc_4513_, 2, v_ngen_4499_);
lean_ctor_set(v_reuseFailAlloc_4513_, 3, v_auxDeclNGen_4500_);
lean_ctor_set(v_reuseFailAlloc_4513_, 4, v_traceState_4501_);
lean_ctor_set(v_reuseFailAlloc_4513_, 5, v___x_4308_);
lean_ctor_set(v_reuseFailAlloc_4513_, 6, v_recordedDeps_4502_);
lean_ctor_set(v_reuseFailAlloc_4513_, 7, v_messages_4503_);
lean_ctor_set(v_reuseFailAlloc_4513_, 8, v_infoState_4504_);
lean_ctor_set(v_reuseFailAlloc_4513_, 9, v_snapshotTasks_4505_);
v___x_4511_ = v_reuseFailAlloc_4513_;
goto v_reusejp_4510_;
}
v_reusejp_4510_:
{
lean_object* v___x_4512_; 
v___x_4512_ = lean_st_ref_put(v___x_4316_, v___x_4511_);
v_fileName_4459_ = v___x_4291_;
v_fileMap_4460_ = v___x_4292_;
v_currNamespace_4461_ = v___x_4294_;
v_openDecls_4462_ = v___x_4295_;
v_initHeartbeats_4463_ = v___x_4315_;
v_maxHeartbeats_4464_ = v___x_4297_;
v_quotContext_4465_ = v___x_4294_;
v_currMacroScope_4466_ = v___x_4298_;
v_cancelTk_x3f_4467_ = v___x_4299_;
v_inheritedTraceOptions_4468_ = v___x_4492_;
v_currRecDepth_4469_ = v___x_4296_;
v_ref_4470_ = v___x_4300_;
v_suppressElabErrors_4471_ = v___x_4302_;
v_checkDeprecated_4472_ = v___x_4303_;
v_isRecordingDeps_4473_ = v___x_4302_;
goto v___jp_4458_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___boxed(lean_object* v_args_4519_, lean_object* v_linterOpts_4520_, lean_object* v_sp_4521_, lean_object* v_env_4522_, lean_object* v_mod_4523_, lean_object* v_a_4524_){
_start:
{
lean_object* v_res_4525_; 
v_res_4525_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters(v_args_4519_, v_linterOpts_4520_, v_sp_4521_, v_env_4522_, v_mod_4523_);
lean_dec_ref(v_args_4519_);
return v_res_4525_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__5(lean_object* v_00_u03b4_4526_, lean_object* v_t_4527_, lean_object* v_k_4528_, lean_object* v_fallback_4529_){
_start:
{
lean_object* v___x_4530_; 
v___x_4530_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__5___redArg(v_t_4527_, v_k_4528_, v_fallback_4529_);
return v___x_4530_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__5___boxed(lean_object* v_00_u03b4_4531_, lean_object* v_t_4532_, lean_object* v_k_4533_, lean_object* v_fallback_4534_){
_start:
{
lean_object* v_res_4535_; 
v_res_4535_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__5(v_00_u03b4_4531_, v_t_4532_, v_k_4533_, v_fallback_4534_);
lean_dec(v_fallback_4534_);
lean_dec_ref(v_k_4533_);
lean_dec(v_t_4532_);
return v_res_4535_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__6(lean_object* v_00_u03b2_4536_, lean_object* v_k_4537_, lean_object* v_v_4538_, lean_object* v_t_4539_, lean_object* v_hl_4540_){
_start:
{
lean_object* v___x_4541_; 
v___x_4541_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__6___redArg(v_k_4537_, v_v_4538_, v_t_4539_);
return v___x_4541_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__8(lean_object* v_fst_4542_, lean_object* v_init_4543_, lean_object* v_x_4544_, lean_object* v___y_4545_, lean_object* v___y_4546_){
_start:
{
lean_object* v___x_4548_; 
v___x_4548_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__8___redArg(v_fst_4542_, v_init_4543_, v_x_4544_);
return v___x_4548_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__8___boxed(lean_object* v_fst_4549_, lean_object* v_init_4550_, lean_object* v_x_4551_, lean_object* v___y_4552_, lean_object* v___y_4553_, lean_object* v___y_4554_){
_start:
{
lean_object* v_res_4555_; 
v_res_4555_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__8(v_fst_4549_, v_init_4550_, v_x_4551_, v___y_4552_, v___y_4553_);
lean_dec(v___y_4553_);
lean_dec_ref(v___y_4552_);
return v_res_4555_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_4556_, lean_object* v_constName_4557_, lean_object* v___y_4558_, lean_object* v___y_4559_){
_start:
{
lean_object* v___x_4561_; 
v___x_4561_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1___redArg(v_constName_4557_, v___y_4558_, v___y_4559_);
return v___x_4561_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b1_4562_, lean_object* v_constName_4563_, lean_object* v___y_4564_, lean_object* v___y_4565_, lean_object* v___y_4566_){
_start:
{
lean_object* v_res_4567_; 
v_res_4567_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1(v_00_u03b1_4562_, v_constName_4563_, v___y_4564_, v___y_4565_);
lean_dec(v___y_4565_);
lean_dec_ref(v___y_4564_);
return v_res_4567_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12(lean_object* v_00_u03b1_4568_, lean_object* v_ref_4569_, lean_object* v_constName_4570_, lean_object* v___y_4571_, lean_object* v___y_4572_){
_start:
{
lean_object* v___x_4574_; 
v___x_4574_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg(v_ref_4569_, v_constName_4570_, v___y_4571_, v___y_4572_);
return v___x_4574_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___boxed(lean_object* v_00_u03b1_4575_, lean_object* v_ref_4576_, lean_object* v_constName_4577_, lean_object* v___y_4578_, lean_object* v___y_4579_, lean_object* v___y_4580_){
_start:
{
lean_object* v_res_4581_; 
v_res_4581_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12(v_00_u03b1_4575_, v_ref_4576_, v_constName_4577_, v___y_4578_, v___y_4579_);
lean_dec(v___y_4579_);
lean_dec_ref(v___y_4578_);
lean_dec(v_ref_4576_);
return v_res_4581_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13(lean_object* v_00_u03b1_4582_, lean_object* v_ref_4583_, lean_object* v_msg_4584_, lean_object* v_declHint_4585_, lean_object* v___y_4586_, lean_object* v___y_4587_){
_start:
{
lean_object* v___x_4589_; 
v___x_4589_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13___redArg(v_ref_4583_, v_msg_4584_, v_declHint_4585_, v___y_4586_, v___y_4587_);
return v___x_4589_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13___boxed(lean_object* v_00_u03b1_4590_, lean_object* v_ref_4591_, lean_object* v_msg_4592_, lean_object* v_declHint_4593_, lean_object* v___y_4594_, lean_object* v___y_4595_, lean_object* v___y_4596_){
_start:
{
lean_object* v_res_4597_; 
v_res_4597_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13(v_00_u03b1_4590_, v_ref_4591_, v_msg_4592_, v_declHint_4593_, v___y_4594_, v___y_4595_);
lean_dec(v___y_4595_);
lean_dec_ref(v___y_4594_);
lean_dec(v_ref_4591_);
return v_res_4597_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15(lean_object* v_msg_4598_, lean_object* v_declHint_4599_, lean_object* v___y_4600_, lean_object* v___y_4601_){
_start:
{
lean_object* v___x_4603_; 
v___x_4603_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg(v_msg_4598_, v_declHint_4599_, v___y_4601_);
return v___x_4603_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___boxed(lean_object* v_msg_4604_, lean_object* v_declHint_4605_, lean_object* v___y_4606_, lean_object* v___y_4607_, lean_object* v___y_4608_){
_start:
{
lean_object* v_res_4609_; 
v_res_4609_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15(v_msg_4604_, v_declHint_4605_, v___y_4606_, v___y_4607_);
lean_dec(v___y_4607_);
lean_dec_ref(v___y_4606_);
return v_res_4609_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15(lean_object* v_00_u03b1_4610_, lean_object* v_ref_4611_, lean_object* v_msg_4612_, lean_object* v___y_4613_, lean_object* v___y_4614_){
_start:
{
lean_object* v___x_4616_; 
v___x_4616_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15___redArg(v_ref_4611_, v_msg_4612_, v___y_4613_, v___y_4614_);
return v___x_4616_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15___boxed(lean_object* v_00_u03b1_4617_, lean_object* v_ref_4618_, lean_object* v_msg_4619_, lean_object* v___y_4620_, lean_object* v___y_4621_, lean_object* v___y_4622_){
_start:
{
lean_object* v_res_4623_; 
v_res_4623_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15(v_00_u03b1_4617_, v_ref_4618_, v_msg_4619_, v___y_4620_, v___y_4621_);
lean_dec(v___y_4621_);
lean_dec_ref(v___y_4620_);
lean_dec(v_ref_4618_);
return v_res_4623_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17(lean_object* v_00_u03b1_4624_, lean_object* v_msg_4625_, lean_object* v___y_4626_, lean_object* v___y_4627_){
_start:
{
lean_object* v___x_4629_; 
v___x_4629_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17___redArg(v_msg_4625_, v___y_4626_, v___y_4627_);
return v___x_4629_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17___boxed(lean_object* v_00_u03b1_4630_, lean_object* v_msg_4631_, lean_object* v___y_4632_, lean_object* v___y_4633_, lean_object* v___y_4634_){
_start:
{
lean_object* v_res_4635_; 
v_res_4635_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17(v_00_u03b1_4630_, v_msg_4631_, v___y_4632_, v___y_4633_);
lean_dec(v___y_4633_);
lean_dec_ref(v___y_4632_);
return v_res_4635_;
}
}
LEAN_EXPORT lean_object* l_IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks_spec__0(lean_object* v_s_4636_){
_start:
{
lean_object* v___x_4638_; lean_object* v___x_4639_; lean_object* v___x_4640_; uint32_t v___x_4641_; lean_object* v___x_4642_; lean_object* v___x_4643_; 
v___x_4638_ = l_Std_Format_defWidth;
v___x_4639_ = lean_unsigned_to_nat(0u);
v___x_4640_ = l_Std_Format_pretty(v_s_4636_, v___x_4638_, v___x_4639_, v___x_4639_);
v___x_4641_ = 10;
v___x_4642_ = lean_string_push(v___x_4640_, v___x_4641_);
v___x_4643_ = l_IO_eprint___at___00IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17_spec__27(v___x_4642_);
return v___x_4643_;
}
}
LEAN_EXPORT lean_object* l_IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks_spec__0___boxed(lean_object* v_s_4644_, lean_object* v_a_4645_){
_start:
{
lean_object* v_res_4646_; 
v_res_4646_ = l_IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks_spec__0(v_s_4644_);
return v_res_4646_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks_spec__1___redArg(lean_object* v_as_4647_, size_t v_sz_4648_, size_t v_i_4649_, lean_object* v_b_4650_, lean_object* v___y_4651_){
_start:
{
uint8_t v___x_4653_; 
v___x_4653_ = lean_usize_dec_lt(v_i_4649_, v_sz_4648_);
if (v___x_4653_ == 0)
{
lean_object* v___x_4654_; 
v___x_4654_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4654_, 0, v_b_4650_);
return v___x_4654_;
}
else
{
lean_object* v___x_4655_; lean_object* v_a_4656_; lean_object* v___x_4657_; lean_object* v___x_4658_; lean_object* v_ref_4659_; lean_object* v___x_4660_; 
v___x_4655_ = lean_box(0);
v_a_4656_ = lean_array_uget_borrowed(v_as_4647_, v_i_4649_);
v___x_4657_ = lean_box(0);
lean_inc(v_a_4656_);
v___x_4658_ = l_Lean_MessageData_format(v_a_4656_, v___x_4657_);
v_ref_4659_ = lean_ctor_get(v___y_4651_, 2);
v___x_4660_ = l_IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks_spec__0(v___x_4658_);
if (lean_ptr_tag(v___x_4660_) == 0)
{
size_t v___x_4661_; size_t v___x_4662_; 
lean_dec_ref_known(v___x_4660_, 1);
v___x_4661_ = ((size_t)1ULL);
v___x_4662_ = lean_usize_add(v_i_4649_, v___x_4661_);
v_i_4649_ = v___x_4662_;
v_b_4650_ = v___x_4655_;
goto _start;
}
else
{
lean_object* v_a_4664_; lean_object* v___x_4666_; uint8_t v_isShared_4667_; uint8_t v_isSharedCheck_4675_; 
v_a_4664_ = lean_ctor_get(v___x_4660_, 0);
v_isSharedCheck_4675_ = !lean_is_exclusive(v___x_4660_);
if (v_isSharedCheck_4675_ == 0)
{
v___x_4666_ = v___x_4660_;
v_isShared_4667_ = v_isSharedCheck_4675_;
goto v_resetjp_4665_;
}
else
{
lean_inc(v_a_4664_);
lean_dec(v___x_4660_);
v___x_4666_ = lean_box(0);
v_isShared_4667_ = v_isSharedCheck_4675_;
goto v_resetjp_4665_;
}
v_resetjp_4665_:
{
lean_object* v___x_4668_; lean_object* v___x_4669_; lean_object* v___x_4670_; lean_object* v___x_4671_; lean_object* v___x_4673_; 
v___x_4668_ = lean_io_error_to_string(v_a_4664_);
v___x_4669_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4669_, 0, v___x_4668_);
v___x_4670_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4670_, 0, v___x_4669_);
lean_inc(v_ref_4659_);
v___x_4671_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4671_, 0, v_ref_4659_);
lean_ctor_set(v___x_4671_, 1, v___x_4670_);
if (v_isShared_4667_ == 0)
{
lean_ctor_set(v___x_4666_, 0, v___x_4671_);
v___x_4673_ = v___x_4666_;
goto v_reusejp_4672_;
}
else
{
lean_object* v_reuseFailAlloc_4674_; 
v_reuseFailAlloc_4674_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4674_, 0, v___x_4671_);
v___x_4673_ = v_reuseFailAlloc_4674_;
goto v_reusejp_4672_;
}
v_reusejp_4672_:
{
return v___x_4673_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks_spec__1___redArg___boxed(lean_object* v_as_4676_, lean_object* v_sz_4677_, lean_object* v_i_4678_, lean_object* v_b_4679_, lean_object* v___y_4680_, lean_object* v___y_4681_){
_start:
{
size_t v_sz_boxed_4682_; size_t v_i_boxed_4683_; lean_object* v_res_4684_; 
v_sz_boxed_4682_ = lean_unbox_usize(v_sz_4677_);
lean_dec(v_sz_4677_);
v_i_boxed_4683_ = lean_unbox_usize(v_i_4678_);
lean_dec(v_i_4678_);
v_res_4684_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks_spec__1___redArg(v_as_4676_, v_sz_boxed_4682_, v_i_boxed_4683_, v_b_4679_, v___y_4680_);
lean_dec_ref(v___y_4680_);
lean_dec_ref(v_as_4676_);
return v_res_4684_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks___lam__0(lean_object* v_errors_4685_, lean_object* v_entries_4686_, lean_object* v_____r_4687_, uint8_t v_anyFailed_4688_, lean_object* v___y_4689_, lean_object* v___y_4690_){
_start:
{
lean_object* v___x_4692_; size_t v_sz_4693_; size_t v___x_4694_; lean_object* v___x_4695_; 
v___x_4692_ = lean_box(0);
v_sz_4693_ = lean_array_size(v_errors_4685_);
v___x_4694_ = ((size_t)0ULL);
v___x_4695_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks_spec__1___redArg(v_errors_4685_, v_sz_4693_, v___x_4694_, v___x_4692_, v___y_4689_);
if (lean_ptr_tag(v___x_4695_) == 0)
{
lean_object* v___x_4697_; uint8_t v_isShared_4698_; uint8_t v_isSharedCheck_4704_; 
v_isSharedCheck_4704_ = !lean_is_exclusive(v___x_4695_);
if (v_isSharedCheck_4704_ == 0)
{
lean_object* v_unused_4705_; 
v_unused_4705_ = lean_ctor_get(v___x_4695_, 0);
lean_dec(v_unused_4705_);
v___x_4697_ = v___x_4695_;
v_isShared_4698_ = v_isSharedCheck_4704_;
goto v_resetjp_4696_;
}
else
{
lean_dec(v___x_4695_);
v___x_4697_ = lean_box(0);
v_isShared_4698_ = v_isSharedCheck_4704_;
goto v_resetjp_4696_;
}
v_resetjp_4696_:
{
lean_object* v___x_4699_; lean_object* v___x_4700_; lean_object* v___x_4702_; 
v___x_4699_ = lean_box(v_anyFailed_4688_);
v___x_4700_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4700_, 0, v_entries_4686_);
lean_ctor_set(v___x_4700_, 1, v___x_4699_);
if (v_isShared_4698_ == 0)
{
lean_ctor_set(v___x_4697_, 0, v___x_4700_);
v___x_4702_ = v___x_4697_;
goto v_reusejp_4701_;
}
else
{
lean_object* v_reuseFailAlloc_4703_; 
v_reuseFailAlloc_4703_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4703_, 0, v___x_4700_);
v___x_4702_ = v_reuseFailAlloc_4703_;
goto v_reusejp_4701_;
}
v_reusejp_4701_:
{
return v___x_4702_;
}
}
}
else
{
lean_object* v_a_4706_; lean_object* v___x_4708_; uint8_t v_isShared_4709_; uint8_t v_isSharedCheck_4713_; 
lean_dec_ref(v_entries_4686_);
v_a_4706_ = lean_ctor_get(v___x_4695_, 0);
v_isSharedCheck_4713_ = !lean_is_exclusive(v___x_4695_);
if (v_isSharedCheck_4713_ == 0)
{
v___x_4708_ = v___x_4695_;
v_isShared_4709_ = v_isSharedCheck_4713_;
goto v_resetjp_4707_;
}
else
{
lean_inc(v_a_4706_);
lean_dec(v___x_4695_);
v___x_4708_ = lean_box(0);
v_isShared_4709_ = v_isSharedCheck_4713_;
goto v_resetjp_4707_;
}
v_resetjp_4707_:
{
lean_object* v___x_4711_; 
if (v_isShared_4709_ == 0)
{
v___x_4711_ = v___x_4708_;
goto v_reusejp_4710_;
}
else
{
lean_object* v_reuseFailAlloc_4712_; 
v_reuseFailAlloc_4712_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4712_, 0, v_a_4706_);
v___x_4711_ = v_reuseFailAlloc_4712_;
goto v_reusejp_4710_;
}
v_reusejp_4710_:
{
return v___x_4711_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks___lam__0___boxed(lean_object* v_errors_4714_, lean_object* v_entries_4715_, lean_object* v_____r_4716_, lean_object* v_anyFailed_4717_, lean_object* v___y_4718_, lean_object* v___y_4719_, lean_object* v___y_4720_){
_start:
{
uint8_t v_anyFailed_boxed_4721_; lean_object* v_res_4722_; 
v_anyFailed_boxed_4721_ = lean_unbox(v_anyFailed_4717_);
v_res_4722_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks___lam__0(v_errors_4714_, v_entries_4715_, v_____r_4716_, v_anyFailed_boxed_4721_, v___y_4718_, v___y_4719_);
lean_dec(v___y_4719_);
lean_dec_ref(v___y_4718_);
lean_dec_ref(v_errors_4714_);
return v_res_4722_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks(lean_object* v_sp_4723_, lean_object* v_env_4724_, lean_object* v_mod_4725_){
_start:
{
lean_object* v_a_4728_; lean_object* v_a_4732_; uint8_t v_anyFailed_4749_; lean_object* v___x_4750_; lean_object* v___x_4751_; lean_object* v___x_4752_; lean_object* v___x_4753_; lean_object* v___x_4754_; lean_object* v___x_4755_; lean_object* v___x_4756_; lean_object* v___x_4757_; lean_object* v___x_4758_; lean_object* v___x_4759_; uint16_t v___x_4760_; uint8_t v___x_4761_; lean_object* v___x_4762_; lean_object* v___x_4763_; lean_object* v___x_4764_; lean_object* v___x_4765_; lean_object* v___x_4766_; lean_object* v___x_4767_; lean_object* v___x_4768_; lean_object* v___x_4769_; lean_object* v___x_4770_; lean_object* v___x_4771_; uint8_t v___x_4772_; lean_object* v___x_4773_; lean_object* v___x_4774_; lean_object* v___x_4775_; lean_object* v___x_4776_; lean_object* v___y_4778_; lean_object* v_fileName_4794_; lean_object* v_fileMap_4795_; lean_object* v_currNamespace_4796_; lean_object* v_openDecls_4797_; lean_object* v_initHeartbeats_4798_; lean_object* v_maxHeartbeats_4799_; lean_object* v_quotContext_4800_; lean_object* v_currMacroScope_4801_; lean_object* v_cancelTk_x3f_4802_; lean_object* v_inheritedTraceOptions_4803_; lean_object* v_currRecDepth_4804_; lean_object* v_ref_4805_; uint8_t v_suppressElabErrors_4806_; uint8_t v_checkDeprecated_4807_; uint8_t v_isRecordingDeps_4808_; lean_object* v___x_4827_; lean_object* v___x_4828_; lean_object* v___x_4829_; uint8_t v___y_4831_; lean_object* v_env_4852_; uint8_t v___x_4853_; uint8_t v___x_4854_; 
v_anyFailed_4749_ = 0;
v___x_4750_ = ((lean_object*)(l_Lake_BuiltinLint_instInhabitedExceptionRecord_default___closed__0));
v___x_4751_ = l_Lean_instInhabitedFileMap_default;
v___x_4752_ = l_Lean_Options_empty;
v___x_4753_ = lean_box(0);
v___x_4754_ = lean_box(0);
v___x_4755_ = lean_unsigned_to_nat(0u);
v___x_4756_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__5, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__5_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__5);
v___x_4757_ = l_Lean_firstFrontendMacroScope;
v___x_4758_ = lean_box(0);
v___x_4759_ = lean_box(0);
v___x_4760_ = lean_uint16_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__6, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__6_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__6);
v___x_4761_ = 0;
v___x_4762_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__7, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__7_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__7);
v___x_4763_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__10));
v___x_4764_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__11));
v___x_4765_ = lean_unsigned_to_nat(32u);
v___x_4766_ = lean_mk_empty_array_with_capacity(v___x_4765_);
lean_dec_ref(v___x_4766_);
v___x_4767_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__14, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__14_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__14);
v___x_4768_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__17, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__17_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__17);
v___x_4769_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__6___closed__0));
v___x_4770_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__18, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__18_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__18);
v___x_4771_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__19, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__19_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__19);
v___x_4772_ = 1;
v___x_4773_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__20, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__20_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__20);
v___x_4774_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_4774_, 0, v_env_4724_);
lean_ctor_set(v___x_4774_, 1, v___x_4762_);
lean_ctor_set(v___x_4774_, 2, v___x_4763_);
lean_ctor_set(v___x_4774_, 3, v___x_4764_);
lean_ctor_set(v___x_4774_, 4, v___x_4767_);
lean_ctor_set(v___x_4774_, 5, v___x_4768_);
lean_ctor_set(v___x_4774_, 6, v___x_4770_);
lean_ctor_set(v___x_4774_, 7, v___x_4771_);
lean_ctor_set(v___x_4774_, 8, v___x_4773_);
lean_ctor_set(v___x_4774_, 9, v___x_4769_);
v___x_4775_ = lean_io_get_num_heartbeats();
v___x_4776_ = lean_st_mk_ref(v___x_4774_);
v___x_4827_ = l_Lean_inheritedTraceOptions;
v___x_4828_ = lean_st_ref_get(v___x_4827_);
v___x_4829_ = lean_st_ref_get(v___x_4776_);
v_env_4852_ = lean_ctor_get(v___x_4829_, 0);
lean_inc_ref(v_env_4852_);
lean_dec(v___x_4829_);
v___x_4853_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_4852_);
lean_dec_ref(v_env_4852_);
v___x_4854_ = lean_uint8_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__22, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__22_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__22);
if (v___x_4854_ == 0)
{
if (v___x_4853_ == 0)
{
v___y_4831_ = v___x_4772_;
goto v___jp_4830_;
}
else
{
v_fileName_4794_ = v___x_4750_;
v_fileMap_4795_ = v___x_4751_;
v_currNamespace_4796_ = v___x_4753_;
v_openDecls_4797_ = v___x_4754_;
v_initHeartbeats_4798_ = v___x_4775_;
v_maxHeartbeats_4799_ = v___x_4756_;
v_quotContext_4800_ = v___x_4753_;
v_currMacroScope_4801_ = v___x_4757_;
v_cancelTk_x3f_4802_ = v___x_4758_;
v_inheritedTraceOptions_4803_ = v___x_4828_;
v_currRecDepth_4804_ = v___x_4755_;
v_ref_4805_ = v___x_4759_;
v_suppressElabErrors_4806_ = v_anyFailed_4749_;
v_checkDeprecated_4807_ = v___x_4761_;
v_isRecordingDeps_4808_ = v_anyFailed_4749_;
goto v___jp_4793_;
}
}
else
{
if (v___x_4853_ == 0)
{
v_fileName_4794_ = v___x_4750_;
v_fileMap_4795_ = v___x_4751_;
v_currNamespace_4796_ = v___x_4753_;
v_openDecls_4797_ = v___x_4754_;
v_initHeartbeats_4798_ = v___x_4775_;
v_maxHeartbeats_4799_ = v___x_4756_;
v_quotContext_4800_ = v___x_4753_;
v_currMacroScope_4801_ = v___x_4757_;
v_cancelTk_x3f_4802_ = v___x_4758_;
v_inheritedTraceOptions_4803_ = v___x_4828_;
v_currRecDepth_4804_ = v___x_4755_;
v_ref_4805_ = v___x_4759_;
v_suppressElabErrors_4806_ = v_anyFailed_4749_;
v_checkDeprecated_4807_ = v___x_4761_;
v_isRecordingDeps_4808_ = v_anyFailed_4749_;
goto v___jp_4793_;
}
else
{
v___y_4831_ = v_anyFailed_4749_;
goto v___jp_4830_;
}
}
v___jp_4727_:
{
lean_object* v___x_4729_; lean_object* v___x_4730_; 
v___x_4729_ = lean_mk_io_user_error(v_a_4728_);
v___x_4730_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4730_, 0, v___x_4729_);
return v___x_4730_;
}
v___jp_4731_:
{
if (lean_ptr_tag(v_a_4732_) == 0)
{
lean_object* v_msg_4733_; lean_object* v___x_4734_; lean_object* v___x_4735_; lean_object* v___x_4736_; 
v_msg_4733_ = lean_ctor_get(v_a_4732_, 1);
lean_inc_ref(v_msg_4733_);
lean_dec_ref_known(v_a_4732_, 2);
v___x_4734_ = l_Lean_MessageData_toString(v_msg_4733_);
v___x_4735_ = lean_mk_io_user_error(v___x_4734_);
v___x_4736_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4736_, 0, v___x_4735_);
return v___x_4736_;
}
else
{
lean_object* v_id_4737_; lean_object* v___x_4738_; 
v_id_4737_ = lean_ctor_get(v_a_4732_, 0);
lean_inc(v_id_4737_);
lean_dec_ref_known(v_a_4732_, 2);
v___x_4738_ = l_Lean_InternalExceptionId_getName(v_id_4737_);
if (lean_ptr_tag(v___x_4738_) == 0)
{
lean_object* v_a_4739_; lean_object* v___x_4740_; uint8_t v___x_4741_; lean_object* v___x_4742_; lean_object* v___x_4743_; 
lean_dec(v_id_4737_);
v_a_4739_ = lean_ctor_get(v___x_4738_, 0);
lean_inc(v_a_4739_);
lean_dec_ref_known(v___x_4738_, 1);
v___x_4740_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__0));
v___x_4741_ = 1;
v___x_4742_ = l_Lean_Name_toString(v_a_4739_, v___x_4741_);
v___x_4743_ = lean_string_append(v___x_4740_, v___x_4742_);
lean_dec_ref(v___x_4742_);
v_a_4728_ = v___x_4743_;
goto v___jp_4727_;
}
else
{
lean_object* v___x_4744_; lean_object* v___x_4745_; lean_object* v___x_4746_; lean_object* v___x_4747_; lean_object* v___x_4748_; 
lean_dec_ref_known(v___x_4738_, 1);
v___x_4744_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__1));
v___x_4745_ = l_Nat_reprFast(v_id_4737_);
lean_dec(v_id_4737_);
v___x_4746_ = lean_string_append(v___x_4744_, v___x_4745_);
lean_dec_ref(v___x_4745_);
v___x_4747_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__2));
v___x_4748_ = lean_string_append(v___x_4746_, v___x_4747_);
v_a_4728_ = v___x_4748_;
goto v___jp_4727_;
}
}
}
v___jp_4777_:
{
if (lean_ptr_tag(v___y_4778_) == 0)
{
lean_object* v_a_4779_; lean_object* v___x_4781_; uint8_t v_isShared_4782_; uint8_t v_isSharedCheck_4791_; 
v_a_4779_ = lean_ctor_get(v___y_4778_, 0);
v_isSharedCheck_4791_ = !lean_is_exclusive(v___y_4778_);
if (v_isSharedCheck_4791_ == 0)
{
v___x_4781_ = v___y_4778_;
v_isShared_4782_ = v_isSharedCheck_4791_;
goto v_resetjp_4780_;
}
else
{
lean_inc(v_a_4779_);
lean_dec(v___y_4778_);
v___x_4781_ = lean_box(0);
v_isShared_4782_ = v_isSharedCheck_4791_;
goto v_resetjp_4780_;
}
v_resetjp_4780_:
{
lean_object* v___x_4783_; lean_object* v_fst_4784_; lean_object* v_snd_4785_; lean_object* v___x_4786_; uint8_t v___x_4787_; lean_object* v___x_4789_; 
v___x_4783_ = lean_st_ref_get(v___x_4776_);
lean_dec(v___x_4776_);
lean_dec(v___x_4783_);
v_fst_4784_ = lean_ctor_get(v_a_4779_, 0);
lean_inc(v_fst_4784_);
v_snd_4785_ = lean_ctor_get(v_a_4779_, 1);
lean_inc(v_snd_4785_);
lean_dec(v_a_4779_);
v___x_4786_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4786_, 0, v_fst_4784_);
v___x_4787_ = lean_unbox(v_snd_4785_);
lean_dec(v_snd_4785_);
lean_ctor_set_uint8(v___x_4786_, sizeof(void*)*1, v___x_4787_);
if (v_isShared_4782_ == 0)
{
lean_ctor_set(v___x_4781_, 0, v___x_4786_);
v___x_4789_ = v___x_4781_;
goto v_reusejp_4788_;
}
else
{
lean_object* v_reuseFailAlloc_4790_; 
v_reuseFailAlloc_4790_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4790_, 0, v___x_4786_);
v___x_4789_ = v_reuseFailAlloc_4790_;
goto v_reusejp_4788_;
}
v_reusejp_4788_:
{
return v___x_4789_;
}
}
}
else
{
lean_object* v_a_4792_; 
lean_dec(v___x_4776_);
v_a_4792_ = lean_ctor_get(v___y_4778_, 0);
lean_inc(v_a_4792_);
lean_dec_ref_known(v___y_4778_, 1);
v_a_4732_ = v_a_4792_;
goto v___jp_4731_;
}
}
v___jp_4793_:
{
lean_object* v___x_4809_; lean_object* v___x_4810_; lean_object* v___x_4811_; lean_object* v___x_4812_; 
v___x_4809_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___closed__5, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___closed__5_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___closed__5);
lean_inc(v_cancelTk_x3f_4802_);
lean_inc(v_currMacroScope_4801_);
lean_inc(v_quotContext_4800_);
lean_inc(v_maxHeartbeats_4799_);
lean_inc(v_openDecls_4797_);
lean_inc(v_currNamespace_4796_);
lean_inc_ref(v_fileMap_4795_);
lean_inc_ref(v_fileName_4794_);
v___x_4810_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_4810_, 0, v_fileName_4794_);
lean_ctor_set(v___x_4810_, 1, v_fileMap_4795_);
lean_ctor_set(v___x_4810_, 2, v___x_4752_);
lean_ctor_set(v___x_4810_, 3, v___x_4809_);
lean_ctor_set(v___x_4810_, 4, v_currNamespace_4796_);
lean_ctor_set(v___x_4810_, 5, v_openDecls_4797_);
lean_ctor_set(v___x_4810_, 6, v_initHeartbeats_4798_);
lean_ctor_set(v___x_4810_, 7, v_maxHeartbeats_4799_);
lean_ctor_set(v___x_4810_, 8, v_quotContext_4800_);
lean_ctor_set(v___x_4810_, 9, v_currMacroScope_4801_);
lean_ctor_set(v___x_4810_, 10, v_cancelTk_x3f_4802_);
lean_ctor_set(v___x_4810_, 11, v_inheritedTraceOptions_4803_);
lean_inc(v_ref_4805_);
v___x_4811_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_4811_, 0, v___x_4810_);
lean_ctor_set(v___x_4811_, 1, v_currRecDepth_4804_);
lean_ctor_set(v___x_4811_, 2, v_ref_4805_);
lean_ctor_set_uint16(v___x_4811_, sizeof(void*)*3, v___x_4760_);
lean_ctor_set_uint8(v___x_4811_, sizeof(void*)*3 + 2, v_suppressElabErrors_4806_);
lean_ctor_set_uint8(v___x_4811_, sizeof(void*)*3 + 3, v_checkDeprecated_4807_);
lean_ctor_set_uint8(v___x_4811_, sizeof(void*)*3 + 4, v_isRecordingDeps_4808_);
v___x_4812_ = l_Lean_Linter_CodeQuality_getPackageChecks(v___x_4811_, v___x_4776_);
if (lean_ptr_tag(v___x_4812_) == 0)
{
lean_object* v_a_4813_; lean_object* v___x_4814_; lean_object* v___x_4815_; 
v_a_4813_ = lean_ctor_get(v___x_4812_, 0);
lean_inc(v_a_4813_);
lean_dec_ref_known(v___x_4812_, 1);
v___x_4814_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4814_, 0, v_sp_4723_);
lean_ctor_set(v___x_4814_, 1, v_mod_4725_);
v___x_4815_ = l_Lean_Linter_CodeQuality_runPackageChecks(v_a_4813_, v___x_4814_, v___x_4811_, v___x_4776_);
if (lean_ptr_tag(v___x_4815_) == 0)
{
lean_object* v_a_4816_; lean_object* v_entries_4817_; lean_object* v_errors_4818_; lean_object* v___x_4819_; uint8_t v___x_4820_; 
v_a_4816_ = lean_ctor_get(v___x_4815_, 0);
lean_inc(v_a_4816_);
lean_dec_ref_known(v___x_4815_, 1);
v_entries_4817_ = lean_ctor_get(v_a_4816_, 0);
lean_inc_ref(v_entries_4817_);
v_errors_4818_ = lean_ctor_get(v_a_4816_, 1);
lean_inc_ref(v_errors_4818_);
lean_dec(v_a_4816_);
v___x_4819_ = lean_array_get_size(v_errors_4818_);
v___x_4820_ = lean_nat_dec_eq(v___x_4819_, v___x_4755_);
if (v___x_4820_ == 0)
{
lean_object* v___x_4821_; lean_object* v___x_4822_; 
v___x_4821_ = lean_box(0);
v___x_4822_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks___lam__0(v_errors_4818_, v_entries_4817_, v___x_4821_, v___x_4772_, v___x_4811_, v___x_4776_);
lean_dec_ref_known(v___x_4811_, 3);
lean_dec_ref(v_errors_4818_);
v___y_4778_ = v___x_4822_;
goto v___jp_4777_;
}
else
{
lean_object* v___x_4823_; lean_object* v___x_4824_; 
v___x_4823_ = lean_box(0);
v___x_4824_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks___lam__0(v_errors_4818_, v_entries_4817_, v___x_4823_, v_anyFailed_4749_, v___x_4811_, v___x_4776_);
lean_dec_ref_known(v___x_4811_, 3);
lean_dec_ref(v_errors_4818_);
v___y_4778_ = v___x_4824_;
goto v___jp_4777_;
}
}
else
{
lean_object* v_a_4825_; 
lean_dec_ref_known(v___x_4811_, 3);
lean_dec(v___x_4776_);
v_a_4825_ = lean_ctor_get(v___x_4815_, 0);
lean_inc(v_a_4825_);
lean_dec_ref_known(v___x_4815_, 1);
v_a_4732_ = v_a_4825_;
goto v___jp_4731_;
}
}
else
{
lean_object* v_a_4826_; 
lean_dec_ref_known(v___x_4811_, 3);
lean_dec(v___x_4776_);
lean_dec(v_mod_4725_);
lean_dec(v_sp_4723_);
v_a_4826_ = lean_ctor_get(v___x_4812_, 0);
lean_inc(v_a_4826_);
lean_dec_ref_known(v___x_4812_, 1);
v_a_4732_ = v_a_4826_;
goto v___jp_4731_;
}
}
v___jp_4830_:
{
lean_object* v___x_4832_; lean_object* v_env_4833_; lean_object* v_nextMacroScope_4834_; lean_object* v_ngen_4835_; lean_object* v_auxDeclNGen_4836_; lean_object* v_traceState_4837_; lean_object* v_recordedDeps_4838_; lean_object* v_messages_4839_; lean_object* v_infoState_4840_; lean_object* v_snapshotTasks_4841_; lean_object* v___x_4843_; uint8_t v_isShared_4844_; uint8_t v_isSharedCheck_4850_; 
v___x_4832_ = lean_st_ref_take(v___x_4776_);
v_env_4833_ = lean_ctor_get(v___x_4832_, 0);
v_nextMacroScope_4834_ = lean_ctor_get(v___x_4832_, 1);
v_ngen_4835_ = lean_ctor_get(v___x_4832_, 2);
v_auxDeclNGen_4836_ = lean_ctor_get(v___x_4832_, 3);
v_traceState_4837_ = lean_ctor_get(v___x_4832_, 4);
v_recordedDeps_4838_ = lean_ctor_get(v___x_4832_, 6);
v_messages_4839_ = lean_ctor_get(v___x_4832_, 7);
v_infoState_4840_ = lean_ctor_get(v___x_4832_, 8);
v_snapshotTasks_4841_ = lean_ctor_get(v___x_4832_, 9);
v_isSharedCheck_4850_ = !lean_is_exclusive(v___x_4832_);
if (v_isSharedCheck_4850_ == 0)
{
lean_object* v_unused_4851_; 
v_unused_4851_ = lean_ctor_get(v___x_4832_, 5);
lean_dec(v_unused_4851_);
v___x_4843_ = v___x_4832_;
v_isShared_4844_ = v_isSharedCheck_4850_;
goto v_resetjp_4842_;
}
else
{
lean_inc(v_snapshotTasks_4841_);
lean_inc(v_infoState_4840_);
lean_inc(v_messages_4839_);
lean_inc(v_recordedDeps_4838_);
lean_inc(v_traceState_4837_);
lean_inc(v_auxDeclNGen_4836_);
lean_inc(v_ngen_4835_);
lean_inc(v_nextMacroScope_4834_);
lean_inc(v_env_4833_);
lean_dec(v___x_4832_);
v___x_4843_ = lean_box(0);
v_isShared_4844_ = v_isSharedCheck_4850_;
goto v_resetjp_4842_;
}
v_resetjp_4842_:
{
lean_object* v___x_4845_; lean_object* v___x_4847_; 
v___x_4845_ = l_Lean_Kernel_enableDiag(v_env_4833_, v___y_4831_);
if (v_isShared_4844_ == 0)
{
lean_ctor_set(v___x_4843_, 5, v___x_4768_);
lean_ctor_set(v___x_4843_, 0, v___x_4845_);
v___x_4847_ = v___x_4843_;
goto v_reusejp_4846_;
}
else
{
lean_object* v_reuseFailAlloc_4849_; 
v_reuseFailAlloc_4849_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4849_, 0, v___x_4845_);
lean_ctor_set(v_reuseFailAlloc_4849_, 1, v_nextMacroScope_4834_);
lean_ctor_set(v_reuseFailAlloc_4849_, 2, v_ngen_4835_);
lean_ctor_set(v_reuseFailAlloc_4849_, 3, v_auxDeclNGen_4836_);
lean_ctor_set(v_reuseFailAlloc_4849_, 4, v_traceState_4837_);
lean_ctor_set(v_reuseFailAlloc_4849_, 5, v___x_4768_);
lean_ctor_set(v_reuseFailAlloc_4849_, 6, v_recordedDeps_4838_);
lean_ctor_set(v_reuseFailAlloc_4849_, 7, v_messages_4839_);
lean_ctor_set(v_reuseFailAlloc_4849_, 8, v_infoState_4840_);
lean_ctor_set(v_reuseFailAlloc_4849_, 9, v_snapshotTasks_4841_);
v___x_4847_ = v_reuseFailAlloc_4849_;
goto v_reusejp_4846_;
}
v_reusejp_4846_:
{
lean_object* v___x_4848_; 
v___x_4848_ = lean_st_ref_put(v___x_4776_, v___x_4847_);
v_fileName_4794_ = v___x_4750_;
v_fileMap_4795_ = v___x_4751_;
v_currNamespace_4796_ = v___x_4753_;
v_openDecls_4797_ = v___x_4754_;
v_initHeartbeats_4798_ = v___x_4775_;
v_maxHeartbeats_4799_ = v___x_4756_;
v_quotContext_4800_ = v___x_4753_;
v_currMacroScope_4801_ = v___x_4757_;
v_cancelTk_x3f_4802_ = v___x_4758_;
v_inheritedTraceOptions_4803_ = v___x_4828_;
v_currRecDepth_4804_ = v___x_4755_;
v_ref_4805_ = v___x_4759_;
v_suppressElabErrors_4806_ = v_anyFailed_4749_;
v_checkDeprecated_4807_ = v___x_4761_;
v_isRecordingDeps_4808_ = v_anyFailed_4749_;
goto v___jp_4793_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks___boxed(lean_object* v_sp_4855_, lean_object* v_env_4856_, lean_object* v_mod_4857_, lean_object* v_a_4858_){
_start:
{
lean_object* v_res_4859_; 
v_res_4859_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks(v_sp_4855_, v_env_4856_, v_mod_4857_);
return v_res_4859_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks_spec__1(lean_object* v_as_4860_, size_t v_sz_4861_, size_t v_i_4862_, lean_object* v_b_4863_, lean_object* v___y_4864_, lean_object* v___y_4865_){
_start:
{
lean_object* v___x_4867_; 
v___x_4867_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks_spec__1___redArg(v_as_4860_, v_sz_4861_, v_i_4862_, v_b_4863_, v___y_4864_);
return v___x_4867_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks_spec__1___boxed(lean_object* v_as_4868_, lean_object* v_sz_4869_, lean_object* v_i_4870_, lean_object* v_b_4871_, lean_object* v___y_4872_, lean_object* v___y_4873_, lean_object* v___y_4874_){
_start:
{
size_t v_sz_boxed_4875_; size_t v_i_boxed_4876_; lean_object* v_res_4877_; 
v_sz_boxed_4875_ = lean_unbox_usize(v_sz_4869_);
lean_dec(v_sz_4869_);
v_i_boxed_4876_ = lean_unbox_usize(v_i_4870_);
lean_dec(v_i_4870_);
v_res_4877_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks_spec__1(v_as_4868_, v_sz_boxed_4875_, v_i_boxed_4876_, v_b_4871_, v___y_4872_, v___y_4873_);
lean_dec(v___y_4873_);
lean_dec_ref(v___y_4872_);
lean_dec_ref(v_as_4868_);
return v_res_4877_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_run_unsafe__1(){
_start:
{
lean_object* v___x_4879_; 
v___x_4879_ = lean_enable_initializer_execution();
return v___x_4879_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_run_unsafe__1___boxed(lean_object* v_a_4880_){
_start:
{
lean_object* v_res_4881_; 
v_res_4881_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_run_unsafe__1();
return v_res_4881_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_run_unsafe__4(lean_object* v_region_4882_){
_start:
{
lean_object* v___x_4884_; 
v___x_4884_ = lean_compacted_region_free(v_region_4882_);
return v___x_4884_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_run_unsafe__4___boxed(lean_object* v_region_4885_, lean_object* v_a_4886_){
_start:
{
lean_object* v_res_4887_; 
v_res_4887_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_run_unsafe__4(v_region_4885_);
return v_res_4887_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lake_BuiltinLint_run_spec__0(lean_object* v_o_4891_, lean_object* v_k_4892_, uint8_t v_v_4893_){
_start:
{
lean_object* v_map_4894_; uint8_t v_hasTrace_4895_; lean_object* v___x_4897_; uint8_t v_isShared_4898_; uint8_t v_isSharedCheck_4909_; 
v_map_4894_ = lean_ctor_get(v_o_4891_, 0);
v_hasTrace_4895_ = lean_ctor_get_uint8(v_o_4891_, sizeof(void*)*1);
v_isSharedCheck_4909_ = !lean_is_exclusive(v_o_4891_);
if (v_isSharedCheck_4909_ == 0)
{
v___x_4897_ = v_o_4891_;
v_isShared_4898_ = v_isSharedCheck_4909_;
goto v_resetjp_4896_;
}
else
{
lean_inc(v_map_4894_);
lean_dec(v_o_4891_);
v___x_4897_ = lean_box(0);
v_isShared_4898_ = v_isSharedCheck_4909_;
goto v_resetjp_4896_;
}
v_resetjp_4896_:
{
lean_object* v___x_4899_; lean_object* v___x_4900_; 
v___x_4899_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_4899_, 0, v_v_4893_);
lean_inc(v_k_4892_);
v___x_4900_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_4892_, v___x_4899_, v_map_4894_);
if (v_hasTrace_4895_ == 0)
{
lean_object* v___x_4901_; uint8_t v___x_4902_; lean_object* v___x_4904_; 
v___x_4901_ = ((lean_object*)(l_Lean_Options_set___at___00Lake_BuiltinLint_run_spec__0___closed__1));
v___x_4902_ = l_Lean_Name_isPrefixOf(v___x_4901_, v_k_4892_);
lean_dec(v_k_4892_);
if (v_isShared_4898_ == 0)
{
lean_ctor_set(v___x_4897_, 0, v___x_4900_);
v___x_4904_ = v___x_4897_;
goto v_reusejp_4903_;
}
else
{
lean_object* v_reuseFailAlloc_4905_; 
v_reuseFailAlloc_4905_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_4905_, 0, v___x_4900_);
v___x_4904_ = v_reuseFailAlloc_4905_;
goto v_reusejp_4903_;
}
v_reusejp_4903_:
{
lean_ctor_set_uint8(v___x_4904_, sizeof(void*)*1, v___x_4902_);
return v___x_4904_;
}
}
else
{
lean_object* v___x_4907_; 
lean_dec(v_k_4892_);
if (v_isShared_4898_ == 0)
{
lean_ctor_set(v___x_4897_, 0, v___x_4900_);
v___x_4907_ = v___x_4897_;
goto v_reusejp_4906_;
}
else
{
lean_object* v_reuseFailAlloc_4908_; 
v_reuseFailAlloc_4908_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_4908_, 0, v___x_4900_);
lean_ctor_set_uint8(v_reuseFailAlloc_4908_, sizeof(void*)*1, v_hasTrace_4895_);
v___x_4907_ = v_reuseFailAlloc_4908_;
goto v_reusejp_4906_;
}
v_reusejp_4906_:
{
return v___x_4907_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lake_BuiltinLint_run_spec__0___boxed(lean_object* v_o_4910_, lean_object* v_k_4911_, lean_object* v_v_4912_){
_start:
{
uint8_t v_v_boxed_4913_; lean_object* v_res_4914_; 
v_v_boxed_4913_ = lean_unbox(v_v_4912_);
v_res_4914_ = l_Lean_Options_set___at___00Lake_BuiltinLint_run_spec__0(v_o_4910_, v_k_4911_, v_v_boxed_4913_);
return v_res_4914_;
}
}
LEAN_EXPORT lean_object* l_IO_println___at___00Lake_BuiltinLint_run_spec__4(lean_object* v_s_4915_){
_start:
{
lean_object* v___x_4917_; lean_object* v___x_4918_; uint32_t v___x_4919_; lean_object* v___x_4920_; lean_object* v___x_4921_; 
v___x_4917_ = lean_unsigned_to_nat(80u);
v___x_4918_ = l_Lean_Json_pretty(v_s_4915_, v___x_4917_);
v___x_4919_ = 10;
v___x_4920_ = lean_string_push(v___x_4918_, v___x_4919_);
v___x_4921_ = l_IO_print___at___00IO_println___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__13_spec__22(v___x_4920_);
return v___x_4921_;
}
}
LEAN_EXPORT lean_object* l_IO_println___at___00Lake_BuiltinLint_run_spec__4___boxed(lean_object* v_s_4922_, lean_object* v_a_4923_){
_start:
{
lean_object* v_res_4924_; 
v_res_4924_ = l_IO_println___at___00Lake_BuiltinLint_run_spec__4(v_s_4922_);
return v_res_4924_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_BuiltinLint_run_spec__5(lean_object* v_as_4925_, size_t v_sz_4926_, size_t v_i_4927_, lean_object* v_b_4928_){
_start:
{
uint8_t v___x_4930_; 
v___x_4930_ = lean_usize_dec_lt(v_i_4927_, v_sz_4926_);
if (v___x_4930_ == 0)
{
lean_object* v___x_4931_; 
v___x_4931_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4931_, 0, v_b_4928_);
return v___x_4931_;
}
else
{
lean_object* v___x_4932_; lean_object* v_a_4933_; lean_object* v___x_4934_; lean_object* v___x_4935_; 
v___x_4932_ = lean_box(0);
v_a_4933_ = lean_array_uget_borrowed(v_as_4925_, v_i_4927_);
lean_inc(v_a_4933_);
v___x_4934_ = l_Lean_Linter_CodeQuality_instToJsonEntry_toJson(v_a_4933_);
v___x_4935_ = l_IO_println___at___00Lake_BuiltinLint_run_spec__4(v___x_4934_);
if (lean_ptr_tag(v___x_4935_) == 0)
{
size_t v___x_4936_; size_t v___x_4937_; 
lean_dec_ref_known(v___x_4935_, 1);
v___x_4936_ = ((size_t)1ULL);
v___x_4937_ = lean_usize_add(v_i_4927_, v___x_4936_);
v_i_4927_ = v___x_4937_;
v_b_4928_ = v___x_4932_;
goto _start;
}
else
{
return v___x_4935_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_BuiltinLint_run_spec__5___boxed(lean_object* v_as_4939_, lean_object* v_sz_4940_, lean_object* v_i_4941_, lean_object* v_b_4942_, lean_object* v___y_4943_){
_start:
{
size_t v_sz_boxed_4944_; size_t v_i_boxed_4945_; lean_object* v_res_4946_; 
v_sz_boxed_4944_ = lean_unbox_usize(v_sz_4940_);
lean_dec(v_sz_4940_);
v_i_boxed_4945_ = lean_unbox_usize(v_i_4941_);
lean_dec(v_i_4941_);
v_res_4946_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_BuiltinLint_run_spec__5(v_as_4939_, v_sz_boxed_4944_, v_i_boxed_4945_, v_b_4942_);
lean_dec_ref(v_as_4939_);
return v_res_4946_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_BuiltinLint_run_spec__1(lean_object* v___x_4947_, size_t v_sz_4948_, size_t v_i_4949_, lean_object* v_bs_4950_){
_start:
{
uint8_t v_anyUnlocated_4951_; 
v_anyUnlocated_4951_ = lean_usize_dec_lt(v_i_4949_, v_sz_4948_);
if (v_anyUnlocated_4951_ == 0)
{
return v_bs_4950_;
}
else
{
lean_object* v___x_4952_; uint8_t v_anyFailed_4953_; lean_object* v_xs_4954_; lean_object* v_v_4955_; lean_object* v_bs_x27_4956_; lean_object* v___x_4957_; size_t v___x_4958_; size_t v___x_4959_; lean_object* v___x_4960_; 
v___x_4952_ = lean_unsigned_to_nat(0u);
v_anyFailed_4953_ = lean_nat_dec_eq(v___x_4947_, v___x_4952_);
v_xs_4954_ = lean_ensure_exclusive_array(v_bs_4950_);
v_v_4955_ = lean_array_uget_borrowed(v_xs_4954_, v_i_4949_);
v_bs_x27_4956_ = lean_array_uset_exclusive_no_dec(v_xs_4954_, v_i_4949_, v___x_4952_);
v___x_4957_ = lean_alloc_ctor(0, 1, 3);
lean_ctor_set(v___x_4957_, 0, v_v_4955_);
lean_ctor_set_uint8(v___x_4957_, sizeof(void*)*1, v_anyFailed_4953_);
lean_ctor_set_uint8(v___x_4957_, sizeof(void*)*1 + 1, v_anyUnlocated_4951_);
lean_ctor_set_uint8(v___x_4957_, sizeof(void*)*1 + 2, v_anyFailed_4953_);
v___x_4958_ = ((size_t)1ULL);
v___x_4959_ = lean_usize_add(v_i_4949_, v___x_4958_);
v___x_4960_ = lean_array_uset(v_bs_x27_4956_, v_i_4949_, v___x_4957_);
v_i_4949_ = v___x_4959_;
v_bs_4950_ = v___x_4960_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_BuiltinLint_run_spec__1___boxed(lean_object* v___x_4962_, lean_object* v_sz_4963_, lean_object* v_i_4964_, lean_object* v_bs_4965_){
_start:
{
size_t v_sz_boxed_4966_; size_t v_i_boxed_4967_; lean_object* v_res_4968_; 
v_sz_boxed_4966_ = lean_unbox_usize(v_sz_4963_);
lean_dec(v_sz_4963_);
v_i_boxed_4967_ = lean_unbox_usize(v_i_4964_);
lean_dec(v_i_4964_);
v_res_4968_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_BuiltinLint_run_spec__1(v___x_4962_, v_sz_boxed_4966_, v_i_boxed_4967_, v_bs_4965_);
lean_dec(v___x_4962_);
return v_res_4968_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_BuiltinLint_run_spec__2(lean_object* v_as_4969_, size_t v_i_4970_, size_t v_stop_4971_, lean_object* v_b_4972_){
_start:
{
uint8_t v___x_4973_; 
v___x_4973_ = lean_usize_dec_eq(v_i_4970_, v_stop_4971_);
if (v___x_4973_ == 0)
{
lean_object* v___x_4974_; lean_object* v_fst_4975_; lean_object* v_snd_4976_; uint8_t v___x_4977_; lean_object* v___x_4978_; size_t v___x_4979_; size_t v___x_4980_; 
v___x_4974_ = lean_array_uget_borrowed(v_as_4969_, v_i_4970_);
v_fst_4975_ = lean_ctor_get(v___x_4974_, 0);
v_snd_4976_ = lean_ctor_get(v___x_4974_, 1);
v___x_4977_ = lean_unbox(v_snd_4976_);
lean_inc(v_fst_4975_);
v___x_4978_ = l_Lean_Options_set___at___00Lake_BuiltinLint_run_spec__0(v_b_4972_, v_fst_4975_, v___x_4977_);
v___x_4979_ = ((size_t)1ULL);
v___x_4980_ = lean_usize_add(v_i_4970_, v___x_4979_);
v_i_4970_ = v___x_4980_;
v_b_4972_ = v___x_4978_;
goto _start;
}
else
{
return v_b_4972_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_BuiltinLint_run_spec__2___boxed(lean_object* v_as_4982_, lean_object* v_i_4983_, lean_object* v_stop_4984_, lean_object* v_b_4985_){
_start:
{
size_t v_i_boxed_4986_; size_t v_stop_boxed_4987_; lean_object* v_res_4988_; 
v_i_boxed_4986_ = lean_unbox_usize(v_i_4983_);
lean_dec(v_i_4983_);
v_stop_boxed_4987_ = lean_unbox_usize(v_stop_4984_);
lean_dec(v_stop_4984_);
v_res_4988_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_BuiltinLint_run_spec__2(v_as_4982_, v_i_boxed_4986_, v_stop_boxed_4987_, v_b_4985_);
lean_dec_ref(v_as_4982_);
return v_res_4988_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_BuiltinLint_run_spec__3(lean_object* v___x_4998_, lean_object* v_checkImports_4999_, lean_object* v_args_5000_, lean_object* v___x_5001_, lean_object* v_as_5002_, size_t v_sz_5003_, size_t v_i_5004_, lean_object* v_b_5005_){
_start:
{
lean_object* v_a_5008_; lean_object* v___x_5012_; uint8_t v_anyFailed_5013_; uint8_t v_anyUnlocated_5014_; lean_object* v___x_5015_; lean_object* v_envLinterModule_5016_; uint8_t v___x_5017_; 
v___x_5012_ = lean_unsigned_to_nat(0u);
v_anyFailed_5013_ = lean_nat_dec_eq(v___x_4998_, v___x_5012_);
v_anyUnlocated_5014_ = 1;
v___x_5015_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_BuiltinLint_run_spec__3___closed__3));
v_envLinterModule_5016_ = lean_alloc_ctor(0, 1, 3);
lean_ctor_set(v_envLinterModule_5016_, 0, v___x_5015_);
lean_ctor_set_uint8(v_envLinterModule_5016_, sizeof(void*)*1, v_anyFailed_5013_);
lean_ctor_set_uint8(v_envLinterModule_5016_, sizeof(void*)*1 + 1, v_anyUnlocated_5014_);
lean_ctor_set_uint8(v_envLinterModule_5016_, sizeof(void*)*1 + 2, v_anyFailed_5013_);
v___x_5017_ = lean_usize_dec_lt(v_i_5004_, v_sz_5003_);
if (v___x_5017_ == 0)
{
lean_object* v___x_5018_; 
lean_dec_ref_known(v_envLinterModule_5016_, 1);
lean_dec(v___x_5001_);
v___x_5018_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5018_, 0, v_b_5005_);
return v___x_5018_;
}
else
{
lean_object* v_snd_5019_; lean_object* v_snd_5020_; lean_object* v_snd_5021_; lean_object* v_snd_5022_; lean_object* v_fst_5023_; lean_object* v___x_5025_; uint8_t v_isShared_5026_; uint8_t v_isSharedCheck_5333_; 
v_snd_5019_ = lean_ctor_get(v_b_5005_, 1);
lean_inc(v_snd_5019_);
v_snd_5020_ = lean_ctor_get(v_snd_5019_, 1);
lean_inc(v_snd_5020_);
v_snd_5021_ = lean_ctor_get(v_snd_5020_, 1);
lean_inc(v_snd_5021_);
v_snd_5022_ = lean_ctor_get(v_snd_5021_, 1);
lean_inc(v_snd_5022_);
v_fst_5023_ = lean_ctor_get(v_b_5005_, 0);
v_isSharedCheck_5333_ = !lean_is_exclusive(v_b_5005_);
if (v_isSharedCheck_5333_ == 0)
{
lean_object* v_unused_5334_; 
v_unused_5334_ = lean_ctor_get(v_b_5005_, 1);
lean_dec(v_unused_5334_);
v___x_5025_ = v_b_5005_;
v_isShared_5026_ = v_isSharedCheck_5333_;
goto v_resetjp_5024_;
}
else
{
lean_inc(v_fst_5023_);
lean_dec(v_b_5005_);
v___x_5025_ = lean_box(0);
v_isShared_5026_ = v_isSharedCheck_5333_;
goto v_resetjp_5024_;
}
v_resetjp_5024_:
{
lean_object* v_fst_5027_; lean_object* v___x_5029_; uint8_t v_isShared_5030_; uint8_t v_isSharedCheck_5331_; 
v_fst_5027_ = lean_ctor_get(v_snd_5019_, 0);
v_isSharedCheck_5331_ = !lean_is_exclusive(v_snd_5019_);
if (v_isSharedCheck_5331_ == 0)
{
lean_object* v_unused_5332_; 
v_unused_5332_ = lean_ctor_get(v_snd_5019_, 1);
lean_dec(v_unused_5332_);
v___x_5029_ = v_snd_5019_;
v_isShared_5030_ = v_isSharedCheck_5331_;
goto v_resetjp_5028_;
}
else
{
lean_inc(v_fst_5027_);
lean_dec(v_snd_5019_);
v___x_5029_ = lean_box(0);
v_isShared_5030_ = v_isSharedCheck_5331_;
goto v_resetjp_5028_;
}
v_resetjp_5028_:
{
lean_object* v_fst_5031_; lean_object* v___x_5033_; uint8_t v_isShared_5034_; uint8_t v_isSharedCheck_5329_; 
v_fst_5031_ = lean_ctor_get(v_snd_5020_, 0);
v_isSharedCheck_5329_ = !lean_is_exclusive(v_snd_5020_);
if (v_isSharedCheck_5329_ == 0)
{
lean_object* v_unused_5330_; 
v_unused_5330_ = lean_ctor_get(v_snd_5020_, 1);
lean_dec(v_unused_5330_);
v___x_5033_ = v_snd_5020_;
v_isShared_5034_ = v_isSharedCheck_5329_;
goto v_resetjp_5032_;
}
else
{
lean_inc(v_fst_5031_);
lean_dec(v_snd_5020_);
v___x_5033_ = lean_box(0);
v_isShared_5034_ = v_isSharedCheck_5329_;
goto v_resetjp_5032_;
}
v_resetjp_5032_:
{
lean_object* v_fst_5035_; lean_object* v___x_5037_; uint8_t v_isShared_5038_; uint8_t v_isSharedCheck_5327_; 
v_fst_5035_ = lean_ctor_get(v_snd_5021_, 0);
v_isSharedCheck_5327_ = !lean_is_exclusive(v_snd_5021_);
if (v_isSharedCheck_5327_ == 0)
{
lean_object* v_unused_5328_; 
v_unused_5328_ = lean_ctor_get(v_snd_5021_, 1);
lean_dec(v_unused_5328_);
v___x_5037_ = v_snd_5021_;
v_isShared_5038_ = v_isSharedCheck_5327_;
goto v_resetjp_5036_;
}
else
{
lean_inc(v_fst_5035_);
lean_dec(v_snd_5021_);
v___x_5037_ = lean_box(0);
v_isShared_5038_ = v_isSharedCheck_5327_;
goto v_resetjp_5036_;
}
v_resetjp_5036_:
{
lean_object* v_fst_5039_; lean_object* v_snd_5040_; lean_object* v___x_5042_; uint8_t v_isShared_5043_; uint8_t v_isSharedCheck_5326_; 
v_fst_5039_ = lean_ctor_get(v_snd_5022_, 0);
v_snd_5040_ = lean_ctor_get(v_snd_5022_, 1);
v_isSharedCheck_5326_ = !lean_is_exclusive(v_snd_5022_);
if (v_isSharedCheck_5326_ == 0)
{
v___x_5042_ = v_snd_5022_;
v_isShared_5043_ = v_isSharedCheck_5326_;
goto v_resetjp_5041_;
}
else
{
lean_inc(v_snd_5040_);
lean_inc(v_fst_5039_);
lean_dec(v_snd_5022_);
v___x_5042_ = lean_box(0);
v_isShared_5043_ = v_isSharedCheck_5326_;
goto v_resetjp_5041_;
}
v_resetjp_5041_:
{
lean_object* v_a_5044_; lean_object* v___y_5046_; lean_object* v___y_5047_; uint8_t v_anyFailed_5048_; uint8_t v_anyUnlocated_5049_; lean_object* v_records_5050_; lean_object* v_codeQualityEntries_5051_; lean_object* v___y_5198_; lean_object* v___y_5199_; uint8_t v_anyFailed_5200_; uint8_t v_anyUnlocated_5201_; lean_object* v_records_5202_; lean_object* v_codeQualityEntries_5203_; lean_object* v___y_5221_; lean_object* v___y_5222_; lean_object* v___x_5263_; lean_object* v___x_5264_; 
v_a_5044_ = lean_array_uget_borrowed(v_as_5002_, v_i_5004_);
v___x_5263_ = lean_enable_initializer_execution();
lean_inc(v_a_5044_);
v___x_5264_ = l_Lean_findOLean(v_a_5044_);
if (lean_ptr_tag(v___x_5264_) == 0)
{
lean_object* v_a_5265_; lean_object* v___x_5266_; 
v_a_5265_ = lean_ctor_get(v___x_5264_, 0);
lean_inc(v_a_5265_);
lean_dec_ref_known(v___x_5264_, 1);
v___x_5266_ = l_Lean_readModuleData(v_a_5265_);
lean_dec(v_a_5265_);
if (lean_ptr_tag(v___x_5266_) == 0)
{
lean_object* v_a_5267_; lean_object* v_fst_5268_; lean_object* v_snd_5269_; uint8_t v___x_5270_; uint8_t v___y_5272_; 
v_a_5267_ = lean_ctor_get(v___x_5266_, 0);
lean_inc(v_a_5267_);
lean_dec_ref_known(v___x_5266_, 1);
v_fst_5268_ = lean_ctor_get(v_a_5267_, 0);
lean_inc(v_fst_5268_);
v_snd_5269_ = lean_ctor_get(v_a_5267_, 1);
lean_inc(v_snd_5269_);
lean_dec(v_a_5267_);
v___x_5270_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_getIsModule(v_fst_5268_);
lean_dec(v_fst_5268_);
if (v___x_5270_ == 0)
{
uint8_t v___x_5308_; 
v___x_5308_ = 2;
v___y_5272_ = v___x_5308_;
goto v___jp_5271_;
}
else
{
uint8_t v___x_5309_; 
v___x_5309_ = 1;
v___y_5272_ = v___x_5309_;
goto v___jp_5271_;
}
v___jp_5271_:
{
lean_object* v___x_5273_; 
v___x_5273_ = lean_compacted_region_free(v_snd_5269_);
if (lean_ptr_tag(v___x_5273_) == 0)
{
lean_object* v___x_5274_; lean_object* v___x_5275_; lean_object* v___x_5276_; lean_object* v___x_5277_; lean_object* v___x_5278_; lean_object* v___x_5279_; lean_object* v___x_5280_; uint32_t v___x_5281_; lean_object* v___x_5282_; lean_object* v___x_5283_; lean_object* v___x_5284_; 
lean_dec_ref_known(v___x_5273_, 1);
lean_inc(v_a_5044_);
v___x_5274_ = lean_alloc_ctor(0, 1, 3);
lean_ctor_set(v___x_5274_, 0, v_a_5044_);
lean_ctor_set_uint8(v___x_5274_, sizeof(void*)*1, v_anyFailed_5013_);
lean_ctor_set_uint8(v___x_5274_, sizeof(void*)*1 + 1, v_anyUnlocated_5014_);
lean_ctor_set_uint8(v___x_5274_, sizeof(void*)*1 + 2, v_anyFailed_5013_);
v___x_5275_ = lean_unsigned_to_nat(2u);
v___x_5276_ = lean_mk_empty_array_with_capacity(v___x_5275_);
v___x_5277_ = lean_array_push(v___x_5276_, v___x_5274_);
v___x_5278_ = lean_array_push(v___x_5277_, v_envLinterModule_5016_);
v___x_5279_ = l_Array_append___redArg(v___x_5278_, v_checkImports_4999_);
v___x_5280_ = l_Lean_Options_empty;
v___x_5281_ = 1024;
v___x_5282_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_BuiltinLint_run_spec__3___closed__4));
v___x_5283_ = lean_box(1);
v___x_5284_ = l_Lean_importModules(v___x_5279_, v___x_5280_, v___x_5281_, v___x_5282_, v_anyFailed_5013_, v_anyUnlocated_5014_, v___y_5272_, v___x_5283_, v_anyFailed_5013_);
if (lean_ptr_tag(v___x_5284_) == 0)
{
lean_object* v_a_5285_; lean_object* v_linterOverrides_5286_; lean_object* v___x_5287_; uint8_t v___x_5288_; 
v_a_5285_ = lean_ctor_get(v___x_5284_, 0);
lean_inc(v_a_5285_);
lean_dec_ref_known(v___x_5284_, 1);
v_linterOverrides_5286_ = lean_ctor_get(v_args_5000_, 0);
v___x_5287_ = lean_array_get_size(v_linterOverrides_5286_);
v___x_5288_ = lean_nat_dec_lt(v___x_5012_, v___x_5287_);
if (v___x_5288_ == 0)
{
v___y_5221_ = v_a_5285_;
v___y_5222_ = v___x_5280_;
goto v___jp_5220_;
}
else
{
size_t v___x_5289_; size_t v___x_5290_; lean_object* v___x_5291_; 
v___x_5289_ = ((size_t)0ULL);
v___x_5290_ = lean_usize_of_nat(v___x_5287_);
v___x_5291_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_BuiltinLint_run_spec__2(v_linterOverrides_5286_, v___x_5289_, v___x_5290_, v___x_5280_);
v___y_5221_ = v_a_5285_;
v___y_5222_ = v___x_5291_;
goto v___jp_5220_;
}
}
else
{
lean_object* v_a_5292_; lean_object* v___x_5294_; uint8_t v_isShared_5295_; uint8_t v_isSharedCheck_5299_; 
lean_del_object(v___x_5042_);
lean_dec(v_snd_5040_);
lean_dec(v_fst_5039_);
lean_del_object(v___x_5037_);
lean_dec(v_fst_5035_);
lean_del_object(v___x_5033_);
lean_dec(v_fst_5031_);
lean_del_object(v___x_5029_);
lean_dec(v_fst_5027_);
lean_del_object(v___x_5025_);
lean_dec(v_fst_5023_);
lean_dec(v___x_5001_);
v_a_5292_ = lean_ctor_get(v___x_5284_, 0);
v_isSharedCheck_5299_ = !lean_is_exclusive(v___x_5284_);
if (v_isSharedCheck_5299_ == 0)
{
v___x_5294_ = v___x_5284_;
v_isShared_5295_ = v_isSharedCheck_5299_;
goto v_resetjp_5293_;
}
else
{
lean_inc(v_a_5292_);
lean_dec(v___x_5284_);
v___x_5294_ = lean_box(0);
v_isShared_5295_ = v_isSharedCheck_5299_;
goto v_resetjp_5293_;
}
v_resetjp_5293_:
{
lean_object* v___x_5297_; 
if (v_isShared_5295_ == 0)
{
v___x_5297_ = v___x_5294_;
goto v_reusejp_5296_;
}
else
{
lean_object* v_reuseFailAlloc_5298_; 
v_reuseFailAlloc_5298_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5298_, 0, v_a_5292_);
v___x_5297_ = v_reuseFailAlloc_5298_;
goto v_reusejp_5296_;
}
v_reusejp_5296_:
{
return v___x_5297_;
}
}
}
}
else
{
lean_object* v_a_5300_; lean_object* v___x_5302_; uint8_t v_isShared_5303_; uint8_t v_isSharedCheck_5307_; 
lean_del_object(v___x_5042_);
lean_dec(v_snd_5040_);
lean_dec(v_fst_5039_);
lean_del_object(v___x_5037_);
lean_dec(v_fst_5035_);
lean_del_object(v___x_5033_);
lean_dec(v_fst_5031_);
lean_del_object(v___x_5029_);
lean_dec(v_fst_5027_);
lean_del_object(v___x_5025_);
lean_dec(v_fst_5023_);
lean_dec_ref_known(v_envLinterModule_5016_, 1);
lean_dec(v___x_5001_);
v_a_5300_ = lean_ctor_get(v___x_5273_, 0);
v_isSharedCheck_5307_ = !lean_is_exclusive(v___x_5273_);
if (v_isSharedCheck_5307_ == 0)
{
v___x_5302_ = v___x_5273_;
v_isShared_5303_ = v_isSharedCheck_5307_;
goto v_resetjp_5301_;
}
else
{
lean_inc(v_a_5300_);
lean_dec(v___x_5273_);
v___x_5302_ = lean_box(0);
v_isShared_5303_ = v_isSharedCheck_5307_;
goto v_resetjp_5301_;
}
v_resetjp_5301_:
{
lean_object* v___x_5305_; 
if (v_isShared_5303_ == 0)
{
v___x_5305_ = v___x_5302_;
goto v_reusejp_5304_;
}
else
{
lean_object* v_reuseFailAlloc_5306_; 
v_reuseFailAlloc_5306_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5306_, 0, v_a_5300_);
v___x_5305_ = v_reuseFailAlloc_5306_;
goto v_reusejp_5304_;
}
v_reusejp_5304_:
{
return v___x_5305_;
}
}
}
}
}
else
{
lean_object* v_a_5310_; lean_object* v___x_5312_; uint8_t v_isShared_5313_; uint8_t v_isSharedCheck_5317_; 
lean_del_object(v___x_5042_);
lean_dec(v_snd_5040_);
lean_dec(v_fst_5039_);
lean_del_object(v___x_5037_);
lean_dec(v_fst_5035_);
lean_del_object(v___x_5033_);
lean_dec(v_fst_5031_);
lean_del_object(v___x_5029_);
lean_dec(v_fst_5027_);
lean_del_object(v___x_5025_);
lean_dec(v_fst_5023_);
lean_dec_ref_known(v_envLinterModule_5016_, 1);
lean_dec(v___x_5001_);
v_a_5310_ = lean_ctor_get(v___x_5266_, 0);
v_isSharedCheck_5317_ = !lean_is_exclusive(v___x_5266_);
if (v_isSharedCheck_5317_ == 0)
{
v___x_5312_ = v___x_5266_;
v_isShared_5313_ = v_isSharedCheck_5317_;
goto v_resetjp_5311_;
}
else
{
lean_inc(v_a_5310_);
lean_dec(v___x_5266_);
v___x_5312_ = lean_box(0);
v_isShared_5313_ = v_isSharedCheck_5317_;
goto v_resetjp_5311_;
}
v_resetjp_5311_:
{
lean_object* v___x_5315_; 
if (v_isShared_5313_ == 0)
{
v___x_5315_ = v___x_5312_;
goto v_reusejp_5314_;
}
else
{
lean_object* v_reuseFailAlloc_5316_; 
v_reuseFailAlloc_5316_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5316_, 0, v_a_5310_);
v___x_5315_ = v_reuseFailAlloc_5316_;
goto v_reusejp_5314_;
}
v_reusejp_5314_:
{
return v___x_5315_;
}
}
}
}
else
{
lean_object* v_a_5318_; lean_object* v___x_5320_; uint8_t v_isShared_5321_; uint8_t v_isSharedCheck_5325_; 
lean_del_object(v___x_5042_);
lean_dec(v_snd_5040_);
lean_dec(v_fst_5039_);
lean_del_object(v___x_5037_);
lean_dec(v_fst_5035_);
lean_del_object(v___x_5033_);
lean_dec(v_fst_5031_);
lean_del_object(v___x_5029_);
lean_dec(v_fst_5027_);
lean_del_object(v___x_5025_);
lean_dec(v_fst_5023_);
lean_dec_ref_known(v_envLinterModule_5016_, 1);
lean_dec(v___x_5001_);
v_a_5318_ = lean_ctor_get(v___x_5264_, 0);
v_isSharedCheck_5325_ = !lean_is_exclusive(v___x_5264_);
if (v_isSharedCheck_5325_ == 0)
{
v___x_5320_ = v___x_5264_;
v_isShared_5321_ = v_isSharedCheck_5325_;
goto v_resetjp_5319_;
}
else
{
lean_inc(v_a_5318_);
lean_dec(v___x_5264_);
v___x_5320_ = lean_box(0);
v_isShared_5321_ = v_isSharedCheck_5325_;
goto v_resetjp_5319_;
}
v_resetjp_5319_:
{
lean_object* v___x_5323_; 
if (v_isShared_5321_ == 0)
{
v___x_5323_ = v___x_5320_;
goto v_reusejp_5322_;
}
else
{
lean_object* v_reuseFailAlloc_5324_; 
v_reuseFailAlloc_5324_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5324_, 0, v_a_5318_);
v___x_5323_ = v_reuseFailAlloc_5324_;
goto v_reusejp_5322_;
}
v_reusejp_5322_:
{
return v___x_5323_;
}
}
}
v___jp_5045_:
{
uint8_t v_mode_5052_; uint8_t v___x_5053_; uint8_t v___x_5054_; 
v_mode_5052_ = lean_ctor_get_uint8(v_args_5000_, sizeof(void*)*4 + 1);
v___x_5053_ = 2;
v___x_5054_ = l_Lake_BuiltinLint_instBEqMode_beq(v_mode_5052_, v___x_5053_);
if (v___x_5054_ == 0)
{
lean_object* v___x_5055_; lean_object* v___x_5056_; 
v___x_5055_ = l_Lean_Name_getRoot(v_a_5044_);
lean_inc(v___x_5001_);
v___x_5056_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks(v_args_5000_, v___y_5047_, v___x_5001_, v___y_5046_, v___x_5055_, v_fst_5039_);
lean_dec_ref(v___y_5047_);
if (lean_ptr_tag(v___x_5056_) == 0)
{
lean_object* v_a_5057_; lean_object* v_outcome_5058_; 
v_a_5057_ = lean_ctor_get(v___x_5056_, 0);
lean_inc(v_a_5057_);
lean_dec_ref_known(v___x_5056_, 1);
v_outcome_5058_ = lean_ctor_get(v_a_5057_, 0);
if (lean_ptr_tag(v_outcome_5058_) == 0)
{
uint8_t v_failed_5059_; 
v_failed_5059_ = lean_ctor_get_uint8(v_outcome_5058_, 0);
if (v_failed_5059_ == 0)
{
lean_object* v_checkedModules_5060_; lean_object* v___x_5062_; 
v_checkedModules_5060_ = lean_ctor_get(v_a_5057_, 1);
lean_inc(v_checkedModules_5060_);
lean_dec(v_a_5057_);
if (v_isShared_5043_ == 0)
{
lean_ctor_set(v___x_5042_, 0, v_checkedModules_5060_);
v___x_5062_ = v___x_5042_;
goto v_reusejp_5061_;
}
else
{
lean_object* v_reuseFailAlloc_5077_; 
v_reuseFailAlloc_5077_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5077_, 0, v_checkedModules_5060_);
lean_ctor_set(v_reuseFailAlloc_5077_, 1, v_snd_5040_);
v___x_5062_ = v_reuseFailAlloc_5077_;
goto v_reusejp_5061_;
}
v_reusejp_5061_:
{
lean_object* v___x_5064_; 
if (v_isShared_5038_ == 0)
{
lean_ctor_set(v___x_5037_, 1, v___x_5062_);
lean_ctor_set(v___x_5037_, 0, v_codeQualityEntries_5051_);
v___x_5064_ = v___x_5037_;
goto v_reusejp_5063_;
}
else
{
lean_object* v_reuseFailAlloc_5076_; 
v_reuseFailAlloc_5076_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5076_, 0, v_codeQualityEntries_5051_);
lean_ctor_set(v_reuseFailAlloc_5076_, 1, v___x_5062_);
v___x_5064_ = v_reuseFailAlloc_5076_;
goto v_reusejp_5063_;
}
v_reusejp_5063_:
{
lean_object* v___x_5066_; 
if (v_isShared_5034_ == 0)
{
lean_ctor_set(v___x_5033_, 1, v___x_5064_);
lean_ctor_set(v___x_5033_, 0, v_records_5050_);
v___x_5066_ = v___x_5033_;
goto v_reusejp_5065_;
}
else
{
lean_object* v_reuseFailAlloc_5075_; 
v_reuseFailAlloc_5075_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5075_, 0, v_records_5050_);
lean_ctor_set(v_reuseFailAlloc_5075_, 1, v___x_5064_);
v___x_5066_ = v_reuseFailAlloc_5075_;
goto v_reusejp_5065_;
}
v_reusejp_5065_:
{
lean_object* v___x_5067_; lean_object* v___x_5069_; 
v___x_5067_ = lean_box(v_anyUnlocated_5049_);
if (v_isShared_5030_ == 0)
{
lean_ctor_set(v___x_5029_, 1, v___x_5066_);
lean_ctor_set(v___x_5029_, 0, v___x_5067_);
v___x_5069_ = v___x_5029_;
goto v_reusejp_5068_;
}
else
{
lean_object* v_reuseFailAlloc_5074_; 
v_reuseFailAlloc_5074_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5074_, 0, v___x_5067_);
lean_ctor_set(v_reuseFailAlloc_5074_, 1, v___x_5066_);
v___x_5069_ = v_reuseFailAlloc_5074_;
goto v_reusejp_5068_;
}
v_reusejp_5068_:
{
lean_object* v___x_5070_; lean_object* v___x_5072_; 
v___x_5070_ = lean_box(v_anyFailed_5048_);
if (v_isShared_5026_ == 0)
{
lean_ctor_set(v___x_5025_, 1, v___x_5069_);
lean_ctor_set(v___x_5025_, 0, v___x_5070_);
v___x_5072_ = v___x_5025_;
goto v_reusejp_5071_;
}
else
{
lean_object* v_reuseFailAlloc_5073_; 
v_reuseFailAlloc_5073_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5073_, 0, v___x_5070_);
lean_ctor_set(v_reuseFailAlloc_5073_, 1, v___x_5069_);
v___x_5072_ = v_reuseFailAlloc_5073_;
goto v_reusejp_5071_;
}
v_reusejp_5071_:
{
v_a_5008_ = v___x_5072_;
goto v___jp_5007_;
}
}
}
}
}
}
else
{
lean_object* v_checkedModules_5078_; lean_object* v___x_5080_; 
v_checkedModules_5078_ = lean_ctor_get(v_a_5057_, 1);
lean_inc(v_checkedModules_5078_);
lean_dec(v_a_5057_);
if (v_isShared_5043_ == 0)
{
lean_ctor_set(v___x_5042_, 0, v_checkedModules_5078_);
v___x_5080_ = v___x_5042_;
goto v_reusejp_5079_;
}
else
{
lean_object* v_reuseFailAlloc_5095_; 
v_reuseFailAlloc_5095_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5095_, 0, v_checkedModules_5078_);
lean_ctor_set(v_reuseFailAlloc_5095_, 1, v_snd_5040_);
v___x_5080_ = v_reuseFailAlloc_5095_;
goto v_reusejp_5079_;
}
v_reusejp_5079_:
{
lean_object* v___x_5082_; 
if (v_isShared_5038_ == 0)
{
lean_ctor_set(v___x_5037_, 1, v___x_5080_);
lean_ctor_set(v___x_5037_, 0, v_codeQualityEntries_5051_);
v___x_5082_ = v___x_5037_;
goto v_reusejp_5081_;
}
else
{
lean_object* v_reuseFailAlloc_5094_; 
v_reuseFailAlloc_5094_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5094_, 0, v_codeQualityEntries_5051_);
lean_ctor_set(v_reuseFailAlloc_5094_, 1, v___x_5080_);
v___x_5082_ = v_reuseFailAlloc_5094_;
goto v_reusejp_5081_;
}
v_reusejp_5081_:
{
lean_object* v___x_5084_; 
if (v_isShared_5034_ == 0)
{
lean_ctor_set(v___x_5033_, 1, v___x_5082_);
lean_ctor_set(v___x_5033_, 0, v_records_5050_);
v___x_5084_ = v___x_5033_;
goto v_reusejp_5083_;
}
else
{
lean_object* v_reuseFailAlloc_5093_; 
v_reuseFailAlloc_5093_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5093_, 0, v_records_5050_);
lean_ctor_set(v_reuseFailAlloc_5093_, 1, v___x_5082_);
v___x_5084_ = v_reuseFailAlloc_5093_;
goto v_reusejp_5083_;
}
v_reusejp_5083_:
{
lean_object* v___x_5085_; lean_object* v___x_5087_; 
v___x_5085_ = lean_box(v_anyUnlocated_5049_);
if (v_isShared_5030_ == 0)
{
lean_ctor_set(v___x_5029_, 1, v___x_5084_);
lean_ctor_set(v___x_5029_, 0, v___x_5085_);
v___x_5087_ = v___x_5029_;
goto v_reusejp_5086_;
}
else
{
lean_object* v_reuseFailAlloc_5092_; 
v_reuseFailAlloc_5092_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5092_, 0, v___x_5085_);
lean_ctor_set(v_reuseFailAlloc_5092_, 1, v___x_5084_);
v___x_5087_ = v_reuseFailAlloc_5092_;
goto v_reusejp_5086_;
}
v_reusejp_5086_:
{
lean_object* v___x_5088_; lean_object* v___x_5090_; 
v___x_5088_ = lean_box(v_anyUnlocated_5014_);
if (v_isShared_5026_ == 0)
{
lean_ctor_set(v___x_5025_, 1, v___x_5087_);
lean_ctor_set(v___x_5025_, 0, v___x_5088_);
v___x_5090_ = v___x_5025_;
goto v_reusejp_5089_;
}
else
{
lean_object* v_reuseFailAlloc_5091_; 
v_reuseFailAlloc_5091_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5091_, 0, v___x_5088_);
lean_ctor_set(v_reuseFailAlloc_5091_, 1, v___x_5087_);
v___x_5090_ = v_reuseFailAlloc_5091_;
goto v_reusejp_5089_;
}
v_reusejp_5089_:
{
v_a_5008_ = v___x_5090_;
goto v___jp_5007_;
}
}
}
}
}
}
}
else
{
lean_object* v_checkedModules_5096_; lean_object* v_records_5097_; uint8_t v_unlocated_5098_; lean_object* v___x_5099_; 
lean_inc_ref(v_outcome_5058_);
v_checkedModules_5096_ = lean_ctor_get(v_a_5057_, 1);
lean_inc(v_checkedModules_5096_);
lean_dec(v_a_5057_);
v_records_5097_ = lean_ctor_get(v_outcome_5058_, 0);
lean_inc_ref(v_records_5097_);
v_unlocated_5098_ = lean_ctor_get_uint8(v_outcome_5058_, sizeof(void*)*1);
lean_dec_ref_known(v_outcome_5058_, 1);
v___x_5099_ = l_Array_append___redArg(v_records_5050_, v_records_5097_);
lean_dec_ref(v_records_5097_);
if (v_unlocated_5098_ == 0)
{
lean_object* v___x_5101_; 
if (v_isShared_5043_ == 0)
{
lean_ctor_set(v___x_5042_, 0, v_checkedModules_5096_);
v___x_5101_ = v___x_5042_;
goto v_reusejp_5100_;
}
else
{
lean_object* v_reuseFailAlloc_5116_; 
v_reuseFailAlloc_5116_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5116_, 0, v_checkedModules_5096_);
lean_ctor_set(v_reuseFailAlloc_5116_, 1, v_snd_5040_);
v___x_5101_ = v_reuseFailAlloc_5116_;
goto v_reusejp_5100_;
}
v_reusejp_5100_:
{
lean_object* v___x_5103_; 
if (v_isShared_5038_ == 0)
{
lean_ctor_set(v___x_5037_, 1, v___x_5101_);
lean_ctor_set(v___x_5037_, 0, v_codeQualityEntries_5051_);
v___x_5103_ = v___x_5037_;
goto v_reusejp_5102_;
}
else
{
lean_object* v_reuseFailAlloc_5115_; 
v_reuseFailAlloc_5115_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5115_, 0, v_codeQualityEntries_5051_);
lean_ctor_set(v_reuseFailAlloc_5115_, 1, v___x_5101_);
v___x_5103_ = v_reuseFailAlloc_5115_;
goto v_reusejp_5102_;
}
v_reusejp_5102_:
{
lean_object* v___x_5105_; 
if (v_isShared_5034_ == 0)
{
lean_ctor_set(v___x_5033_, 1, v___x_5103_);
lean_ctor_set(v___x_5033_, 0, v___x_5099_);
v___x_5105_ = v___x_5033_;
goto v_reusejp_5104_;
}
else
{
lean_object* v_reuseFailAlloc_5114_; 
v_reuseFailAlloc_5114_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5114_, 0, v___x_5099_);
lean_ctor_set(v_reuseFailAlloc_5114_, 1, v___x_5103_);
v___x_5105_ = v_reuseFailAlloc_5114_;
goto v_reusejp_5104_;
}
v_reusejp_5104_:
{
lean_object* v___x_5106_; lean_object* v___x_5108_; 
v___x_5106_ = lean_box(v_anyUnlocated_5049_);
if (v_isShared_5030_ == 0)
{
lean_ctor_set(v___x_5029_, 1, v___x_5105_);
lean_ctor_set(v___x_5029_, 0, v___x_5106_);
v___x_5108_ = v___x_5029_;
goto v_reusejp_5107_;
}
else
{
lean_object* v_reuseFailAlloc_5113_; 
v_reuseFailAlloc_5113_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5113_, 0, v___x_5106_);
lean_ctor_set(v_reuseFailAlloc_5113_, 1, v___x_5105_);
v___x_5108_ = v_reuseFailAlloc_5113_;
goto v_reusejp_5107_;
}
v_reusejp_5107_:
{
lean_object* v___x_5109_; lean_object* v___x_5111_; 
v___x_5109_ = lean_box(v_anyFailed_5048_);
if (v_isShared_5026_ == 0)
{
lean_ctor_set(v___x_5025_, 1, v___x_5108_);
lean_ctor_set(v___x_5025_, 0, v___x_5109_);
v___x_5111_ = v___x_5025_;
goto v_reusejp_5110_;
}
else
{
lean_object* v_reuseFailAlloc_5112_; 
v_reuseFailAlloc_5112_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5112_, 0, v___x_5109_);
lean_ctor_set(v_reuseFailAlloc_5112_, 1, v___x_5108_);
v___x_5111_ = v_reuseFailAlloc_5112_;
goto v_reusejp_5110_;
}
v_reusejp_5110_:
{
v_a_5008_ = v___x_5111_;
goto v___jp_5007_;
}
}
}
}
}
}
else
{
lean_object* v___x_5118_; 
if (v_isShared_5043_ == 0)
{
lean_ctor_set(v___x_5042_, 0, v_checkedModules_5096_);
v___x_5118_ = v___x_5042_;
goto v_reusejp_5117_;
}
else
{
lean_object* v_reuseFailAlloc_5133_; 
v_reuseFailAlloc_5133_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5133_, 0, v_checkedModules_5096_);
lean_ctor_set(v_reuseFailAlloc_5133_, 1, v_snd_5040_);
v___x_5118_ = v_reuseFailAlloc_5133_;
goto v_reusejp_5117_;
}
v_reusejp_5117_:
{
lean_object* v___x_5120_; 
if (v_isShared_5038_ == 0)
{
lean_ctor_set(v___x_5037_, 1, v___x_5118_);
lean_ctor_set(v___x_5037_, 0, v_codeQualityEntries_5051_);
v___x_5120_ = v___x_5037_;
goto v_reusejp_5119_;
}
else
{
lean_object* v_reuseFailAlloc_5132_; 
v_reuseFailAlloc_5132_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5132_, 0, v_codeQualityEntries_5051_);
lean_ctor_set(v_reuseFailAlloc_5132_, 1, v___x_5118_);
v___x_5120_ = v_reuseFailAlloc_5132_;
goto v_reusejp_5119_;
}
v_reusejp_5119_:
{
lean_object* v___x_5122_; 
if (v_isShared_5034_ == 0)
{
lean_ctor_set(v___x_5033_, 1, v___x_5120_);
lean_ctor_set(v___x_5033_, 0, v___x_5099_);
v___x_5122_ = v___x_5033_;
goto v_reusejp_5121_;
}
else
{
lean_object* v_reuseFailAlloc_5131_; 
v_reuseFailAlloc_5131_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5131_, 0, v___x_5099_);
lean_ctor_set(v_reuseFailAlloc_5131_, 1, v___x_5120_);
v___x_5122_ = v_reuseFailAlloc_5131_;
goto v_reusejp_5121_;
}
v_reusejp_5121_:
{
lean_object* v___x_5123_; lean_object* v___x_5125_; 
v___x_5123_ = lean_box(v_anyUnlocated_5014_);
if (v_isShared_5030_ == 0)
{
lean_ctor_set(v___x_5029_, 1, v___x_5122_);
lean_ctor_set(v___x_5029_, 0, v___x_5123_);
v___x_5125_ = v___x_5029_;
goto v_reusejp_5124_;
}
else
{
lean_object* v_reuseFailAlloc_5130_; 
v_reuseFailAlloc_5130_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5130_, 0, v___x_5123_);
lean_ctor_set(v_reuseFailAlloc_5130_, 1, v___x_5122_);
v___x_5125_ = v_reuseFailAlloc_5130_;
goto v_reusejp_5124_;
}
v_reusejp_5124_:
{
lean_object* v___x_5126_; lean_object* v___x_5128_; 
v___x_5126_ = lean_box(v_anyFailed_5048_);
if (v_isShared_5026_ == 0)
{
lean_ctor_set(v___x_5025_, 1, v___x_5125_);
lean_ctor_set(v___x_5025_, 0, v___x_5126_);
v___x_5128_ = v___x_5025_;
goto v_reusejp_5127_;
}
else
{
lean_object* v_reuseFailAlloc_5129_; 
v_reuseFailAlloc_5129_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5129_, 0, v___x_5126_);
lean_ctor_set(v_reuseFailAlloc_5129_, 1, v___x_5125_);
v___x_5128_ = v_reuseFailAlloc_5129_;
goto v_reusejp_5127_;
}
v_reusejp_5127_:
{
v_a_5008_ = v___x_5128_;
goto v___jp_5007_;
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
lean_object* v_a_5134_; lean_object* v___x_5136_; uint8_t v_isShared_5137_; uint8_t v_isSharedCheck_5141_; 
lean_dec_ref(v_codeQualityEntries_5051_);
lean_dec_ref(v_records_5050_);
lean_del_object(v___x_5042_);
lean_dec(v_snd_5040_);
lean_del_object(v___x_5037_);
lean_del_object(v___x_5033_);
lean_del_object(v___x_5029_);
lean_del_object(v___x_5025_);
lean_dec(v___x_5001_);
v_a_5134_ = lean_ctor_get(v___x_5056_, 0);
v_isSharedCheck_5141_ = !lean_is_exclusive(v___x_5056_);
if (v_isSharedCheck_5141_ == 0)
{
v___x_5136_ = v___x_5056_;
v_isShared_5137_ = v_isSharedCheck_5141_;
goto v_resetjp_5135_;
}
else
{
lean_inc(v_a_5134_);
lean_dec(v___x_5056_);
v___x_5136_ = lean_box(0);
v_isShared_5137_ = v_isSharedCheck_5141_;
goto v_resetjp_5135_;
}
v_resetjp_5135_:
{
lean_object* v___x_5139_; 
if (v_isShared_5137_ == 0)
{
v___x_5139_ = v___x_5136_;
goto v_reusejp_5138_;
}
else
{
lean_object* v_reuseFailAlloc_5140_; 
v_reuseFailAlloc_5140_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5140_, 0, v_a_5134_);
v___x_5139_ = v_reuseFailAlloc_5140_;
goto v_reusejp_5138_;
}
v_reusejp_5138_:
{
return v___x_5139_;
}
}
}
}
else
{
lean_object* v___x_5142_; lean_object* v_fst_5143_; lean_object* v_snd_5144_; lean_object* v___x_5146_; uint8_t v_isShared_5147_; uint8_t v_isSharedCheck_5196_; 
lean_del_object(v___x_5025_);
v___x_5142_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_collectRecordedCodeQuality(v_args_5000_, v___y_5047_, v___y_5046_, v_a_5044_, v_snd_5040_);
lean_dec_ref(v___y_5047_);
v_fst_5143_ = lean_ctor_get(v___x_5142_, 0);
v_snd_5144_ = lean_ctor_get(v___x_5142_, 1);
v_isSharedCheck_5196_ = !lean_is_exclusive(v___x_5142_);
if (v_isSharedCheck_5196_ == 0)
{
v___x_5146_ = v___x_5142_;
v_isShared_5147_ = v_isSharedCheck_5196_;
goto v_resetjp_5145_;
}
else
{
lean_inc(v_snd_5144_);
lean_inc(v_fst_5143_);
lean_dec(v___x_5142_);
v___x_5146_ = lean_box(0);
v_isShared_5147_ = v_isSharedCheck_5196_;
goto v_resetjp_5145_;
}
v_resetjp_5145_:
{
lean_object* v___x_5148_; lean_object* v___x_5149_; 
v___x_5148_ = l_Array_append___redArg(v_codeQualityEntries_5051_, v_fst_5143_);
lean_dec(v_fst_5143_);
lean_inc(v_a_5044_);
lean_inc(v___x_5001_);
v___x_5149_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks(v___x_5001_, v___y_5046_, v_a_5044_);
if (lean_ptr_tag(v___x_5149_) == 0)
{
lean_object* v_a_5150_; lean_object* v_entries_5151_; uint8_t v_failed_5152_; lean_object* v___x_5153_; 
v_a_5150_ = lean_ctor_get(v___x_5149_, 0);
lean_inc(v_a_5150_);
lean_dec_ref_known(v___x_5149_, 1);
v_entries_5151_ = lean_ctor_get(v_a_5150_, 0);
lean_inc_ref(v_entries_5151_);
v_failed_5152_ = lean_ctor_get_uint8(v_a_5150_, sizeof(void*)*1);
lean_dec(v_a_5150_);
v___x_5153_ = l_Array_append___redArg(v___x_5148_, v_entries_5151_);
lean_dec_ref(v_entries_5151_);
if (v_failed_5152_ == 0)
{
lean_object* v___x_5155_; 
if (v_isShared_5147_ == 0)
{
lean_ctor_set(v___x_5146_, 0, v_fst_5039_);
v___x_5155_ = v___x_5146_;
goto v_reusejp_5154_;
}
else
{
lean_object* v_reuseFailAlloc_5170_; 
v_reuseFailAlloc_5170_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5170_, 0, v_fst_5039_);
lean_ctor_set(v_reuseFailAlloc_5170_, 1, v_snd_5144_);
v___x_5155_ = v_reuseFailAlloc_5170_;
goto v_reusejp_5154_;
}
v_reusejp_5154_:
{
lean_object* v___x_5157_; 
if (v_isShared_5043_ == 0)
{
lean_ctor_set(v___x_5042_, 1, v___x_5155_);
lean_ctor_set(v___x_5042_, 0, v___x_5153_);
v___x_5157_ = v___x_5042_;
goto v_reusejp_5156_;
}
else
{
lean_object* v_reuseFailAlloc_5169_; 
v_reuseFailAlloc_5169_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5169_, 0, v___x_5153_);
lean_ctor_set(v_reuseFailAlloc_5169_, 1, v___x_5155_);
v___x_5157_ = v_reuseFailAlloc_5169_;
goto v_reusejp_5156_;
}
v_reusejp_5156_:
{
lean_object* v___x_5159_; 
if (v_isShared_5038_ == 0)
{
lean_ctor_set(v___x_5037_, 1, v___x_5157_);
lean_ctor_set(v___x_5037_, 0, v_records_5050_);
v___x_5159_ = v___x_5037_;
goto v_reusejp_5158_;
}
else
{
lean_object* v_reuseFailAlloc_5168_; 
v_reuseFailAlloc_5168_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5168_, 0, v_records_5050_);
lean_ctor_set(v_reuseFailAlloc_5168_, 1, v___x_5157_);
v___x_5159_ = v_reuseFailAlloc_5168_;
goto v_reusejp_5158_;
}
v_reusejp_5158_:
{
lean_object* v___x_5160_; lean_object* v___x_5162_; 
v___x_5160_ = lean_box(v_anyUnlocated_5049_);
if (v_isShared_5034_ == 0)
{
lean_ctor_set(v___x_5033_, 1, v___x_5159_);
lean_ctor_set(v___x_5033_, 0, v___x_5160_);
v___x_5162_ = v___x_5033_;
goto v_reusejp_5161_;
}
else
{
lean_object* v_reuseFailAlloc_5167_; 
v_reuseFailAlloc_5167_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5167_, 0, v___x_5160_);
lean_ctor_set(v_reuseFailAlloc_5167_, 1, v___x_5159_);
v___x_5162_ = v_reuseFailAlloc_5167_;
goto v_reusejp_5161_;
}
v_reusejp_5161_:
{
lean_object* v___x_5163_; lean_object* v___x_5165_; 
v___x_5163_ = lean_box(v_anyFailed_5048_);
if (v_isShared_5030_ == 0)
{
lean_ctor_set(v___x_5029_, 1, v___x_5162_);
lean_ctor_set(v___x_5029_, 0, v___x_5163_);
v___x_5165_ = v___x_5029_;
goto v_reusejp_5164_;
}
else
{
lean_object* v_reuseFailAlloc_5166_; 
v_reuseFailAlloc_5166_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5166_, 0, v___x_5163_);
lean_ctor_set(v_reuseFailAlloc_5166_, 1, v___x_5162_);
v___x_5165_ = v_reuseFailAlloc_5166_;
goto v_reusejp_5164_;
}
v_reusejp_5164_:
{
v_a_5008_ = v___x_5165_;
goto v___jp_5007_;
}
}
}
}
}
}
else
{
lean_object* v___x_5172_; 
if (v_isShared_5147_ == 0)
{
lean_ctor_set(v___x_5146_, 0, v_fst_5039_);
v___x_5172_ = v___x_5146_;
goto v_reusejp_5171_;
}
else
{
lean_object* v_reuseFailAlloc_5187_; 
v_reuseFailAlloc_5187_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5187_, 0, v_fst_5039_);
lean_ctor_set(v_reuseFailAlloc_5187_, 1, v_snd_5144_);
v___x_5172_ = v_reuseFailAlloc_5187_;
goto v_reusejp_5171_;
}
v_reusejp_5171_:
{
lean_object* v___x_5174_; 
if (v_isShared_5043_ == 0)
{
lean_ctor_set(v___x_5042_, 1, v___x_5172_);
lean_ctor_set(v___x_5042_, 0, v___x_5153_);
v___x_5174_ = v___x_5042_;
goto v_reusejp_5173_;
}
else
{
lean_object* v_reuseFailAlloc_5186_; 
v_reuseFailAlloc_5186_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5186_, 0, v___x_5153_);
lean_ctor_set(v_reuseFailAlloc_5186_, 1, v___x_5172_);
v___x_5174_ = v_reuseFailAlloc_5186_;
goto v_reusejp_5173_;
}
v_reusejp_5173_:
{
lean_object* v___x_5176_; 
if (v_isShared_5038_ == 0)
{
lean_ctor_set(v___x_5037_, 1, v___x_5174_);
lean_ctor_set(v___x_5037_, 0, v_records_5050_);
v___x_5176_ = v___x_5037_;
goto v_reusejp_5175_;
}
else
{
lean_object* v_reuseFailAlloc_5185_; 
v_reuseFailAlloc_5185_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5185_, 0, v_records_5050_);
lean_ctor_set(v_reuseFailAlloc_5185_, 1, v___x_5174_);
v___x_5176_ = v_reuseFailAlloc_5185_;
goto v_reusejp_5175_;
}
v_reusejp_5175_:
{
lean_object* v___x_5177_; lean_object* v___x_5179_; 
v___x_5177_ = lean_box(v_anyUnlocated_5049_);
if (v_isShared_5034_ == 0)
{
lean_ctor_set(v___x_5033_, 1, v___x_5176_);
lean_ctor_set(v___x_5033_, 0, v___x_5177_);
v___x_5179_ = v___x_5033_;
goto v_reusejp_5178_;
}
else
{
lean_object* v_reuseFailAlloc_5184_; 
v_reuseFailAlloc_5184_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5184_, 0, v___x_5177_);
lean_ctor_set(v_reuseFailAlloc_5184_, 1, v___x_5176_);
v___x_5179_ = v_reuseFailAlloc_5184_;
goto v_reusejp_5178_;
}
v_reusejp_5178_:
{
lean_object* v___x_5180_; lean_object* v___x_5182_; 
v___x_5180_ = lean_box(v_anyUnlocated_5014_);
if (v_isShared_5030_ == 0)
{
lean_ctor_set(v___x_5029_, 1, v___x_5179_);
lean_ctor_set(v___x_5029_, 0, v___x_5180_);
v___x_5182_ = v___x_5029_;
goto v_reusejp_5181_;
}
else
{
lean_object* v_reuseFailAlloc_5183_; 
v_reuseFailAlloc_5183_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5183_, 0, v___x_5180_);
lean_ctor_set(v_reuseFailAlloc_5183_, 1, v___x_5179_);
v___x_5182_ = v_reuseFailAlloc_5183_;
goto v_reusejp_5181_;
}
v_reusejp_5181_:
{
v_a_5008_ = v___x_5182_;
goto v___jp_5007_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_5188_; lean_object* v___x_5190_; uint8_t v_isShared_5191_; uint8_t v_isSharedCheck_5195_; 
lean_dec_ref(v___x_5148_);
lean_del_object(v___x_5146_);
lean_dec(v_snd_5144_);
lean_dec_ref(v_records_5050_);
lean_del_object(v___x_5042_);
lean_dec(v_fst_5039_);
lean_del_object(v___x_5037_);
lean_del_object(v___x_5033_);
lean_del_object(v___x_5029_);
lean_dec(v___x_5001_);
v_a_5188_ = lean_ctor_get(v___x_5149_, 0);
v_isSharedCheck_5195_ = !lean_is_exclusive(v___x_5149_);
if (v_isSharedCheck_5195_ == 0)
{
v___x_5190_ = v___x_5149_;
v_isShared_5191_ = v_isSharedCheck_5195_;
goto v_resetjp_5189_;
}
else
{
lean_inc(v_a_5188_);
lean_dec(v___x_5149_);
v___x_5190_ = lean_box(0);
v_isShared_5191_ = v_isSharedCheck_5195_;
goto v_resetjp_5189_;
}
v_resetjp_5189_:
{
lean_object* v___x_5193_; 
if (v_isShared_5191_ == 0)
{
v___x_5193_ = v___x_5190_;
goto v_reusejp_5192_;
}
else
{
lean_object* v_reuseFailAlloc_5194_; 
v_reuseFailAlloc_5194_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5194_, 0, v_a_5188_);
v___x_5193_ = v_reuseFailAlloc_5194_;
goto v_reusejp_5192_;
}
v_reusejp_5192_:
{
return v___x_5193_;
}
}
}
}
}
}
v___jp_5197_:
{
lean_object* v___x_5204_; 
lean_inc(v_a_5044_);
lean_inc_ref(v___y_5198_);
lean_inc(v___x_5001_);
lean_inc_ref(v___y_5199_);
v___x_5204_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters(v_args_5000_, v___y_5199_, v___x_5001_, v___y_5198_, v_a_5044_);
if (lean_ptr_tag(v___x_5204_) == 0)
{
lean_object* v_a_5205_; 
v_a_5205_ = lean_ctor_get(v___x_5204_, 0);
lean_inc(v_a_5205_);
lean_dec_ref_known(v___x_5204_, 1);
switch(lean_obj_tag(v_a_5205_))
{
case 0:
{
uint8_t v_failed_5206_; 
v_failed_5206_ = lean_ctor_get_uint8(v_a_5205_, 0);
lean_dec_ref_known(v_a_5205_, 0);
if (v_failed_5206_ == 0)
{
v___y_5046_ = v___y_5198_;
v___y_5047_ = v___y_5199_;
v_anyFailed_5048_ = v_anyFailed_5200_;
v_anyUnlocated_5049_ = v_anyUnlocated_5201_;
v_records_5050_ = v_records_5202_;
v_codeQualityEntries_5051_ = v_codeQualityEntries_5203_;
goto v___jp_5045_;
}
else
{
v___y_5046_ = v___y_5198_;
v___y_5047_ = v___y_5199_;
v_anyFailed_5048_ = v_anyUnlocated_5014_;
v_anyUnlocated_5049_ = v_anyUnlocated_5201_;
v_records_5050_ = v_records_5202_;
v_codeQualityEntries_5051_ = v_codeQualityEntries_5203_;
goto v___jp_5045_;
}
}
case 1:
{
lean_object* v_records_5207_; uint8_t v_unlocated_5208_; lean_object* v___x_5209_; 
v_records_5207_ = lean_ctor_get(v_a_5205_, 0);
lean_inc_ref(v_records_5207_);
v_unlocated_5208_ = lean_ctor_get_uint8(v_a_5205_, sizeof(void*)*1);
lean_dec_ref_known(v_a_5205_, 1);
v___x_5209_ = l_Array_append___redArg(v_records_5202_, v_records_5207_);
lean_dec_ref(v_records_5207_);
if (v_unlocated_5208_ == 0)
{
v___y_5046_ = v___y_5198_;
v___y_5047_ = v___y_5199_;
v_anyFailed_5048_ = v_anyFailed_5200_;
v_anyUnlocated_5049_ = v_anyUnlocated_5201_;
v_records_5050_ = v___x_5209_;
v_codeQualityEntries_5051_ = v_codeQualityEntries_5203_;
goto v___jp_5045_;
}
else
{
v___y_5046_ = v___y_5198_;
v___y_5047_ = v___y_5199_;
v_anyFailed_5048_ = v_anyFailed_5200_;
v_anyUnlocated_5049_ = v_anyUnlocated_5014_;
v_records_5050_ = v___x_5209_;
v_codeQualityEntries_5051_ = v_codeQualityEntries_5203_;
goto v___jp_5045_;
}
}
case 2:
{
lean_object* v_entries_5210_; lean_object* v___x_5211_; 
v_entries_5210_ = lean_ctor_get(v_a_5205_, 0);
lean_inc_ref(v_entries_5210_);
lean_dec_ref_known(v_a_5205_, 1);
v___x_5211_ = l_Array_append___redArg(v_codeQualityEntries_5203_, v_entries_5210_);
lean_dec_ref(v_entries_5210_);
v___y_5046_ = v___y_5198_;
v___y_5047_ = v___y_5199_;
v_anyFailed_5048_ = v_anyFailed_5200_;
v_anyUnlocated_5049_ = v_anyUnlocated_5201_;
v_records_5050_ = v_records_5202_;
v_codeQualityEntries_5051_ = v___x_5211_;
goto v___jp_5045_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_a_5212_; lean_object* v___x_5214_; uint8_t v_isShared_5215_; uint8_t v_isSharedCheck_5219_; 
lean_dec_ref(v_codeQualityEntries_5203_);
lean_dec_ref(v_records_5202_);
lean_dec_ref(v___y_5199_);
lean_dec_ref(v___y_5198_);
lean_del_object(v___x_5042_);
lean_dec(v_snd_5040_);
lean_dec(v_fst_5039_);
lean_del_object(v___x_5037_);
lean_del_object(v___x_5033_);
lean_del_object(v___x_5029_);
lean_del_object(v___x_5025_);
lean_dec(v___x_5001_);
v_a_5212_ = lean_ctor_get(v___x_5204_, 0);
v_isSharedCheck_5219_ = !lean_is_exclusive(v___x_5204_);
if (v_isSharedCheck_5219_ == 0)
{
v___x_5214_ = v___x_5204_;
v_isShared_5215_ = v_isSharedCheck_5219_;
goto v_resetjp_5213_;
}
else
{
lean_inc(v_a_5212_);
lean_dec(v___x_5204_);
v___x_5214_ = lean_box(0);
v_isShared_5215_ = v_isSharedCheck_5219_;
goto v_resetjp_5213_;
}
v_resetjp_5213_:
{
lean_object* v___x_5217_; 
if (v_isShared_5215_ == 0)
{
v___x_5217_ = v___x_5214_;
goto v_reusejp_5216_;
}
else
{
lean_object* v_reuseFailAlloc_5218_; 
v_reuseFailAlloc_5218_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5218_, 0, v_a_5212_);
v___x_5217_ = v_reuseFailAlloc_5218_;
goto v_reusejp_5216_;
}
v_reusejp_5216_:
{
return v___x_5217_;
}
}
}
}
v___jp_5220_:
{
lean_object* v___x_5223_; lean_object* v_toEnvExtension_5224_; lean_object* v_asyncMode_5225_; lean_object* v___x_5226_; lean_object* v___x_5227_; lean_object* v___x_5228_; lean_object* v_state_5229_; lean_object* v_merged_5230_; lean_object* v___x_5232_; uint8_t v_isShared_5233_; uint8_t v_isSharedCheck_5261_; 
v___x_5223_ = l_Lean_Linter_linterSetsExt;
v_toEnvExtension_5224_ = lean_ctor_get(v___x_5223_, 0);
v_asyncMode_5225_ = lean_ctor_get(v_toEnvExtension_5224_, 2);
v___x_5226_ = lean_box(0);
v___x_5227_ = lean_obj_once(&l_Lean_Options_toLinterOptions___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__0___redArg___closed__0, &l_Lean_Options_toLinterOptions___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__0___redArg___closed__0_once, _init_l_Lean_Options_toLinterOptions___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__0___redArg___closed__0);
v___x_5228_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_5227_, v_toEnvExtension_5224_, v___y_5221_, v_asyncMode_5225_, v___x_5226_, v_anyFailed_5013_);
v_state_5229_ = lean_ctor_get(v___x_5228_, 1);
lean_inc(v_state_5229_);
lean_dec(v___x_5228_);
v_merged_5230_ = lean_ctor_get(v_state_5229_, 0);
v_isSharedCheck_5261_ = !lean_is_exclusive(v_state_5229_);
if (v_isSharedCheck_5261_ == 0)
{
lean_object* v_unused_5262_; 
v_unused_5262_ = lean_ctor_get(v_state_5229_, 1);
lean_dec(v_unused_5262_);
v___x_5232_ = v_state_5229_;
v_isShared_5233_ = v_isSharedCheck_5261_;
goto v_resetjp_5231_;
}
else
{
lean_inc(v_merged_5230_);
lean_dec(v_state_5229_);
v___x_5232_ = lean_box(0);
v_isShared_5233_ = v_isSharedCheck_5261_;
goto v_resetjp_5231_;
}
v_resetjp_5231_:
{
lean_object* v___x_5235_; 
if (v_isShared_5233_ == 0)
{
lean_ctor_set(v___x_5232_, 1, v_merged_5230_);
lean_ctor_set(v___x_5232_, 0, v___y_5222_);
v___x_5235_ = v___x_5232_;
goto v_reusejp_5234_;
}
else
{
lean_object* v_reuseFailAlloc_5260_; 
v_reuseFailAlloc_5260_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5260_, 0, v___y_5222_);
lean_ctor_set(v_reuseFailAlloc_5260_, 1, v_merged_5230_);
v___x_5235_ = v_reuseFailAlloc_5260_;
goto v_reusejp_5234_;
}
v_reusejp_5234_:
{
lean_object* v___x_5236_; 
lean_inc(v___x_5001_);
v___x_5236_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters(v_args_5000_, v___x_5235_, v___x_5001_, v___y_5221_, v_a_5044_);
if (lean_ptr_tag(v___x_5236_) == 0)
{
lean_object* v_a_5237_; 
v_a_5237_ = lean_ctor_get(v___x_5236_, 0);
lean_inc(v_a_5237_);
lean_dec_ref_known(v___x_5236_, 1);
switch(lean_obj_tag(v_a_5237_))
{
case 0:
{
uint8_t v___x_5238_; 
v___x_5238_ = lean_unbox(v_fst_5023_);
lean_dec(v_fst_5023_);
if (v___x_5238_ == 0)
{
uint8_t v_failed_5239_; uint8_t v___x_5240_; 
v_failed_5239_ = lean_ctor_get_uint8(v_a_5237_, 0);
lean_dec_ref_known(v_a_5237_, 0);
v___x_5240_ = lean_unbox(v_fst_5027_);
lean_dec(v_fst_5027_);
v___y_5198_ = v___y_5221_;
v___y_5199_ = v___x_5235_;
v_anyFailed_5200_ = v_failed_5239_;
v_anyUnlocated_5201_ = v___x_5240_;
v_records_5202_ = v_fst_5031_;
v_codeQualityEntries_5203_ = v_fst_5035_;
goto v___jp_5197_;
}
else
{
uint8_t v___x_5241_; 
lean_dec_ref_known(v_a_5237_, 0);
v___x_5241_ = lean_unbox(v_fst_5027_);
lean_dec(v_fst_5027_);
v___y_5198_ = v___y_5221_;
v___y_5199_ = v___x_5235_;
v_anyFailed_5200_ = v_anyUnlocated_5014_;
v_anyUnlocated_5201_ = v___x_5241_;
v_records_5202_ = v_fst_5031_;
v_codeQualityEntries_5203_ = v_fst_5035_;
goto v___jp_5197_;
}
}
case 1:
{
lean_object* v_records_5242_; uint8_t v_unlocated_5243_; lean_object* v___x_5244_; 
v_records_5242_ = lean_ctor_get(v_a_5237_, 0);
lean_inc_ref(v_records_5242_);
v_unlocated_5243_ = lean_ctor_get_uint8(v_a_5237_, sizeof(void*)*1);
lean_dec_ref_known(v_a_5237_, 1);
v___x_5244_ = l_Array_append___redArg(v_fst_5031_, v_records_5242_);
lean_dec_ref(v_records_5242_);
if (v_unlocated_5243_ == 0)
{
uint8_t v___x_5245_; uint8_t v___x_5246_; 
v___x_5245_ = lean_unbox(v_fst_5023_);
lean_dec(v_fst_5023_);
v___x_5246_ = lean_unbox(v_fst_5027_);
lean_dec(v_fst_5027_);
v___y_5198_ = v___y_5221_;
v___y_5199_ = v___x_5235_;
v_anyFailed_5200_ = v___x_5245_;
v_anyUnlocated_5201_ = v___x_5246_;
v_records_5202_ = v___x_5244_;
v_codeQualityEntries_5203_ = v_fst_5035_;
goto v___jp_5197_;
}
else
{
uint8_t v___x_5247_; 
lean_dec(v_fst_5027_);
v___x_5247_ = lean_unbox(v_fst_5023_);
lean_dec(v_fst_5023_);
v___y_5198_ = v___y_5221_;
v___y_5199_ = v___x_5235_;
v_anyFailed_5200_ = v___x_5247_;
v_anyUnlocated_5201_ = v_anyUnlocated_5014_;
v_records_5202_ = v___x_5244_;
v_codeQualityEntries_5203_ = v_fst_5035_;
goto v___jp_5197_;
}
}
case 2:
{
lean_object* v_entries_5248_; lean_object* v___x_5249_; uint8_t v___x_5250_; uint8_t v___x_5251_; 
v_entries_5248_ = lean_ctor_get(v_a_5237_, 0);
lean_inc_ref(v_entries_5248_);
lean_dec_ref_known(v_a_5237_, 1);
v___x_5249_ = l_Array_append___redArg(v_fst_5035_, v_entries_5248_);
lean_dec_ref(v_entries_5248_);
v___x_5250_ = lean_unbox(v_fst_5023_);
lean_dec(v_fst_5023_);
v___x_5251_ = lean_unbox(v_fst_5027_);
lean_dec(v_fst_5027_);
v___y_5198_ = v___y_5221_;
v___y_5199_ = v___x_5235_;
v_anyFailed_5200_ = v___x_5250_;
v_anyUnlocated_5201_ = v___x_5251_;
v_records_5202_ = v_fst_5031_;
v_codeQualityEntries_5203_ = v___x_5249_;
goto v___jp_5197_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_a_5252_; lean_object* v___x_5254_; uint8_t v_isShared_5255_; uint8_t v_isSharedCheck_5259_; 
lean_dec_ref(v___x_5235_);
lean_dec_ref(v___y_5221_);
lean_del_object(v___x_5042_);
lean_dec(v_snd_5040_);
lean_dec(v_fst_5039_);
lean_del_object(v___x_5037_);
lean_dec(v_fst_5035_);
lean_del_object(v___x_5033_);
lean_dec(v_fst_5031_);
lean_del_object(v___x_5029_);
lean_dec(v_fst_5027_);
lean_del_object(v___x_5025_);
lean_dec(v_fst_5023_);
lean_dec(v___x_5001_);
v_a_5252_ = lean_ctor_get(v___x_5236_, 0);
v_isSharedCheck_5259_ = !lean_is_exclusive(v___x_5236_);
if (v_isSharedCheck_5259_ == 0)
{
v___x_5254_ = v___x_5236_;
v_isShared_5255_ = v_isSharedCheck_5259_;
goto v_resetjp_5253_;
}
else
{
lean_inc(v_a_5252_);
lean_dec(v___x_5236_);
v___x_5254_ = lean_box(0);
v_isShared_5255_ = v_isSharedCheck_5259_;
goto v_resetjp_5253_;
}
v_resetjp_5253_:
{
lean_object* v___x_5257_; 
if (v_isShared_5255_ == 0)
{
v___x_5257_ = v___x_5254_;
goto v_reusejp_5256_;
}
else
{
lean_object* v_reuseFailAlloc_5258_; 
v_reuseFailAlloc_5258_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5258_, 0, v_a_5252_);
v___x_5257_ = v_reuseFailAlloc_5258_;
goto v_reusejp_5256_;
}
v_reusejp_5256_:
{
return v___x_5257_;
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
}
v___jp_5007_:
{
size_t v___x_5009_; size_t v___x_5010_; 
v___x_5009_ = ((size_t)1ULL);
v___x_5010_ = lean_usize_add(v_i_5004_, v___x_5009_);
v_i_5004_ = v___x_5010_;
v_b_5005_ = v_a_5008_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_BuiltinLint_run_spec__3___boxed(lean_object* v___x_5335_, lean_object* v_checkImports_5336_, lean_object* v_args_5337_, lean_object* v___x_5338_, lean_object* v_as_5339_, lean_object* v_sz_5340_, lean_object* v_i_5341_, lean_object* v_b_5342_, lean_object* v___y_5343_){
_start:
{
size_t v_sz_boxed_5344_; size_t v_i_boxed_5345_; lean_object* v_res_5346_; 
v_sz_boxed_5344_ = lean_unbox_usize(v_sz_5340_);
lean_dec(v_sz_5340_);
v_i_boxed_5345_ = lean_unbox_usize(v_i_5341_);
lean_dec(v_i_5341_);
v_res_5346_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_BuiltinLint_run_spec__3(v___x_5335_, v_checkImports_5336_, v_args_5337_, v___x_5338_, v_as_5339_, v_sz_boxed_5344_, v_i_boxed_5345_, v_b_5342_);
lean_dec_ref(v_as_5339_);
lean_dec_ref(v_args_5337_);
lean_dec_ref(v_checkImports_5336_);
lean_dec(v___x_5335_);
return v_res_5346_;
}
}
static lean_object* _init_l_Lake_BuiltinLint_run___closed__0(void){
_start:
{
lean_object* v___x_5347_; lean_object* v___x_5348_; 
v___x_5347_ = l_Lean_NameSet_empty;
v___x_5348_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5348_, 0, v___x_5347_);
lean_ctor_set(v___x_5348_, 1, v___x_5347_);
return v___x_5348_;
}
}
static lean_object* _init_l_Lake_BuiltinLint_run___closed__1(void){
_start:
{
lean_object* v___x_5349_; lean_object* v___x_5350_; lean_object* v___x_5351_; 
v___x_5349_ = lean_obj_once(&l_Lake_BuiltinLint_run___closed__0, &l_Lake_BuiltinLint_run___closed__0_once, _init_l_Lake_BuiltinLint_run___closed__0);
v___x_5350_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__4));
v___x_5351_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5351_, 0, v___x_5350_);
lean_ctor_set(v___x_5351_, 1, v___x_5349_);
return v___x_5351_;
}
}
static lean_object* _init_l_Lake_BuiltinLint_run___closed__2(void){
_start:
{
lean_object* v___x_5352_; lean_object* v___x_5353_; lean_object* v___x_5354_; 
v___x_5352_ = lean_obj_once(&l_Lake_BuiltinLint_run___closed__1, &l_Lake_BuiltinLint_run___closed__1_once, _init_l_Lake_BuiltinLint_run___closed__1);
v___x_5353_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__4));
v___x_5354_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5354_, 0, v___x_5353_);
lean_ctor_set(v___x_5354_, 1, v___x_5352_);
return v___x_5354_;
}
}
static lean_object* _init_l_Lake_BuiltinLint_run___boxed__const__1(void){
_start:
{
uint32_t v___x_5356_; lean_object* v___x_5357_; 
v___x_5356_ = 0;
v___x_5357_ = lean_box_uint32(v___x_5356_);
return v___x_5357_;
}
}
static lean_object* _init_l_Lake_BuiltinLint_run___boxed__const__2(void){
_start:
{
uint32_t v___x_5358_; lean_object* v___x_5359_; 
v___x_5358_ = 1;
v___x_5359_ = lean_box_uint32(v___x_5358_);
return v___x_5359_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuiltinLint_run(lean_object* v_args_5360_){
_start:
{
lean_object* v_mods_5362_; uint8_t v_mode_5363_; lean_object* v_checks_5364_; lean_object* v_srcSearchPath_5365_; lean_object* v___x_5366_; lean_object* v___x_5367_; uint8_t v_anyFailed_5368_; 
v_mods_5362_ = lean_ctor_get(v_args_5360_, 1);
lean_inc_ref(v_mods_5362_);
v_mode_5363_ = lean_ctor_get_uint8(v_args_5360_, sizeof(void*)*4 + 1);
v_checks_5364_ = lean_ctor_get(v_args_5360_, 2);
v_srcSearchPath_5365_ = lean_ctor_get(v_args_5360_, 3);
v___x_5366_ = lean_array_get_size(v_mods_5362_);
v___x_5367_ = lean_unsigned_to_nat(0u);
v_anyFailed_5368_ = lean_nat_dec_eq(v___x_5366_, v___x_5367_);
if (v_anyFailed_5368_ == 0)
{
size_t v_sz_5369_; size_t v___x_5370_; lean_object* v_checkImports_5371_; lean_object* v___x_5372_; 
v_sz_5369_ = lean_array_size(v_checks_5364_);
v___x_5370_ = ((size_t)0ULL);
lean_inc_ref(v_checks_5364_);
v_checkImports_5371_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_BuiltinLint_run_spec__1(v___x_5366_, v_sz_5369_, v___x_5370_, v_checks_5364_);
v___x_5372_ = l_Lean_getSrcSearchPath();
if (lean_ptr_tag(v___x_5372_) == 0)
{
lean_object* v_a_5373_; lean_object* v___x_5374_; lean_object* v___x_5375_; lean_object* v___x_5376_; lean_object* v___x_5377_; lean_object* v___x_5378_; lean_object* v___x_5379_; size_t v_sz_5380_; lean_object* v___x_5381_; 
v_a_5373_ = lean_ctor_get(v___x_5372_, 0);
lean_inc(v_a_5373_);
lean_dec_ref_known(v___x_5372_, 1);
lean_inc(v_srcSearchPath_5365_);
v___x_5374_ = l_List_appendTR___redArg(v_srcSearchPath_5365_, v_a_5373_);
v___x_5375_ = lean_obj_once(&l_Lake_BuiltinLint_run___closed__2, &l_Lake_BuiltinLint_run___closed__2_once, _init_l_Lake_BuiltinLint_run___closed__2);
v___x_5376_ = lean_box(v_anyFailed_5368_);
v___x_5377_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5377_, 0, v___x_5376_);
lean_ctor_set(v___x_5377_, 1, v___x_5375_);
v___x_5378_ = lean_box(v_anyFailed_5368_);
v___x_5379_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5379_, 0, v___x_5378_);
lean_ctor_set(v___x_5379_, 1, v___x_5377_);
v_sz_5380_ = lean_array_size(v_mods_5362_);
v___x_5381_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_BuiltinLint_run_spec__3(v___x_5366_, v_checkImports_5371_, v_args_5360_, v___x_5374_, v_mods_5362_, v_sz_5380_, v___x_5370_, v___x_5379_);
lean_dec_ref(v_mods_5362_);
lean_dec_ref(v_args_5360_);
lean_dec_ref(v_checkImports_5371_);
if (lean_ptr_tag(v___x_5381_) == 0)
{
lean_object* v_a_5382_; lean_object* v___x_5384_; uint8_t v_isShared_5385_; uint8_t v_isSharedCheck_5453_; 
v_a_5382_ = lean_ctor_get(v___x_5381_, 0);
v_isSharedCheck_5453_ = !lean_is_exclusive(v___x_5381_);
if (v_isSharedCheck_5453_ == 0)
{
v___x_5384_ = v___x_5381_;
v_isShared_5385_ = v_isSharedCheck_5453_;
goto v_resetjp_5383_;
}
else
{
lean_inc(v_a_5382_);
lean_dec(v___x_5381_);
v___x_5384_ = lean_box(0);
v_isShared_5385_ = v_isSharedCheck_5453_;
goto v_resetjp_5383_;
}
v_resetjp_5383_:
{
switch(v_mode_5363_)
{
case 0:
{
lean_object* v_fst_5386_; uint8_t v___x_5387_; 
v_fst_5386_ = lean_ctor_get(v_a_5382_, 0);
lean_inc(v_fst_5386_);
lean_dec(v_a_5382_);
v___x_5387_ = lean_unbox(v_fst_5386_);
lean_dec(v_fst_5386_);
if (v___x_5387_ == 0)
{
lean_object* v___x_5388_; lean_object* v___x_5390_; 
v___x_5388_ = l_Lake_BuiltinLint_run___boxed__const__1;
if (v_isShared_5385_ == 0)
{
lean_ctor_set(v___x_5384_, 0, v___x_5388_);
v___x_5390_ = v___x_5384_;
goto v_reusejp_5389_;
}
else
{
lean_object* v_reuseFailAlloc_5391_; 
v_reuseFailAlloc_5391_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5391_, 0, v___x_5388_);
v___x_5390_ = v_reuseFailAlloc_5391_;
goto v_reusejp_5389_;
}
v_reusejp_5389_:
{
return v___x_5390_;
}
}
else
{
lean_object* v___x_5392_; lean_object* v___x_5394_; 
v___x_5392_ = l_Lake_BuiltinLint_run___boxed__const__2;
if (v_isShared_5385_ == 0)
{
lean_ctor_set(v___x_5384_, 0, v___x_5392_);
v___x_5394_ = v___x_5384_;
goto v_reusejp_5393_;
}
else
{
lean_object* v_reuseFailAlloc_5395_; 
v_reuseFailAlloc_5395_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5395_, 0, v___x_5392_);
v___x_5394_ = v_reuseFailAlloc_5395_;
goto v_reusejp_5393_;
}
v_reusejp_5393_:
{
return v___x_5394_;
}
}
}
case 1:
{
lean_object* v_snd_5396_; lean_object* v_snd_5397_; lean_object* v_fst_5398_; lean_object* v_fst_5399_; lean_object* v___x_5400_; 
v_snd_5396_ = lean_ctor_get(v_a_5382_, 1);
lean_inc(v_snd_5396_);
lean_del_object(v___x_5384_);
lean_dec(v_a_5382_);
v_snd_5397_ = lean_ctor_get(v_snd_5396_, 1);
lean_inc(v_snd_5397_);
v_fst_5398_ = lean_ctor_get(v_snd_5396_, 0);
lean_inc(v_fst_5398_);
lean_dec(v_snd_5396_);
v_fst_5399_ = lean_ctor_get(v_snd_5397_, 0);
lean_inc(v_fst_5399_);
lean_dec(v_snd_5397_);
v___x_5400_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles(v_fst_5399_);
lean_dec(v_fst_5399_);
if (lean_ptr_tag(v___x_5400_) == 0)
{
lean_object* v___x_5402_; uint8_t v_isShared_5403_; uint8_t v_isSharedCheck_5413_; 
v_isSharedCheck_5413_ = !lean_is_exclusive(v___x_5400_);
if (v_isSharedCheck_5413_ == 0)
{
lean_object* v_unused_5414_; 
v_unused_5414_ = lean_ctor_get(v___x_5400_, 0);
lean_dec(v_unused_5414_);
v___x_5402_ = v___x_5400_;
v_isShared_5403_ = v_isSharedCheck_5413_;
goto v_resetjp_5401_;
}
else
{
lean_dec(v___x_5400_);
v___x_5402_ = lean_box(0);
v_isShared_5403_ = v_isSharedCheck_5413_;
goto v_resetjp_5401_;
}
v_resetjp_5401_:
{
uint8_t v___x_5404_; 
v___x_5404_ = lean_unbox(v_fst_5398_);
lean_dec(v_fst_5398_);
if (v___x_5404_ == 0)
{
lean_object* v___x_5405_; lean_object* v___x_5407_; 
v___x_5405_ = l_Lake_BuiltinLint_run___boxed__const__1;
if (v_isShared_5403_ == 0)
{
lean_ctor_set(v___x_5402_, 0, v___x_5405_);
v___x_5407_ = v___x_5402_;
goto v_reusejp_5406_;
}
else
{
lean_object* v_reuseFailAlloc_5408_; 
v_reuseFailAlloc_5408_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5408_, 0, v___x_5405_);
v___x_5407_ = v_reuseFailAlloc_5408_;
goto v_reusejp_5406_;
}
v_reusejp_5406_:
{
return v___x_5407_;
}
}
else
{
lean_object* v___x_5409_; lean_object* v___x_5411_; 
v___x_5409_ = l_Lake_BuiltinLint_run___boxed__const__2;
if (v_isShared_5403_ == 0)
{
lean_ctor_set(v___x_5402_, 0, v___x_5409_);
v___x_5411_ = v___x_5402_;
goto v_reusejp_5410_;
}
else
{
lean_object* v_reuseFailAlloc_5412_; 
v_reuseFailAlloc_5412_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5412_, 0, v___x_5409_);
v___x_5411_ = v_reuseFailAlloc_5412_;
goto v_reusejp_5410_;
}
v_reusejp_5410_:
{
return v___x_5411_;
}
}
}
}
else
{
lean_object* v_a_5415_; lean_object* v___x_5417_; uint8_t v_isShared_5418_; uint8_t v_isSharedCheck_5422_; 
lean_dec(v_fst_5398_);
v_a_5415_ = lean_ctor_get(v___x_5400_, 0);
v_isSharedCheck_5422_ = !lean_is_exclusive(v___x_5400_);
if (v_isSharedCheck_5422_ == 0)
{
v___x_5417_ = v___x_5400_;
v_isShared_5418_ = v_isSharedCheck_5422_;
goto v_resetjp_5416_;
}
else
{
lean_inc(v_a_5415_);
lean_dec(v___x_5400_);
v___x_5417_ = lean_box(0);
v_isShared_5418_ = v_isSharedCheck_5422_;
goto v_resetjp_5416_;
}
v_resetjp_5416_:
{
lean_object* v___x_5420_; 
if (v_isShared_5418_ == 0)
{
v___x_5420_ = v___x_5417_;
goto v_reusejp_5419_;
}
else
{
lean_object* v_reuseFailAlloc_5421_; 
v_reuseFailAlloc_5421_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5421_, 0, v_a_5415_);
v___x_5420_ = v_reuseFailAlloc_5421_;
goto v_reusejp_5419_;
}
v_reusejp_5419_:
{
return v___x_5420_;
}
}
}
}
case 2:
{
lean_object* v_snd_5423_; lean_object* v_snd_5424_; lean_object* v_snd_5425_; lean_object* v_fst_5426_; lean_object* v_fst_5427_; lean_object* v___x_5428_; size_t v_sz_5429_; lean_object* v___x_5430_; 
v_snd_5423_ = lean_ctor_get(v_a_5382_, 1);
lean_del_object(v___x_5384_);
v_snd_5424_ = lean_ctor_get(v_snd_5423_, 1);
v_snd_5425_ = lean_ctor_get(v_snd_5424_, 1);
lean_inc(v_snd_5425_);
v_fst_5426_ = lean_ctor_get(v_a_5382_, 0);
lean_inc(v_fst_5426_);
lean_dec(v_a_5382_);
v_fst_5427_ = lean_ctor_get(v_snd_5425_, 0);
lean_inc(v_fst_5427_);
lean_dec(v_snd_5425_);
v___x_5428_ = lean_box(0);
v_sz_5429_ = lean_array_size(v_fst_5427_);
v___x_5430_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_BuiltinLint_run_spec__5(v_fst_5427_, v_sz_5429_, v___x_5370_, v___x_5428_);
lean_dec(v_fst_5427_);
if (lean_ptr_tag(v___x_5430_) == 0)
{
lean_object* v___x_5432_; uint8_t v_isShared_5433_; uint8_t v_isSharedCheck_5443_; 
v_isSharedCheck_5443_ = !lean_is_exclusive(v___x_5430_);
if (v_isSharedCheck_5443_ == 0)
{
lean_object* v_unused_5444_; 
v_unused_5444_ = lean_ctor_get(v___x_5430_, 0);
lean_dec(v_unused_5444_);
v___x_5432_ = v___x_5430_;
v_isShared_5433_ = v_isSharedCheck_5443_;
goto v_resetjp_5431_;
}
else
{
lean_dec(v___x_5430_);
v___x_5432_ = lean_box(0);
v_isShared_5433_ = v_isSharedCheck_5443_;
goto v_resetjp_5431_;
}
v_resetjp_5431_:
{
uint8_t v___x_5434_; 
v___x_5434_ = lean_unbox(v_fst_5426_);
lean_dec(v_fst_5426_);
if (v___x_5434_ == 0)
{
lean_object* v___x_5435_; lean_object* v___x_5437_; 
v___x_5435_ = l_Lake_BuiltinLint_run___boxed__const__1;
if (v_isShared_5433_ == 0)
{
lean_ctor_set(v___x_5432_, 0, v___x_5435_);
v___x_5437_ = v___x_5432_;
goto v_reusejp_5436_;
}
else
{
lean_object* v_reuseFailAlloc_5438_; 
v_reuseFailAlloc_5438_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5438_, 0, v___x_5435_);
v___x_5437_ = v_reuseFailAlloc_5438_;
goto v_reusejp_5436_;
}
v_reusejp_5436_:
{
return v___x_5437_;
}
}
else
{
lean_object* v___x_5439_; lean_object* v___x_5441_; 
v___x_5439_ = l_Lake_BuiltinLint_run___boxed__const__2;
if (v_isShared_5433_ == 0)
{
lean_ctor_set(v___x_5432_, 0, v___x_5439_);
v___x_5441_ = v___x_5432_;
goto v_reusejp_5440_;
}
else
{
lean_object* v_reuseFailAlloc_5442_; 
v_reuseFailAlloc_5442_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5442_, 0, v___x_5439_);
v___x_5441_ = v_reuseFailAlloc_5442_;
goto v_reusejp_5440_;
}
v_reusejp_5440_:
{
return v___x_5441_;
}
}
}
}
else
{
lean_object* v_a_5445_; lean_object* v___x_5447_; uint8_t v_isShared_5448_; uint8_t v_isSharedCheck_5452_; 
lean_dec(v_fst_5426_);
v_a_5445_ = lean_ctor_get(v___x_5430_, 0);
v_isSharedCheck_5452_ = !lean_is_exclusive(v___x_5430_);
if (v_isSharedCheck_5452_ == 0)
{
v___x_5447_ = v___x_5430_;
v_isShared_5448_ = v_isSharedCheck_5452_;
goto v_resetjp_5446_;
}
else
{
lean_inc(v_a_5445_);
lean_dec(v___x_5430_);
v___x_5447_ = lean_box(0);
v_isShared_5448_ = v_isSharedCheck_5452_;
goto v_resetjp_5446_;
}
v_resetjp_5446_:
{
lean_object* v___x_5450_; 
if (v_isShared_5448_ == 0)
{
v___x_5450_ = v___x_5447_;
goto v_reusejp_5449_;
}
else
{
lean_object* v_reuseFailAlloc_5451_; 
v_reuseFailAlloc_5451_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5451_, 0, v_a_5445_);
v___x_5450_ = v_reuseFailAlloc_5451_;
goto v_reusejp_5449_;
}
v_reusejp_5449_:
{
return v___x_5450_;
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
lean_object* v_a_5454_; lean_object* v___x_5456_; uint8_t v_isShared_5457_; uint8_t v_isSharedCheck_5461_; 
v_a_5454_ = lean_ctor_get(v___x_5381_, 0);
v_isSharedCheck_5461_ = !lean_is_exclusive(v___x_5381_);
if (v_isSharedCheck_5461_ == 0)
{
v___x_5456_ = v___x_5381_;
v_isShared_5457_ = v_isSharedCheck_5461_;
goto v_resetjp_5455_;
}
else
{
lean_inc(v_a_5454_);
lean_dec(v___x_5381_);
v___x_5456_ = lean_box(0);
v_isShared_5457_ = v_isSharedCheck_5461_;
goto v_resetjp_5455_;
}
v_resetjp_5455_:
{
lean_object* v___x_5459_; 
if (v_isShared_5457_ == 0)
{
v___x_5459_ = v___x_5456_;
goto v_reusejp_5458_;
}
else
{
lean_object* v_reuseFailAlloc_5460_; 
v_reuseFailAlloc_5460_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5460_, 0, v_a_5454_);
v___x_5459_ = v_reuseFailAlloc_5460_;
goto v_reusejp_5458_;
}
v_reusejp_5458_:
{
return v___x_5459_;
}
}
}
}
else
{
lean_object* v_a_5462_; lean_object* v___x_5464_; uint8_t v_isShared_5465_; uint8_t v_isSharedCheck_5469_; 
lean_dec_ref(v_checkImports_5371_);
lean_dec_ref(v_mods_5362_);
lean_dec_ref(v_args_5360_);
v_a_5462_ = lean_ctor_get(v___x_5372_, 0);
v_isSharedCheck_5469_ = !lean_is_exclusive(v___x_5372_);
if (v_isSharedCheck_5469_ == 0)
{
v___x_5464_ = v___x_5372_;
v_isShared_5465_ = v_isSharedCheck_5469_;
goto v_resetjp_5463_;
}
else
{
lean_inc(v_a_5462_);
lean_dec(v___x_5372_);
v___x_5464_ = lean_box(0);
v_isShared_5465_ = v_isSharedCheck_5469_;
goto v_resetjp_5463_;
}
v_resetjp_5463_:
{
lean_object* v___x_5467_; 
if (v_isShared_5465_ == 0)
{
v___x_5467_ = v___x_5464_;
goto v_reusejp_5466_;
}
else
{
lean_object* v_reuseFailAlloc_5468_; 
v_reuseFailAlloc_5468_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5468_, 0, v_a_5462_);
v___x_5467_ = v_reuseFailAlloc_5468_;
goto v_reusejp_5466_;
}
v_reusejp_5466_:
{
return v___x_5467_;
}
}
}
}
else
{
lean_object* v___x_5470_; lean_object* v___x_5471_; 
lean_dec_ref(v_mods_5362_);
lean_dec_ref(v_args_5360_);
v___x_5470_ = ((lean_object*)(l_Lake_BuiltinLint_run___closed__3));
v___x_5471_ = l_IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17(v___x_5470_);
if (lean_ptr_tag(v___x_5471_) == 0)
{
lean_object* v___x_5473_; uint8_t v_isShared_5474_; uint8_t v_isSharedCheck_5479_; 
v_isSharedCheck_5479_ = !lean_is_exclusive(v___x_5471_);
if (v_isSharedCheck_5479_ == 0)
{
lean_object* v_unused_5480_; 
v_unused_5480_ = lean_ctor_get(v___x_5471_, 0);
lean_dec(v_unused_5480_);
v___x_5473_ = v___x_5471_;
v_isShared_5474_ = v_isSharedCheck_5479_;
goto v_resetjp_5472_;
}
else
{
lean_dec(v___x_5471_);
v___x_5473_ = lean_box(0);
v_isShared_5474_ = v_isSharedCheck_5479_;
goto v_resetjp_5472_;
}
v_resetjp_5472_:
{
lean_object* v___x_5475_; lean_object* v___x_5477_; 
v___x_5475_ = l_Lake_BuiltinLint_run___boxed__const__2;
if (v_isShared_5474_ == 0)
{
lean_ctor_set(v___x_5473_, 0, v___x_5475_);
v___x_5477_ = v___x_5473_;
goto v_reusejp_5476_;
}
else
{
lean_object* v_reuseFailAlloc_5478_; 
v_reuseFailAlloc_5478_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5478_, 0, v___x_5475_);
v___x_5477_ = v_reuseFailAlloc_5478_;
goto v_reusejp_5476_;
}
v_reusejp_5476_:
{
return v___x_5477_;
}
}
}
else
{
lean_object* v_a_5481_; lean_object* v___x_5483_; uint8_t v_isShared_5484_; uint8_t v_isSharedCheck_5488_; 
v_a_5481_ = lean_ctor_get(v___x_5471_, 0);
v_isSharedCheck_5488_ = !lean_is_exclusive(v___x_5471_);
if (v_isSharedCheck_5488_ == 0)
{
v___x_5483_ = v___x_5471_;
v_isShared_5484_ = v_isSharedCheck_5488_;
goto v_resetjp_5482_;
}
else
{
lean_inc(v_a_5481_);
lean_dec(v___x_5471_);
v___x_5483_ = lean_box(0);
v_isShared_5484_ = v_isSharedCheck_5488_;
goto v_resetjp_5482_;
}
v_resetjp_5482_:
{
lean_object* v___x_5486_; 
if (v_isShared_5484_ == 0)
{
v___x_5486_ = v___x_5483_;
goto v_reusejp_5485_;
}
else
{
lean_object* v_reuseFailAlloc_5487_; 
v_reuseFailAlloc_5487_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5487_, 0, v_a_5481_);
v___x_5486_ = v_reuseFailAlloc_5487_;
goto v_reusejp_5485_;
}
v_reusejp_5485_:
{
return v___x_5486_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_BuiltinLint_run___boxed(lean_object* v_args_5489_, lean_object* v_a_5490_){
_start:
{
lean_object* v_res_5491_; 
v_res_5491_ = l_Lake_BuiltinLint_run(v_args_5489_);
return v_res_5491_;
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
