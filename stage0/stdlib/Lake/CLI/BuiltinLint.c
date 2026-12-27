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
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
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
uint32_t lean_string_utf8_get(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* lean_string_utf8_next(lean_object*, lean_object*);
lean_object* lean_array_fswap(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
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
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
lean_object* l_Lean_LeanOptions_ofArray(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t lean_string_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
uint64_t lean_string_hash(lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_string_utf8_extract(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_extract___redArg(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_IO_eprint___at___00IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17_spec__29(lean_object*);
LEAN_EXPORT lean_object* l_IO_eprint___at___00IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17_spec__29___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17(lean_object*);
LEAN_EXPORT lean_object* l_IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__15(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__15___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__16(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14_spec__25___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14_spec__25___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_IO_print___at___00IO_println___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__13_spec__23(lean_object*);
LEAN_EXPORT lean_object* l_IO_print___at___00IO_println___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__13_spec__23___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_println___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__13(lean_object*);
LEAN_EXPORT lean_object* l_IO_println___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__13___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11___redArg___lam__0(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11_spec__20___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11_spec__20___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__10___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "set_option "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__10___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__10___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__10___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = " false in "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__10___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__10___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__10(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__12(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " in "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\n"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__1_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__2;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__3;
static const lean_array_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__4_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "recording "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__5 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__5_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = " exception"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__6 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__6_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "s"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__7 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__7_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "warning: could not read `"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__8 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__8_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "`; skipping its "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__9 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__9_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = " exception(s)"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__10 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__10_value;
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11_spec__20(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11_spec__20___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14_spec__25(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14_spec__25___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
default: 
{
lean_object* v_entries_204_; lean_object* v___x_205_; 
v_entries_204_ = lean_ctor_get(v_t_195_, 0);
lean_inc_ref(v_entries_204_);
lean_dec_ref_known(v_t_195_, 1);
v___x_205_ = lean_apply_1(v_k_196_, v_entries_204_);
return v___x_205_;
}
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
LEAN_EXPORT lean_object* l_IO_eprint___at___00IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17_spec__29(lean_object* v_s_535_){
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
LEAN_EXPORT lean_object* l_IO_eprint___at___00IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17_spec__29___boxed(lean_object* v_s_540_, lean_object* v_a_541_){
_start:
{
lean_object* v_res_542_; 
v_res_542_ = l_IO_eprint___at___00IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17_spec__29(v_s_540_);
return v_res_542_;
}
}
LEAN_EXPORT lean_object* l_IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17(lean_object* v_s_543_){
_start:
{
uint32_t v___x_545_; lean_object* v___x_546_; lean_object* v___x_547_; 
v___x_545_ = 10;
v___x_546_ = lean_string_push(v_s_543_, v___x_545_);
v___x_547_ = l_IO_eprint___at___00IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17_spec__29(v___x_546_);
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
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__15(lean_object* v_x_551_, lean_object* v_x_552_){
_start:
{
if (!lean_is_scalar(v_x_552_))
{
lean_object* v_key_553_; lean_object* v_value_554_; lean_object* v_tail_555_; lean_object* v___x_556_; lean_object* v___x_557_; 
v_key_553_ = lean_ctor_get(v_x_552_, 0);
v_value_554_ = lean_ctor_get(v_x_552_, 1);
v_tail_555_ = lean_ctor_get(v_x_552_, 2);
lean_inc(v_value_554_);
lean_inc(v_key_553_);
v___x_556_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_556_, 0, v_key_553_);
lean_ctor_set(v___x_556_, 1, v_value_554_);
v___x_557_ = lean_array_push(v_x_551_, v___x_556_);
v_x_551_ = v___x_557_;
v_x_552_ = v_tail_555_;
goto _start;
}
else
{
return v_x_551_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__15___boxed(lean_object* v_x_559_, lean_object* v_x_560_){
_start:
{
lean_object* v_res_561_; 
v_res_561_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__15(v_x_559_, v_x_560_);
lean_dec(v_x_560_);
return v_res_561_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__16(lean_object* v_as_562_, size_t v_i_563_, size_t v_stop_564_, lean_object* v_b_565_){
_start:
{
uint8_t v___x_566_; 
v___x_566_ = lean_usize_dec_eq(v_i_563_, v_stop_564_);
if (v___x_566_ == 0)
{
lean_object* v___x_567_; lean_object* v___x_568_; size_t v___x_569_; size_t v___x_570_; 
v___x_567_ = lean_array_uget_borrowed(v_as_562_, v_i_563_);
v___x_568_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__15(v_b_565_, v___x_567_);
v___x_569_ = ((size_t)1ULL);
v___x_570_ = lean_usize_add(v_i_563_, v___x_569_);
v_i_563_ = v___x_570_;
v_b_565_ = v___x_568_;
goto _start;
}
else
{
return v_b_565_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__16___boxed(lean_object* v_as_572_, lean_object* v_i_573_, lean_object* v_stop_574_, lean_object* v_b_575_){
_start:
{
size_t v_i_boxed_576_; size_t v_stop_boxed_577_; lean_object* v_res_578_; 
v_i_boxed_576_ = lean_unbox_usize(v_i_573_);
lean_dec(v_i_573_);
v_stop_boxed_577_ = lean_unbox_usize(v_stop_574_);
lean_dec(v_stop_574_);
v_res_578_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__16(v_as_572_, v_i_boxed_576_, v_stop_boxed_577_, v_b_575_);
lean_dec_ref(v_as_572_);
return v_res_578_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14___redArg___lam__0(lean_object* v_a_579_, lean_object* v_b_580_){
_start:
{
lean_object* v_fst_581_; lean_object* v_fst_582_; uint8_t v___x_583_; 
v_fst_581_ = lean_ctor_get(v_b_580_, 0);
v_fst_582_ = lean_ctor_get(v_a_579_, 0);
v___x_583_ = lean_nat_dec_lt(v_fst_581_, v_fst_582_);
return v___x_583_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14___redArg___lam__0___boxed(lean_object* v_a_584_, lean_object* v_b_585_){
_start:
{
uint8_t v_res_586_; lean_object* v_r_587_; 
v_res_586_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14___redArg___lam__0(v_a_584_, v_b_585_);
lean_dec_ref(v_b_585_);
lean_dec_ref(v_a_584_);
v_r_587_ = lean_box(v_res_586_);
return v_r_587_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14_spec__25___redArg(lean_object* v_hi_588_, lean_object* v_pivot_589_, lean_object* v_as_590_, lean_object* v_i_591_, lean_object* v_k_592_){
_start:
{
uint8_t v___x_593_; 
v___x_593_ = lean_nat_dec_lt(v_k_592_, v_hi_588_);
if (v___x_593_ == 0)
{
lean_object* v___x_594_; lean_object* v___x_595_; 
lean_dec(v_k_592_);
v___x_594_ = lean_array_fswap(v_as_590_, v_i_591_, v_hi_588_);
v___x_595_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_595_, 0, v_i_591_);
lean_ctor_set(v___x_595_, 1, v___x_594_);
return v___x_595_;
}
else
{
lean_object* v_fst_596_; lean_object* v___x_597_; lean_object* v_fst_598_; uint8_t v___x_599_; 
v_fst_596_ = lean_ctor_get(v_pivot_589_, 0);
v___x_597_ = lean_array_fget_borrowed(v_as_590_, v_k_592_);
v_fst_598_ = lean_ctor_get(v___x_597_, 0);
v___x_599_ = lean_nat_dec_lt(v_fst_596_, v_fst_598_);
if (v___x_599_ == 0)
{
lean_object* v___x_600_; lean_object* v___x_601_; 
v___x_600_ = lean_unsigned_to_nat(1u);
v___x_601_ = lean_nat_add(v_k_592_, v___x_600_);
lean_dec(v_k_592_);
v_k_592_ = v___x_601_;
goto _start;
}
else
{
lean_object* v___x_603_; lean_object* v___x_604_; lean_object* v___x_605_; lean_object* v___x_606_; 
v___x_603_ = lean_array_fswap(v_as_590_, v_i_591_, v_k_592_);
v___x_604_ = lean_unsigned_to_nat(1u);
v___x_605_ = lean_nat_add(v_i_591_, v___x_604_);
lean_dec(v_i_591_);
v___x_606_ = lean_nat_add(v_k_592_, v___x_604_);
lean_dec(v_k_592_);
v_as_590_ = v___x_603_;
v_i_591_ = v___x_605_;
v_k_592_ = v___x_606_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14_spec__25___redArg___boxed(lean_object* v_hi_608_, lean_object* v_pivot_609_, lean_object* v_as_610_, lean_object* v_i_611_, lean_object* v_k_612_){
_start:
{
lean_object* v_res_613_; 
v_res_613_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14_spec__25___redArg(v_hi_608_, v_pivot_609_, v_as_610_, v_i_611_, v_k_612_);
lean_dec_ref(v_pivot_609_);
lean_dec(v_hi_608_);
return v_res_613_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14___redArg(lean_object* v_n_614_, lean_object* v_as_615_, lean_object* v_lo_616_, lean_object* v_hi_617_){
_start:
{
lean_object* v___y_619_; uint8_t v___x_629_; 
v___x_629_ = lean_nat_dec_lt(v_lo_616_, v_hi_617_);
if (v___x_629_ == 0)
{
lean_dec(v_lo_616_);
return v_as_615_;
}
else
{
lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v_mid_632_; lean_object* v___y_634_; lean_object* v___y_640_; lean_object* v___x_645_; lean_object* v___x_646_; uint8_t v___x_647_; 
v___x_630_ = lean_nat_add(v_lo_616_, v_hi_617_);
v___x_631_ = lean_unsigned_to_nat(1u);
v_mid_632_ = lean_nat_shiftr(v___x_630_, v___x_631_);
lean_dec(v___x_630_);
v___x_645_ = lean_array_fget_borrowed(v_as_615_, v_mid_632_);
v___x_646_ = lean_array_fget_borrowed(v_as_615_, v_lo_616_);
v___x_647_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14___redArg___lam__0(v___x_645_, v___x_646_);
if (v___x_647_ == 0)
{
v___y_640_ = v_as_615_;
goto v___jp_639_;
}
else
{
lean_object* v___x_648_; 
v___x_648_ = lean_array_fswap(v_as_615_, v_lo_616_, v_mid_632_);
v___y_640_ = v___x_648_;
goto v___jp_639_;
}
v___jp_633_:
{
lean_object* v___x_635_; lean_object* v___x_636_; uint8_t v___x_637_; 
v___x_635_ = lean_array_fget_borrowed(v___y_634_, v_mid_632_);
v___x_636_ = lean_array_fget_borrowed(v___y_634_, v_hi_617_);
v___x_637_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14___redArg___lam__0(v___x_635_, v___x_636_);
if (v___x_637_ == 0)
{
lean_dec(v_mid_632_);
v___y_619_ = v___y_634_;
goto v___jp_618_;
}
else
{
lean_object* v___x_638_; 
v___x_638_ = lean_array_fswap(v___y_634_, v_mid_632_, v_hi_617_);
lean_dec(v_mid_632_);
v___y_619_ = v___x_638_;
goto v___jp_618_;
}
}
v___jp_639_:
{
lean_object* v___x_641_; lean_object* v___x_642_; uint8_t v___x_643_; 
v___x_641_ = lean_array_fget_borrowed(v___y_640_, v_hi_617_);
v___x_642_ = lean_array_fget_borrowed(v___y_640_, v_lo_616_);
v___x_643_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14___redArg___lam__0(v___x_641_, v___x_642_);
if (v___x_643_ == 0)
{
v___y_634_ = v___y_640_;
goto v___jp_633_;
}
else
{
lean_object* v___x_644_; 
v___x_644_ = lean_array_fswap(v___y_640_, v_lo_616_, v_hi_617_);
v___y_634_ = v___x_644_;
goto v___jp_633_;
}
}
}
v___jp_618_:
{
lean_object* v_pivot_620_; lean_object* v___x_621_; lean_object* v_fst_622_; lean_object* v_snd_623_; uint8_t v___x_624_; 
v_pivot_620_ = lean_array_fget(v___y_619_, v_hi_617_);
lean_inc_n(v_lo_616_, 2);
v___x_621_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14_spec__25___redArg(v_hi_617_, v_pivot_620_, v___y_619_, v_lo_616_, v_lo_616_);
lean_dec(v_pivot_620_);
v_fst_622_ = lean_ctor_get(v___x_621_, 0);
lean_inc(v_fst_622_);
v_snd_623_ = lean_ctor_get(v___x_621_, 1);
lean_inc(v_snd_623_);
lean_dec_ref(v___x_621_);
v___x_624_ = lean_nat_dec_le(v_hi_617_, v_fst_622_);
if (v___x_624_ == 0)
{
lean_object* v___x_625_; lean_object* v___x_626_; lean_object* v___x_627_; 
v___x_625_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14___redArg(v_n_614_, v_snd_623_, v_lo_616_, v_fst_622_);
v___x_626_ = lean_unsigned_to_nat(1u);
v___x_627_ = lean_nat_add(v_fst_622_, v___x_626_);
lean_dec(v_fst_622_);
v_as_615_ = v___x_625_;
v_lo_616_ = v___x_627_;
goto _start;
}
else
{
lean_dec(v_fst_622_);
lean_dec(v_lo_616_);
return v_snd_623_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14___redArg___boxed(lean_object* v_n_649_, lean_object* v_as_650_, lean_object* v_lo_651_, lean_object* v_hi_652_){
_start:
{
lean_object* v_res_653_; 
v_res_653_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14___redArg(v_n_649_, v_as_650_, v_lo_651_, v_hi_652_);
lean_dec(v_hi_652_);
lean_dec(v_n_649_);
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
LEAN_EXPORT lean_object* l_IO_print___at___00IO_println___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__13_spec__23(lean_object* v_s_938_){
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
LEAN_EXPORT lean_object* l_IO_print___at___00IO_println___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__13_spec__23___boxed(lean_object* v_s_943_, lean_object* v_a_944_){
_start:
{
lean_object* v_res_945_; 
v_res_945_ = l_IO_print___at___00IO_println___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__13_spec__23(v_s_943_);
return v_res_945_;
}
}
LEAN_EXPORT lean_object* l_IO_println___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__13(lean_object* v_s_946_){
_start:
{
uint32_t v___x_948_; lean_object* v___x_949_; lean_object* v___x_950_; 
v___x_948_ = 10;
v___x_949_ = lean_string_push(v_s_946_, v___x_948_);
v___x_950_ = l_IO_print___at___00IO_println___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__13_spec__23(v___x_949_);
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
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11___redArg___lam__0(uint8_t v___x_954_, lean_object* v_a_955_, lean_object* v_b_956_){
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11___redArg___lam__0___boxed(lean_object* v___x_960_, lean_object* v_a_961_, lean_object* v_b_962_){
_start:
{
uint8_t v___x_10334__boxed_963_; uint8_t v_res_964_; lean_object* v_r_965_; 
v___x_10334__boxed_963_ = lean_unbox(v___x_960_);
v_res_964_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11___redArg___lam__0(v___x_10334__boxed_963_, v_a_961_, v_b_962_);
v_r_965_ = lean_box(v_res_964_);
return v_r_965_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11_spec__20___redArg(lean_object* v___x_966_, lean_object* v___x_967_, lean_object* v_hi_968_, lean_object* v_pivot_969_, lean_object* v_as_970_, lean_object* v_i_971_, lean_object* v_k_972_){
_start:
{
uint8_t v___x_973_; 
v___x_973_ = lean_nat_dec_lt(v_k_972_, v_hi_968_);
if (v___x_973_ == 0)
{
lean_object* v___x_974_; lean_object* v___x_975_; 
lean_dec(v_k_972_);
lean_dec(v_pivot_969_);
v___x_974_ = lean_array_fswap(v_as_970_, v_i_971_, v_hi_968_);
v___x_975_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_975_, 0, v_i_971_);
lean_ctor_set(v___x_975_, 1, v___x_974_);
return v___x_975_;
}
else
{
uint8_t v___x_976_; lean_object* v___x_977_; lean_object* v___x_978_; lean_object* v___x_979_; uint8_t v___x_980_; 
v___x_976_ = lean_nat_dec_lt(v___x_966_, v___x_967_);
v___x_977_ = lean_array_fget_borrowed(v_as_970_, v_k_972_);
lean_inc(v___x_977_);
v___x_978_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_977_, v___x_976_);
lean_inc(v_pivot_969_);
v___x_979_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_pivot_969_, v___x_976_);
v___x_980_ = lean_string_dec_lt(v___x_978_, v___x_979_);
lean_dec_ref(v___x_979_);
lean_dec_ref(v___x_978_);
if (v___x_980_ == 0)
{
lean_object* v___x_981_; lean_object* v___x_982_; 
v___x_981_ = lean_unsigned_to_nat(1u);
v___x_982_ = lean_nat_add(v_k_972_, v___x_981_);
lean_dec(v_k_972_);
v_k_972_ = v___x_982_;
goto _start;
}
else
{
lean_object* v___x_984_; lean_object* v___x_985_; lean_object* v___x_986_; lean_object* v___x_987_; 
v___x_984_ = lean_array_fswap(v_as_970_, v_i_971_, v_k_972_);
v___x_985_ = lean_unsigned_to_nat(1u);
v___x_986_ = lean_nat_add(v_i_971_, v___x_985_);
lean_dec(v_i_971_);
v___x_987_ = lean_nat_add(v_k_972_, v___x_985_);
lean_dec(v_k_972_);
v_as_970_ = v___x_984_;
v_i_971_ = v___x_986_;
v_k_972_ = v___x_987_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11_spec__20___redArg___boxed(lean_object* v___x_989_, lean_object* v___x_990_, lean_object* v_hi_991_, lean_object* v_pivot_992_, lean_object* v_as_993_, lean_object* v_i_994_, lean_object* v_k_995_){
_start:
{
lean_object* v_res_996_; 
v_res_996_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11_spec__20___redArg(v___x_989_, v___x_990_, v_hi_991_, v_pivot_992_, v_as_993_, v_i_994_, v_k_995_);
lean_dec(v_hi_991_);
lean_dec(v___x_990_);
lean_dec(v___x_989_);
return v_res_996_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11___redArg(lean_object* v___x_997_, lean_object* v___x_998_, lean_object* v_n_999_, lean_object* v_as_1000_, lean_object* v_lo_1001_, lean_object* v_hi_1002_){
_start:
{
lean_object* v___y_1004_; uint8_t v___x_1014_; 
v___x_1014_ = lean_nat_dec_lt(v_lo_1001_, v_hi_1002_);
if (v___x_1014_ == 0)
{
lean_dec(v_lo_1001_);
return v_as_1000_;
}
else
{
uint8_t v___x_1015_; lean_object* v___x_1016_; lean_object* v___x_1017_; lean_object* v_mid_1018_; lean_object* v___y_1020_; lean_object* v___y_1026_; lean_object* v___x_1031_; lean_object* v___x_1032_; uint8_t v___x_1033_; 
v___x_1015_ = lean_nat_dec_lt(v___x_997_, v___x_998_);
v___x_1016_ = lean_nat_add(v_lo_1001_, v_hi_1002_);
v___x_1017_ = lean_unsigned_to_nat(1u);
v_mid_1018_ = lean_nat_shiftr(v___x_1016_, v___x_1017_);
lean_dec(v___x_1016_);
v___x_1031_ = lean_array_fget_borrowed(v_as_1000_, v_mid_1018_);
v___x_1032_ = lean_array_fget_borrowed(v_as_1000_, v_lo_1001_);
lean_inc(v___x_1032_);
lean_inc(v___x_1031_);
v___x_1033_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11___redArg___lam__0(v___x_1015_, v___x_1031_, v___x_1032_);
if (v___x_1033_ == 0)
{
v___y_1026_ = v_as_1000_;
goto v___jp_1025_;
}
else
{
lean_object* v___x_1034_; 
v___x_1034_ = lean_array_fswap(v_as_1000_, v_lo_1001_, v_mid_1018_);
v___y_1026_ = v___x_1034_;
goto v___jp_1025_;
}
v___jp_1019_:
{
lean_object* v___x_1021_; lean_object* v___x_1022_; uint8_t v___x_1023_; 
v___x_1021_ = lean_array_fget_borrowed(v___y_1020_, v_mid_1018_);
v___x_1022_ = lean_array_fget_borrowed(v___y_1020_, v_hi_1002_);
lean_inc(v___x_1022_);
lean_inc(v___x_1021_);
v___x_1023_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11___redArg___lam__0(v___x_1015_, v___x_1021_, v___x_1022_);
if (v___x_1023_ == 0)
{
lean_dec(v_mid_1018_);
v___y_1004_ = v___y_1020_;
goto v___jp_1003_;
}
else
{
lean_object* v___x_1024_; 
v___x_1024_ = lean_array_fswap(v___y_1020_, v_mid_1018_, v_hi_1002_);
lean_dec(v_mid_1018_);
v___y_1004_ = v___x_1024_;
goto v___jp_1003_;
}
}
v___jp_1025_:
{
lean_object* v___x_1027_; lean_object* v___x_1028_; uint8_t v___x_1029_; 
v___x_1027_ = lean_array_fget_borrowed(v___y_1026_, v_hi_1002_);
v___x_1028_ = lean_array_fget_borrowed(v___y_1026_, v_lo_1001_);
lean_inc(v___x_1028_);
lean_inc(v___x_1027_);
v___x_1029_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11___redArg___lam__0(v___x_1015_, v___x_1027_, v___x_1028_);
if (v___x_1029_ == 0)
{
v___y_1020_ = v___y_1026_;
goto v___jp_1019_;
}
else
{
lean_object* v___x_1030_; 
v___x_1030_ = lean_array_fswap(v___y_1026_, v_lo_1001_, v_hi_1002_);
v___y_1020_ = v___x_1030_;
goto v___jp_1019_;
}
}
}
v___jp_1003_:
{
lean_object* v_pivot_1005_; lean_object* v___x_1006_; lean_object* v_fst_1007_; lean_object* v_snd_1008_; uint8_t v___x_1009_; 
v_pivot_1005_ = lean_array_fget(v___y_1004_, v_hi_1002_);
lean_inc_n(v_lo_1001_, 2);
v___x_1006_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11_spec__20___redArg(v___x_997_, v___x_998_, v_hi_1002_, v_pivot_1005_, v___y_1004_, v_lo_1001_, v_lo_1001_);
v_fst_1007_ = lean_ctor_get(v___x_1006_, 0);
lean_inc(v_fst_1007_);
v_snd_1008_ = lean_ctor_get(v___x_1006_, 1);
lean_inc(v_snd_1008_);
lean_dec_ref(v___x_1006_);
v___x_1009_ = lean_nat_dec_le(v_hi_1002_, v_fst_1007_);
if (v___x_1009_ == 0)
{
lean_object* v___x_1010_; lean_object* v___x_1011_; lean_object* v___x_1012_; 
v___x_1010_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11___redArg(v___x_997_, v___x_998_, v_n_999_, v_snd_1008_, v_lo_1001_, v_fst_1007_);
v___x_1011_ = lean_unsigned_to_nat(1u);
v___x_1012_ = lean_nat_add(v_fst_1007_, v___x_1011_);
lean_dec(v_fst_1007_);
v_as_1000_ = v___x_1010_;
v_lo_1001_ = v___x_1012_;
goto _start;
}
else
{
lean_dec(v_fst_1007_);
lean_dec(v_lo_1001_);
return v_snd_1008_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11___redArg___boxed(lean_object* v___x_1035_, lean_object* v___x_1036_, lean_object* v_n_1037_, lean_object* v_as_1038_, lean_object* v_lo_1039_, lean_object* v_hi_1040_){
_start:
{
lean_object* v_res_1041_; 
v_res_1041_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11___redArg(v___x_1035_, v___x_1036_, v_n_1037_, v_as_1038_, v_lo_1039_, v_hi_1040_);
lean_dec(v_hi_1040_);
lean_dec(v_n_1037_);
lean_dec(v___x_1036_);
lean_dec(v___x_1035_);
return v_res_1041_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__10(lean_object* v___x_1044_, lean_object* v___x_1045_, lean_object* v___x_1046_, size_t v_sz_1047_, size_t v_i_1048_, lean_object* v_bs_1049_){
_start:
{
uint8_t v___x_1050_; 
v___x_1050_ = lean_usize_dec_lt(v_i_1048_, v_sz_1047_);
if (v___x_1050_ == 0)
{
lean_dec_ref(v___x_1044_);
return v_bs_1049_;
}
else
{
uint8_t v___x_1051_; lean_object* v_v_1052_; lean_object* v___x_1053_; lean_object* v_bs_x27_1054_; lean_object* v___x_1055_; lean_object* v___x_1056_; lean_object* v___x_1057_; lean_object* v___x_1058_; lean_object* v___x_1059_; lean_object* v___x_1060_; lean_object* v___x_1061_; lean_object* v___x_1062_; size_t v___x_1063_; size_t v___x_1064_; lean_object* v___x_1065_; 
v___x_1051_ = lean_nat_dec_lt(v___x_1045_, v___x_1046_);
v_v_1052_ = lean_array_uget(v_bs_1049_, v_i_1048_);
v___x_1053_ = lean_unsigned_to_nat(0u);
v_bs_x27_1054_ = lean_array_uset(v_bs_1049_, v_i_1048_, v___x_1053_);
v___x_1055_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__10___closed__0));
lean_inc_ref(v___x_1044_);
v___x_1056_ = lean_string_append(v___x_1044_, v___x_1055_);
v___x_1057_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_v_1052_, v___x_1051_);
v___x_1058_ = lean_string_append(v___x_1056_, v___x_1057_);
lean_dec_ref(v___x_1057_);
v___x_1059_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__10___closed__1));
v___x_1060_ = lean_string_append(v___x_1058_, v___x_1059_);
v___x_1061_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordedMarker___closed__0));
v___x_1062_ = lean_string_append(v___x_1060_, v___x_1061_);
v___x_1063_ = ((size_t)1ULL);
v___x_1064_ = lean_usize_add(v_i_1048_, v___x_1063_);
v___x_1065_ = lean_array_uset(v_bs_x27_1054_, v_i_1048_, v___x_1062_);
v_i_1048_ = v___x_1064_;
v_bs_1049_ = v___x_1065_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__10___boxed(lean_object* v___x_1067_, lean_object* v___x_1068_, lean_object* v___x_1069_, lean_object* v_sz_1070_, lean_object* v_i_1071_, lean_object* v_bs_1072_){
_start:
{
size_t v_sz_boxed_1073_; size_t v_i_boxed_1074_; lean_object* v_res_1075_; 
v_sz_boxed_1073_ = lean_unbox_usize(v_sz_1070_);
lean_dec(v_sz_1070_);
v_i_boxed_1074_ = lean_unbox_usize(v_i_1071_);
lean_dec(v_i_1071_);
v_res_1075_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__10(v___x_1067_, v___x_1068_, v___x_1069_, v_sz_boxed_1073_, v_i_boxed_1074_, v_bs_1072_);
lean_dec(v___x_1069_);
lean_dec(v___x_1068_);
return v_res_1075_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__12(lean_object* v_as_1076_, size_t v_sz_1077_, size_t v_i_1078_, lean_object* v_b_1079_){
_start:
{
lean_object* v_a_1082_; uint8_t v___x_1086_; 
v___x_1086_ = lean_usize_dec_lt(v_i_1078_, v_sz_1077_);
if (v___x_1086_ == 0)
{
lean_object* v___x_1087_; 
v___x_1087_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1087_, 0, v_b_1079_);
return v___x_1087_;
}
else
{
lean_object* v_a_1088_; lean_object* v_fst_1089_; lean_object* v_snd_1090_; lean_object* v_fst_1091_; lean_object* v_snd_1092_; lean_object* v___x_1094_; uint8_t v_isShared_1095_; uint8_t v_isSharedCheck_1131_; 
v_a_1088_ = lean_array_uget_borrowed(v_as_1076_, v_i_1078_);
v_fst_1089_ = lean_ctor_get(v_a_1088_, 0);
v_snd_1090_ = lean_ctor_get(v_a_1088_, 1);
v_fst_1091_ = lean_ctor_get(v_b_1079_, 0);
v_snd_1092_ = lean_ctor_get(v_b_1079_, 1);
v_isSharedCheck_1131_ = !lean_is_exclusive(v_b_1079_);
if (v_isSharedCheck_1131_ == 0)
{
v___x_1094_ = v_b_1079_;
v_isShared_1095_ = v_isSharedCheck_1131_;
goto v_resetjp_1093_;
}
else
{
lean_inc(v_snd_1092_);
lean_inc(v_fst_1091_);
lean_dec(v_b_1079_);
v___x_1094_ = lean_box(0);
v_isShared_1095_ = v_isSharedCheck_1131_;
goto v_resetjp_1093_;
}
v_resetjp_1093_:
{
lean_object* v___x_1096_; lean_object* v___x_1097_; lean_object* v___x_1098_; uint8_t v___x_1099_; 
v___x_1096_ = lean_unsigned_to_nat(1u);
v___x_1097_ = lean_nat_sub(v_fst_1089_, v___x_1096_);
v___x_1098_ = lean_array_get_size(v_fst_1091_);
v___x_1099_ = lean_nat_dec_lt(v___x_1097_, v___x_1098_);
if (v___x_1099_ == 0)
{
lean_object* v___x_1101_; 
lean_dec(v___x_1097_);
if (v_isShared_1095_ == 0)
{
v___x_1101_ = v___x_1094_;
goto v_reusejp_1100_;
}
else
{
lean_object* v_reuseFailAlloc_1102_; 
v_reuseFailAlloc_1102_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1102_, 0, v_fst_1091_);
lean_ctor_set(v_reuseFailAlloc_1102_, 1, v_snd_1092_);
v___x_1101_ = v_reuseFailAlloc_1102_;
goto v_reusejp_1100_;
}
v_reusejp_1100_:
{
v_a_1082_ = v___x_1101_;
goto v___jp_1081_;
}
}
else
{
lean_object* v___x_1103_; lean_object* v___x_1104_; lean_object* v___x_1105_; lean_object* v___y_1107_; lean_object* v___x_1120_; lean_object* v___y_1122_; lean_object* v___y_1123_; uint8_t v___x_1125_; 
v___x_1103_ = lean_unsigned_to_nat(0u);
v___x_1104_ = lean_array_fget_borrowed(v_fst_1091_, v___x_1097_);
v___x_1105_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_leadingWhitespace(v___x_1104_);
v___x_1120_ = lean_array_get_size(v_snd_1090_);
v___x_1125_ = lean_nat_dec_eq(v___x_1120_, v___x_1103_);
if (v___x_1125_ == 0)
{
lean_object* v___x_1126_; lean_object* v___y_1128_; uint8_t v___x_1130_; 
v___x_1126_ = lean_nat_sub(v___x_1120_, v___x_1096_);
v___x_1130_ = lean_nat_dec_le(v___x_1103_, v___x_1126_);
if (v___x_1130_ == 0)
{
lean_inc(v___x_1126_);
v___y_1128_ = v___x_1126_;
goto v___jp_1127_;
}
else
{
v___y_1128_ = v___x_1103_;
goto v___jp_1127_;
}
v___jp_1127_:
{
uint8_t v___x_1129_; 
v___x_1129_ = lean_nat_dec_le(v___y_1128_, v___x_1126_);
if (v___x_1129_ == 0)
{
lean_dec(v___x_1126_);
lean_inc(v___y_1128_);
v___y_1122_ = v___y_1128_;
v___y_1123_ = v___y_1128_;
goto v___jp_1121_;
}
else
{
v___y_1122_ = v___y_1128_;
v___y_1123_ = v___x_1126_;
goto v___jp_1121_;
}
}
}
else
{
lean_inc(v_snd_1090_);
v___y_1107_ = v_snd_1090_;
goto v___jp_1106_;
}
v___jp_1106_:
{
size_t v_sz_1108_; size_t v___x_1109_; lean_object* v___x_1110_; lean_object* v___x_1111_; lean_object* v___x_1112_; lean_object* v___x_1113_; lean_object* v___x_1114_; lean_object* v___x_1115_; lean_object* v___x_1116_; lean_object* v___x_1118_; 
v_sz_1108_ = lean_array_size(v___y_1107_);
v___x_1109_ = ((size_t)0ULL);
v___x_1110_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__10(v___x_1105_, v___x_1097_, v___x_1098_, v_sz_1108_, v___x_1109_, v___y_1107_);
lean_inc(v___x_1097_);
v___x_1111_ = l_Array_extract___redArg(v_fst_1091_, v___x_1103_, v___x_1097_);
v___x_1112_ = l_Array_append___redArg(v___x_1111_, v___x_1110_);
v___x_1113_ = l_Array_extract___redArg(v_fst_1091_, v___x_1097_, v___x_1098_);
lean_dec(v_fst_1091_);
v___x_1114_ = l_Array_append___redArg(v___x_1112_, v___x_1113_);
lean_dec_ref(v___x_1113_);
v___x_1115_ = lean_array_get_size(v___x_1110_);
lean_dec_ref(v___x_1110_);
v___x_1116_ = lean_nat_add(v_snd_1092_, v___x_1115_);
lean_dec(v_snd_1092_);
if (v_isShared_1095_ == 0)
{
lean_ctor_set(v___x_1094_, 1, v___x_1116_);
lean_ctor_set(v___x_1094_, 0, v___x_1114_);
v___x_1118_ = v___x_1094_;
goto v_reusejp_1117_;
}
else
{
lean_object* v_reuseFailAlloc_1119_; 
v_reuseFailAlloc_1119_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1119_, 0, v___x_1114_);
lean_ctor_set(v_reuseFailAlloc_1119_, 1, v___x_1116_);
v___x_1118_ = v_reuseFailAlloc_1119_;
goto v_reusejp_1117_;
}
v_reusejp_1117_:
{
v_a_1082_ = v___x_1118_;
goto v___jp_1081_;
}
}
v___jp_1121_:
{
lean_object* v___x_1124_; 
lean_inc(v_snd_1090_);
v___x_1124_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11___redArg(v___x_1097_, v___x_1098_, v___x_1120_, v_snd_1090_, v___y_1122_, v___y_1123_);
lean_dec(v___y_1123_);
v___y_1107_ = v___x_1124_;
goto v___jp_1106_;
}
}
}
}
v___jp_1081_:
{
size_t v___x_1083_; size_t v___x_1084_; 
v___x_1083_ = ((size_t)1ULL);
v___x_1084_ = lean_usize_add(v_i_1078_, v___x_1083_);
v_i_1078_ = v___x_1084_;
v_b_1079_ = v_a_1082_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__12___boxed(lean_object* v_as_1132_, lean_object* v_sz_1133_, lean_object* v_i_1134_, lean_object* v_b_1135_, lean_object* v___y_1136_){
_start:
{
size_t v_sz_boxed_1137_; size_t v_i_boxed_1138_; lean_object* v_res_1139_; 
v_sz_boxed_1137_ = lean_unbox_usize(v_sz_1133_);
lean_dec(v_sz_1133_);
v_i_boxed_1138_ = lean_unbox_usize(v_i_1134_);
lean_dec(v_i_1134_);
v_res_1139_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__12(v_as_1132_, v_sz_boxed_1137_, v_i_boxed_1138_, v_b_1135_);
lean_dec_ref(v_as_1132_);
return v_res_1139_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__2(void){
_start:
{
lean_object* v___x_1142_; lean_object* v___x_1143_; lean_object* v___x_1144_; 
v___x_1142_ = lean_box(0);
v___x_1143_ = lean_unsigned_to_nat(16u);
v___x_1144_ = lean_mk_array(v___x_1143_, v___x_1142_);
return v___x_1144_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__3(void){
_start:
{
lean_object* v___x_1145_; lean_object* v___x_1146_; lean_object* v___x_1147_; 
v___x_1145_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__2, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__2);
v___x_1146_ = lean_unsigned_to_nat(0u);
v___x_1147_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1147_, 0, v___x_1146_);
lean_ctor_set(v___x_1147_, 1, v___x_1145_);
return v___x_1147_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18(lean_object* v_as_1156_, size_t v_sz_1157_, size_t v_i_1158_, lean_object* v_b_1159_){
_start:
{
lean_object* v_a_1162_; uint8_t v___x_1166_; 
v___x_1166_ = lean_usize_dec_lt(v_i_1158_, v_sz_1157_);
if (v___x_1166_ == 0)
{
lean_object* v___x_1167_; 
v___x_1167_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1167_, 0, v_b_1159_);
return v___x_1167_;
}
else
{
lean_object* v_a_1168_; lean_object* v_snd_1169_; lean_object* v_fst_1170_; lean_object* v_snd_1171_; lean_object* v___x_1173_; uint8_t v_isShared_1174_; uint8_t v_isSharedCheck_1278_; 
v_a_1168_ = lean_array_uget_borrowed(v_as_1156_, v_i_1158_);
v_snd_1169_ = lean_ctor_get(v_a_1168_, 1);
lean_inc(v_snd_1169_);
v_fst_1170_ = lean_ctor_get(v_snd_1169_, 0);
v_snd_1171_ = lean_ctor_get(v_snd_1169_, 1);
v_isSharedCheck_1278_ = !lean_is_exclusive(v_snd_1169_);
if (v_isSharedCheck_1278_ == 0)
{
v___x_1173_ = v_snd_1169_;
v_isShared_1174_ = v_isSharedCheck_1278_;
goto v_resetjp_1172_;
}
else
{
lean_inc(v_snd_1171_);
lean_inc(v_fst_1170_);
lean_dec(v_snd_1169_);
v___x_1173_ = lean_box(0);
v_isShared_1174_ = v_isSharedCheck_1278_;
goto v_resetjp_1172_;
}
v_resetjp_1172_:
{
lean_object* v___x_1175_; lean_object* v___y_1177_; lean_object* v___y_1178_; lean_object* v___y_1179_; lean_object* v___x_1189_; lean_object* v___x_1190_; size_t v_sz_1191_; size_t v___x_1192_; lean_object* v___x_1193_; 
v___x_1175_ = lean_box(0);
v___x_1189_ = lean_unsigned_to_nat(0u);
v___x_1190_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__3);
v_sz_1191_ = lean_array_size(v_snd_1171_);
v___x_1192_ = ((size_t)0ULL);
v___x_1193_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__6(v_snd_1171_, v_sz_1191_, v___x_1192_, v___x_1190_);
if (lean_ptr_tag(v___x_1193_) == 0)
{
lean_object* v_a_1194_; lean_object* v___x_1195_; 
v_a_1194_ = lean_ctor_get(v___x_1193_, 0);
lean_inc(v_a_1194_);
lean_dec_ref_known(v___x_1193_, 1);
v___x_1195_ = l_IO_FS_readFile(v_fst_1170_);
if (lean_ptr_tag(v___x_1195_) == 0)
{
lean_object* v_a_1196_; lean_object* v___x_1197_; lean_object* v___x_1198_; lean_object* v_size_1199_; lean_object* v_buckets_1200_; lean_object* v___x_1201_; lean_object* v___x_1202_; lean_object* v___x_1203_; size_t v_sz_1204_; lean_object* v___x_1205_; lean_object* v___y_1207_; lean_object* v___y_1208_; lean_object* v___y_1235_; lean_object* v___y_1236_; lean_object* v___y_1237_; lean_object* v___y_1238_; lean_object* v___y_1239_; lean_object* v___y_1242_; lean_object* v___y_1243_; lean_object* v___y_1244_; lean_object* v___y_1245_; lean_object* v___y_1246_; lean_object* v___y_1249_; lean_object* v___x_1255_; lean_object* v___x_1256_; uint8_t v___x_1257_; 
lean_dec(v_snd_1171_);
v_a_1196_ = lean_ctor_get(v___x_1195_, 0);
lean_inc_n(v_a_1196_, 2);
lean_dec_ref_known(v___x_1195_, 1);
v___x_1197_ = lean_string_utf8_byte_size(v_a_1196_);
v___x_1198_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1198_, 0, v_a_1196_);
lean_ctor_set(v___x_1198_, 1, v___x_1189_);
lean_ctor_set(v___x_1198_, 2, v___x_1197_);
v_size_1199_ = lean_ctor_get(v_a_1194_, 0);
lean_inc(v_size_1199_);
v_buckets_1200_ = lean_ctor_get(v_a_1194_, 1);
lean_inc_ref(v_buckets_1200_);
lean_dec(v_a_1194_);
v___x_1201_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__7___closed__0, &l_String_Slice_splitToSubslice___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__7___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__7___closed__0);
v___x_1202_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__4));
v___x_1203_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__8___redArg(v_a_1196_, v___x_1198_, v___x_1197_, v___x_1201_, v___x_1202_);
lean_dec_ref_known(v___x_1198_, 3);
v_sz_1204_ = lean_array_size(v___x_1203_);
v___x_1205_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__9(v_sz_1204_, v___x_1192_, v___x_1203_);
v___x_1255_ = lean_mk_empty_array_with_capacity(v_size_1199_);
lean_dec(v_size_1199_);
v___x_1256_ = lean_array_get_size(v_buckets_1200_);
v___x_1257_ = lean_nat_dec_lt(v___x_1189_, v___x_1256_);
if (v___x_1257_ == 0)
{
lean_dec_ref(v_buckets_1200_);
v___y_1249_ = v___x_1255_;
goto v___jp_1248_;
}
else
{
size_t v___x_1258_; lean_object* v___x_1259_; 
v___x_1258_ = lean_usize_of_nat(v___x_1256_);
v___x_1259_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__16(v_buckets_1200_, v___x_1192_, v___x_1258_, v___x_1255_);
lean_dec_ref(v_buckets_1200_);
v___y_1249_ = v___x_1259_;
goto v___jp_1248_;
}
v___jp_1206_:
{
lean_object* v___x_1210_; 
if (v_isShared_1174_ == 0)
{
lean_ctor_set(v___x_1173_, 1, v___x_1189_);
lean_ctor_set(v___x_1173_, 0, v___x_1205_);
v___x_1210_ = v___x_1173_;
goto v_reusejp_1209_;
}
else
{
lean_object* v_reuseFailAlloc_1233_; 
v_reuseFailAlloc_1233_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1233_, 0, v___x_1205_);
lean_ctor_set(v_reuseFailAlloc_1233_, 1, v___x_1189_);
v___x_1210_ = v_reuseFailAlloc_1233_;
goto v_reusejp_1209_;
}
v_reusejp_1209_:
{
size_t v_sz_1211_; lean_object* v___x_1212_; 
v_sz_1211_ = lean_array_size(v___y_1208_);
v___x_1212_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__12(v___y_1208_, v_sz_1211_, v___x_1192_, v___x_1210_);
lean_dec_ref(v___y_1208_);
if (lean_ptr_tag(v___x_1212_) == 0)
{
lean_object* v_a_1213_; lean_object* v_fst_1214_; lean_object* v_snd_1215_; uint8_t v___x_1216_; 
v_a_1213_ = lean_ctor_get(v___x_1212_, 0);
lean_inc(v_a_1213_);
lean_dec_ref_known(v___x_1212_, 1);
v_fst_1214_ = lean_ctor_get(v_a_1213_, 0);
lean_inc(v_fst_1214_);
v_snd_1215_ = lean_ctor_get(v_a_1213_, 1);
lean_inc(v_snd_1215_);
lean_dec(v_a_1213_);
v___x_1216_ = lean_nat_dec_lt(v___x_1189_, v_snd_1215_);
if (v___x_1216_ == 0)
{
lean_dec(v_snd_1215_);
lean_dec(v_fst_1214_);
lean_dec(v_fst_1170_);
v_a_1162_ = v___x_1175_;
goto v___jp_1161_;
}
else
{
lean_object* v___x_1217_; lean_object* v___x_1218_; lean_object* v___x_1219_; lean_object* v___x_1220_; lean_object* v___x_1221_; uint8_t v___x_1222_; 
v___x_1217_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__5));
v___x_1218_ = l_Nat_reprFast(v_snd_1215_);
v___x_1219_ = lean_string_append(v___x_1217_, v___x_1218_);
lean_dec_ref(v___x_1218_);
v___x_1220_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__6));
v___x_1221_ = lean_string_append(v___x_1219_, v___x_1220_);
v___x_1222_ = lean_nat_dec_eq(v_snd_1215_, v___y_1207_);
lean_dec(v_snd_1215_);
if (v___x_1222_ == 0)
{
lean_object* v___x_1223_; 
v___x_1223_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__7));
v___y_1177_ = v___x_1221_;
v___y_1178_ = v_fst_1214_;
v___y_1179_ = v___x_1223_;
goto v___jp_1176_;
}
else
{
lean_object* v___x_1224_; 
v___x_1224_ = ((lean_object*)(l_Lake_BuiltinLint_instInhabitedExceptionRecord_default___closed__0));
v___y_1177_ = v___x_1221_;
v___y_1178_ = v_fst_1214_;
v___y_1179_ = v___x_1224_;
goto v___jp_1176_;
}
}
}
else
{
lean_object* v_a_1225_; lean_object* v___x_1227_; uint8_t v_isShared_1228_; uint8_t v_isSharedCheck_1232_; 
lean_dec(v_fst_1170_);
v_a_1225_ = lean_ctor_get(v___x_1212_, 0);
v_isSharedCheck_1232_ = !lean_is_exclusive(v___x_1212_);
if (v_isSharedCheck_1232_ == 0)
{
v___x_1227_ = v___x_1212_;
v_isShared_1228_ = v_isSharedCheck_1232_;
goto v_resetjp_1226_;
}
else
{
lean_inc(v_a_1225_);
lean_dec(v___x_1212_);
v___x_1227_ = lean_box(0);
v_isShared_1228_ = v_isSharedCheck_1232_;
goto v_resetjp_1226_;
}
v_resetjp_1226_:
{
lean_object* v___x_1230_; 
if (v_isShared_1228_ == 0)
{
v___x_1230_ = v___x_1227_;
goto v_reusejp_1229_;
}
else
{
lean_object* v_reuseFailAlloc_1231_; 
v_reuseFailAlloc_1231_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1231_, 0, v_a_1225_);
v___x_1230_ = v_reuseFailAlloc_1231_;
goto v_reusejp_1229_;
}
v_reusejp_1229_:
{
return v___x_1230_;
}
}
}
}
}
v___jp_1234_:
{
lean_object* v___x_1240_; 
v___x_1240_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14___redArg(v___y_1236_, v___y_1238_, v___y_1235_, v___y_1239_);
lean_dec(v___y_1239_);
lean_dec(v___y_1236_);
v___y_1207_ = v___y_1237_;
v___y_1208_ = v___x_1240_;
goto v___jp_1206_;
}
v___jp_1241_:
{
uint8_t v___x_1247_; 
v___x_1247_ = lean_nat_dec_le(v___y_1246_, v___y_1243_);
if (v___x_1247_ == 0)
{
lean_dec(v___y_1243_);
lean_inc(v___y_1246_);
v___y_1235_ = v___y_1246_;
v___y_1236_ = v___y_1242_;
v___y_1237_ = v___y_1245_;
v___y_1238_ = v___y_1244_;
v___y_1239_ = v___y_1246_;
goto v___jp_1234_;
}
else
{
v___y_1235_ = v___y_1246_;
v___y_1236_ = v___y_1242_;
v___y_1237_ = v___y_1245_;
v___y_1238_ = v___y_1244_;
v___y_1239_ = v___y_1243_;
goto v___jp_1234_;
}
}
v___jp_1248_:
{
lean_object* v___x_1250_; lean_object* v___x_1251_; uint8_t v___x_1252_; 
v___x_1250_ = lean_unsigned_to_nat(1u);
v___x_1251_ = lean_array_get_size(v___y_1249_);
v___x_1252_ = lean_nat_dec_eq(v___x_1251_, v___x_1189_);
if (v___x_1252_ == 0)
{
lean_object* v___x_1253_; uint8_t v___x_1254_; 
v___x_1253_ = lean_nat_sub(v___x_1251_, v___x_1250_);
v___x_1254_ = lean_nat_dec_le(v___x_1189_, v___x_1253_);
if (v___x_1254_ == 0)
{
lean_inc(v___x_1253_);
v___y_1242_ = v___x_1251_;
v___y_1243_ = v___x_1253_;
v___y_1244_ = v___y_1249_;
v___y_1245_ = v___x_1250_;
v___y_1246_ = v___x_1253_;
goto v___jp_1241_;
}
else
{
v___y_1242_ = v___x_1251_;
v___y_1243_ = v___x_1253_;
v___y_1244_ = v___y_1249_;
v___y_1245_ = v___x_1250_;
v___y_1246_ = v___x_1189_;
goto v___jp_1241_;
}
}
else
{
v___y_1207_ = v___x_1250_;
v___y_1208_ = v___y_1249_;
goto v___jp_1206_;
}
}
}
else
{
lean_object* v___x_1260_; lean_object* v___x_1261_; lean_object* v___x_1262_; lean_object* v___x_1263_; lean_object* v___x_1264_; lean_object* v___x_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; lean_object* v___x_1268_; lean_object* v___x_1269_; 
lean_dec_ref_known(v___x_1195_, 1);
lean_dec(v_a_1194_);
lean_del_object(v___x_1173_);
v___x_1260_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__8));
v___x_1261_ = lean_string_append(v___x_1260_, v_fst_1170_);
lean_dec(v_fst_1170_);
v___x_1262_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__9));
v___x_1263_ = lean_string_append(v___x_1261_, v___x_1262_);
v___x_1264_ = lean_array_get_size(v_snd_1171_);
lean_dec(v_snd_1171_);
v___x_1265_ = l_Nat_reprFast(v___x_1264_);
v___x_1266_ = lean_string_append(v___x_1263_, v___x_1265_);
lean_dec_ref(v___x_1265_);
v___x_1267_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__10));
v___x_1268_ = lean_string_append(v___x_1266_, v___x_1267_);
v___x_1269_ = l_IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17(v___x_1268_);
if (lean_ptr_tag(v___x_1269_) == 0)
{
lean_dec_ref_known(v___x_1269_, 1);
v_a_1162_ = v___x_1175_;
goto v___jp_1161_;
}
else
{
return v___x_1269_;
}
}
}
else
{
lean_object* v_a_1270_; lean_object* v___x_1272_; uint8_t v_isShared_1273_; uint8_t v_isSharedCheck_1277_; 
lean_del_object(v___x_1173_);
lean_dec(v_snd_1171_);
lean_dec(v_fst_1170_);
v_a_1270_ = lean_ctor_get(v___x_1193_, 0);
v_isSharedCheck_1277_ = !lean_is_exclusive(v___x_1193_);
if (v_isSharedCheck_1277_ == 0)
{
v___x_1272_ = v___x_1193_;
v_isShared_1273_ = v_isSharedCheck_1277_;
goto v_resetjp_1271_;
}
else
{
lean_inc(v_a_1270_);
lean_dec(v___x_1193_);
v___x_1272_ = lean_box(0);
v_isShared_1273_ = v_isSharedCheck_1277_;
goto v_resetjp_1271_;
}
v_resetjp_1271_:
{
lean_object* v___x_1275_; 
if (v_isShared_1273_ == 0)
{
v___x_1275_ = v___x_1272_;
goto v_reusejp_1274_;
}
else
{
lean_object* v_reuseFailAlloc_1276_; 
v_reuseFailAlloc_1276_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1276_, 0, v_a_1270_);
v___x_1275_ = v_reuseFailAlloc_1276_;
goto v_reusejp_1274_;
}
v_reusejp_1274_:
{
return v___x_1275_;
}
}
}
v___jp_1176_:
{
lean_object* v___x_1180_; lean_object* v___x_1181_; lean_object* v___x_1182_; lean_object* v___x_1183_; lean_object* v___x_1184_; 
v___x_1180_ = lean_string_append(v___y_1177_, v___y_1179_);
v___x_1181_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__0));
v___x_1182_ = lean_string_append(v___x_1180_, v___x_1181_);
v___x_1183_ = lean_string_append(v___x_1182_, v_fst_1170_);
v___x_1184_ = l_IO_println___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__13(v___x_1183_);
if (lean_ptr_tag(v___x_1184_) == 0)
{
lean_object* v___x_1185_; lean_object* v___x_1186_; lean_object* v___x_1187_; lean_object* v___x_1188_; 
lean_dec_ref_known(v___x_1184_, 1);
v___x_1185_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___closed__1));
v___x_1186_ = lean_array_to_list(v___y_1178_);
v___x_1187_ = l_String_intercalate(v___x_1185_, v___x_1186_);
v___x_1188_ = l_IO_FS_writeFile(v_fst_1170_, v___x_1187_);
lean_dec_ref(v___x_1187_);
lean_dec(v_fst_1170_);
if (lean_ptr_tag(v___x_1188_) == 0)
{
lean_dec_ref_known(v___x_1188_, 1);
v_a_1162_ = v___x_1175_;
goto v___jp_1161_;
}
else
{
return v___x_1188_;
}
}
else
{
lean_dec(v___y_1178_);
lean_dec(v_fst_1170_);
return v___x_1184_;
}
}
}
}
v___jp_1161_:
{
size_t v___x_1163_; size_t v___x_1164_; 
v___x_1163_ = ((size_t)1ULL);
v___x_1164_ = lean_usize_add(v_i_1158_, v___x_1163_);
v_i_1158_ = v___x_1164_;
v_b_1159_ = v_a_1162_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18___boxed(lean_object* v_as_1279_, lean_object* v_sz_1280_, lean_object* v_i_1281_, lean_object* v_b_1282_, lean_object* v___y_1283_){
_start:
{
size_t v_sz_boxed_1284_; size_t v_i_boxed_1285_; lean_object* v_res_1286_; 
v_sz_boxed_1284_ = lean_unbox_usize(v_sz_1280_);
lean_dec(v_sz_1280_);
v_i_boxed_1285_ = lean_unbox_usize(v_i_1281_);
lean_dec(v_i_1281_);
v_res_1286_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18(v_as_1279_, v_sz_boxed_1284_, v_i_boxed_1285_, v_b_1282_);
lean_dec_ref(v_as_1279_);
return v_res_1286_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__2___redArg(lean_object* v_a_1287_, lean_object* v_x_1288_){
_start:
{
if (!lean_is_scalar(v_x_1288_))
{
lean_object* v_key_1290_; lean_object* v_tail_1291_; uint8_t v___x_1292_; 
v_key_1290_ = lean_ctor_get(v_x_1288_, 0);
v_tail_1291_ = lean_ctor_get(v_x_1288_, 2);
v___x_1292_ = lean_string_dec_eq(v_key_1290_, v_a_1287_);
if (v___x_1292_ == 0)
{
v_x_1288_ = v_tail_1291_;
goto _start;
}
else
{
return v___x_1292_;
}
}
else
{
uint8_t v___x_1289_; 
v___x_1289_ = 0;
return v___x_1289_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__2___redArg___boxed(lean_object* v_a_1294_, lean_object* v_x_1295_){
_start:
{
uint8_t v_res_1296_; lean_object* v_r_1297_; 
v_res_1296_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__2___redArg(v_a_1294_, v_x_1295_);
lean_dec(v_x_1295_);
lean_dec_ref(v_a_1294_);
v_r_1297_ = lean_box(v_res_1296_);
return v_r_1297_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__4___redArg(lean_object* v_a_1298_, lean_object* v_b_1299_, lean_object* v_x_1300_){
_start:
{
if (!lean_is_scalar(v_x_1300_))
{
lean_object* v_key_1301_; lean_object* v_value_1302_; lean_object* v_tail_1303_; lean_object* v___x_1305_; uint8_t v_isShared_1306_; uint8_t v_isSharedCheck_1315_; 
v_key_1301_ = lean_ctor_get(v_x_1300_, 0);
v_value_1302_ = lean_ctor_get(v_x_1300_, 1);
v_tail_1303_ = lean_ctor_get(v_x_1300_, 2);
v_isSharedCheck_1315_ = !lean_is_exclusive(v_x_1300_);
if (v_isSharedCheck_1315_ == 0)
{
v___x_1305_ = v_x_1300_;
v_isShared_1306_ = v_isSharedCheck_1315_;
goto v_resetjp_1304_;
}
else
{
lean_inc(v_tail_1303_);
lean_inc(v_value_1302_);
lean_inc(v_key_1301_);
lean_dec(v_x_1300_);
v___x_1305_ = lean_box(0);
v_isShared_1306_ = v_isSharedCheck_1315_;
goto v_resetjp_1304_;
}
v_resetjp_1304_:
{
uint8_t v___x_1307_; 
v___x_1307_ = lean_string_dec_eq(v_key_1301_, v_a_1298_);
if (v___x_1307_ == 0)
{
lean_object* v___x_1308_; lean_object* v___x_1310_; 
v___x_1308_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__4___redArg(v_a_1298_, v_b_1299_, v_tail_1303_);
if (v_isShared_1306_ == 0)
{
lean_ctor_set(v___x_1305_, 2, v___x_1308_);
v___x_1310_ = v___x_1305_;
goto v_reusejp_1309_;
}
else
{
lean_object* v_reuseFailAlloc_1311_; 
v_reuseFailAlloc_1311_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1311_, 0, v_key_1301_);
lean_ctor_set(v_reuseFailAlloc_1311_, 1, v_value_1302_);
lean_ctor_set(v_reuseFailAlloc_1311_, 2, v___x_1308_);
v___x_1310_ = v_reuseFailAlloc_1311_;
goto v_reusejp_1309_;
}
v_reusejp_1309_:
{
return v___x_1310_;
}
}
else
{
lean_object* v___x_1313_; 
lean_dec(v_value_1302_);
lean_dec(v_key_1301_);
if (v_isShared_1306_ == 0)
{
lean_ctor_set(v___x_1305_, 1, v_b_1299_);
lean_ctor_set(v___x_1305_, 0, v_a_1298_);
v___x_1313_ = v___x_1305_;
goto v_reusejp_1312_;
}
else
{
lean_object* v_reuseFailAlloc_1314_; 
v_reuseFailAlloc_1314_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1314_, 0, v_a_1298_);
lean_ctor_set(v_reuseFailAlloc_1314_, 1, v_b_1299_);
lean_ctor_set(v_reuseFailAlloc_1314_, 2, v_tail_1303_);
v___x_1313_ = v_reuseFailAlloc_1314_;
goto v_reusejp_1312_;
}
v_reusejp_1312_:
{
return v___x_1313_;
}
}
}
}
else
{
lean_dec(v_b_1299_);
lean_dec_ref(v_a_1298_);
return v_x_1300_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__3_spec__5_spec__26___redArg(lean_object* v_x_1316_, lean_object* v_x_1317_){
_start:
{
if (!lean_is_scalar(v_x_1317_))
{
lean_object* v_key_1318_; lean_object* v_value_1319_; lean_object* v_tail_1320_; lean_object* v___x_1322_; uint8_t v_isShared_1323_; uint8_t v_isSharedCheck_1343_; 
v_key_1318_ = lean_ctor_get(v_x_1317_, 0);
v_value_1319_ = lean_ctor_get(v_x_1317_, 1);
v_tail_1320_ = lean_ctor_get(v_x_1317_, 2);
v_isSharedCheck_1343_ = !lean_is_exclusive(v_x_1317_);
if (v_isSharedCheck_1343_ == 0)
{
v___x_1322_ = v_x_1317_;
v_isShared_1323_ = v_isSharedCheck_1343_;
goto v_resetjp_1321_;
}
else
{
lean_inc(v_tail_1320_);
lean_inc(v_value_1319_);
lean_inc(v_key_1318_);
lean_dec(v_x_1317_);
v___x_1322_ = lean_box(0);
v_isShared_1323_ = v_isSharedCheck_1343_;
goto v_resetjp_1321_;
}
v_resetjp_1321_:
{
lean_object* v___x_1324_; uint64_t v___x_1325_; uint64_t v___x_1326_; uint64_t v___x_1327_; uint64_t v_fold_1328_; uint64_t v___x_1329_; uint64_t v___x_1330_; uint64_t v___x_1331_; size_t v___x_1332_; size_t v___x_1333_; size_t v___x_1334_; size_t v___x_1335_; size_t v___x_1336_; lean_object* v___x_1337_; lean_object* v___x_1339_; 
v___x_1324_ = lean_array_get_size(v_x_1316_);
v___x_1325_ = lean_string_hash(v_key_1318_);
v___x_1326_ = 32ULL;
v___x_1327_ = lean_uint64_shift_right(v___x_1325_, v___x_1326_);
v_fold_1328_ = lean_uint64_xor(v___x_1325_, v___x_1327_);
v___x_1329_ = 16ULL;
v___x_1330_ = lean_uint64_shift_right(v_fold_1328_, v___x_1329_);
v___x_1331_ = lean_uint64_xor(v_fold_1328_, v___x_1330_);
v___x_1332_ = lean_uint64_to_usize(v___x_1331_);
v___x_1333_ = lean_usize_of_nat(v___x_1324_);
v___x_1334_ = ((size_t)1ULL);
v___x_1335_ = lean_usize_sub(v___x_1333_, v___x_1334_);
v___x_1336_ = lean_usize_land(v___x_1332_, v___x_1335_);
v___x_1337_ = lean_array_uget_borrowed(v_x_1316_, v___x_1336_);
lean_inc(v___x_1337_);
if (v_isShared_1323_ == 0)
{
lean_ctor_set(v___x_1322_, 2, v___x_1337_);
v___x_1339_ = v___x_1322_;
goto v_reusejp_1338_;
}
else
{
lean_object* v_reuseFailAlloc_1342_; 
v_reuseFailAlloc_1342_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1342_, 0, v_key_1318_);
lean_ctor_set(v_reuseFailAlloc_1342_, 1, v_value_1319_);
lean_ctor_set(v_reuseFailAlloc_1342_, 2, v___x_1337_);
v___x_1339_ = v_reuseFailAlloc_1342_;
goto v_reusejp_1338_;
}
v_reusejp_1338_:
{
lean_object* v___x_1340_; 
v___x_1340_ = lean_array_uset(v_x_1316_, v___x_1336_, v___x_1339_);
v_x_1316_ = v___x_1340_;
v_x_1317_ = v_tail_1320_;
goto _start;
}
}
}
else
{
return v_x_1316_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__3_spec__5___redArg(lean_object* v_i_1344_, lean_object* v_source_1345_, lean_object* v_target_1346_){
_start:
{
lean_object* v___x_1347_; uint8_t v___x_1348_; 
v___x_1347_ = lean_array_get_size(v_source_1345_);
v___x_1348_ = lean_nat_dec_lt(v_i_1344_, v___x_1347_);
if (v___x_1348_ == 0)
{
lean_dec_ref(v_source_1345_);
lean_dec(v_i_1344_);
return v_target_1346_;
}
else
{
lean_object* v_xs_1349_; lean_object* v_es_1350_; lean_object* v___x_1351_; lean_object* v_source_1352_; lean_object* v_target_1353_; lean_object* v___x_1354_; lean_object* v___x_1355_; 
v_xs_1349_ = lean_ensure_exclusive_array(v_source_1345_);
v_es_1350_ = lean_array_fget_borrowed(v_xs_1349_, v_i_1344_);
v___x_1351_ = lean_box(0);
v_source_1352_ = lean_array_fset_exclusive_no_dec(v_xs_1349_, v_i_1344_, v___x_1351_);
v_target_1353_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__3_spec__5_spec__26___redArg(v_target_1346_, v_es_1350_);
v___x_1354_ = lean_unsigned_to_nat(1u);
v___x_1355_ = lean_nat_add(v_i_1344_, v___x_1354_);
lean_dec(v_i_1344_);
v_i_1344_ = v___x_1355_;
v_source_1345_ = v_source_1352_;
v_target_1346_ = v_target_1353_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__3___redArg(lean_object* v_data_1357_){
_start:
{
lean_object* v___x_1358_; lean_object* v___x_1359_; lean_object* v_nbuckets_1360_; lean_object* v___x_1361_; lean_object* v___x_1362_; lean_object* v___x_1363_; lean_object* v___x_1364_; lean_object* v___x_1365_; 
v___x_1358_ = lean_array_get_size(v_data_1357_);
v___x_1359_ = lean_unsigned_to_nat(2u);
v_nbuckets_1360_ = lean_nat_mul(v___x_1358_, v___x_1359_);
v___x_1361_ = lean_unsigned_to_nat(0u);
v___x_1362_ = lean_box(0);
v___x_1363_ = lean_mk_array(v_nbuckets_1360_, v___x_1362_);
v___x_1364_ = lean_array_propagate_mark(v_data_1357_, v___x_1363_);
v___x_1365_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__3_spec__5___redArg(v___x_1361_, v_data_1357_, v___x_1364_);
return v___x_1365_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1___redArg(lean_object* v_m_1366_, lean_object* v_a_1367_, lean_object* v_b_1368_){
_start:
{
lean_object* v_size_1369_; lean_object* v_buckets_1370_; lean_object* v___x_1372_; uint8_t v_isShared_1373_; uint8_t v_isSharedCheck_1413_; 
v_size_1369_ = lean_ctor_get(v_m_1366_, 0);
v_buckets_1370_ = lean_ctor_get(v_m_1366_, 1);
v_isSharedCheck_1413_ = !lean_is_exclusive(v_m_1366_);
if (v_isSharedCheck_1413_ == 0)
{
v___x_1372_ = v_m_1366_;
v_isShared_1373_ = v_isSharedCheck_1413_;
goto v_resetjp_1371_;
}
else
{
lean_inc(v_buckets_1370_);
lean_inc(v_size_1369_);
lean_dec(v_m_1366_);
v___x_1372_ = lean_box(0);
v_isShared_1373_ = v_isSharedCheck_1413_;
goto v_resetjp_1371_;
}
v_resetjp_1371_:
{
lean_object* v___x_1374_; uint64_t v___x_1375_; uint64_t v___x_1376_; uint64_t v___x_1377_; uint64_t v_fold_1378_; uint64_t v___x_1379_; uint64_t v___x_1380_; uint64_t v___x_1381_; size_t v___x_1382_; size_t v___x_1383_; size_t v___x_1384_; size_t v___x_1385_; size_t v___x_1386_; lean_object* v_bkt_1387_; uint8_t v___x_1388_; 
v___x_1374_ = lean_array_get_size(v_buckets_1370_);
v___x_1375_ = lean_string_hash(v_a_1367_);
v___x_1376_ = 32ULL;
v___x_1377_ = lean_uint64_shift_right(v___x_1375_, v___x_1376_);
v_fold_1378_ = lean_uint64_xor(v___x_1375_, v___x_1377_);
v___x_1379_ = 16ULL;
v___x_1380_ = lean_uint64_shift_right(v_fold_1378_, v___x_1379_);
v___x_1381_ = lean_uint64_xor(v_fold_1378_, v___x_1380_);
v___x_1382_ = lean_uint64_to_usize(v___x_1381_);
v___x_1383_ = lean_usize_of_nat(v___x_1374_);
v___x_1384_ = ((size_t)1ULL);
v___x_1385_ = lean_usize_sub(v___x_1383_, v___x_1384_);
v___x_1386_ = lean_usize_land(v___x_1382_, v___x_1385_);
v_bkt_1387_ = lean_array_uget_borrowed(v_buckets_1370_, v___x_1386_);
v___x_1388_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__2___redArg(v_a_1367_, v_bkt_1387_);
if (v___x_1388_ == 0)
{
lean_object* v___x_1389_; lean_object* v_size_x27_1390_; lean_object* v___x_1391_; lean_object* v_buckets_x27_1392_; lean_object* v___x_1393_; lean_object* v___x_1394_; lean_object* v___x_1395_; lean_object* v___x_1396_; lean_object* v___x_1397_; uint8_t v___x_1398_; 
v___x_1389_ = lean_unsigned_to_nat(1u);
v_size_x27_1390_ = lean_nat_add(v_size_1369_, v___x_1389_);
lean_dec(v_size_1369_);
lean_inc(v_bkt_1387_);
v___x_1391_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1391_, 0, v_a_1367_);
lean_ctor_set(v___x_1391_, 1, v_b_1368_);
lean_ctor_set(v___x_1391_, 2, v_bkt_1387_);
v_buckets_x27_1392_ = lean_array_uset(v_buckets_1370_, v___x_1386_, v___x_1391_);
v___x_1393_ = lean_unsigned_to_nat(4u);
v___x_1394_ = lean_nat_mul(v_size_x27_1390_, v___x_1393_);
v___x_1395_ = lean_unsigned_to_nat(3u);
v___x_1396_ = lean_nat_div(v___x_1394_, v___x_1395_);
lean_dec(v___x_1394_);
v___x_1397_ = lean_array_get_size(v_buckets_x27_1392_);
v___x_1398_ = lean_nat_dec_le(v___x_1396_, v___x_1397_);
lean_dec(v___x_1396_);
if (v___x_1398_ == 0)
{
lean_object* v_val_1399_; lean_object* v___x_1401_; 
v_val_1399_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__3___redArg(v_buckets_x27_1392_);
if (v_isShared_1373_ == 0)
{
lean_ctor_set(v___x_1372_, 1, v_val_1399_);
lean_ctor_set(v___x_1372_, 0, v_size_x27_1390_);
v___x_1401_ = v___x_1372_;
goto v_reusejp_1400_;
}
else
{
lean_object* v_reuseFailAlloc_1402_; 
v_reuseFailAlloc_1402_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1402_, 0, v_size_x27_1390_);
lean_ctor_set(v_reuseFailAlloc_1402_, 1, v_val_1399_);
v___x_1401_ = v_reuseFailAlloc_1402_;
goto v_reusejp_1400_;
}
v_reusejp_1400_:
{
return v___x_1401_;
}
}
else
{
lean_object* v___x_1404_; 
if (v_isShared_1373_ == 0)
{
lean_ctor_set(v___x_1372_, 1, v_buckets_x27_1392_);
lean_ctor_set(v___x_1372_, 0, v_size_x27_1390_);
v___x_1404_ = v___x_1372_;
goto v_reusejp_1403_;
}
else
{
lean_object* v_reuseFailAlloc_1405_; 
v_reuseFailAlloc_1405_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1405_, 0, v_size_x27_1390_);
lean_ctor_set(v_reuseFailAlloc_1405_, 1, v_buckets_x27_1392_);
v___x_1404_ = v_reuseFailAlloc_1405_;
goto v_reusejp_1403_;
}
v_reusejp_1403_:
{
return v___x_1404_;
}
}
}
else
{
lean_object* v___x_1406_; lean_object* v_buckets_x27_1407_; lean_object* v___x_1408_; lean_object* v___x_1409_; lean_object* v___x_1411_; 
lean_inc(v_bkt_1387_);
v___x_1406_ = lean_box(0);
v_buckets_x27_1407_ = lean_array_uset(v_buckets_1370_, v___x_1386_, v___x_1406_);
v___x_1408_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__4___redArg(v_a_1367_, v_b_1368_, v_bkt_1387_);
v___x_1409_ = lean_array_uset(v_buckets_x27_1407_, v___x_1386_, v___x_1408_);
if (v_isShared_1373_ == 0)
{
lean_ctor_set(v___x_1372_, 1, v___x_1409_);
v___x_1411_ = v___x_1372_;
goto v_reusejp_1410_;
}
else
{
lean_object* v_reuseFailAlloc_1412_; 
v_reuseFailAlloc_1412_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1412_, 0, v_size_1369_);
lean_ctor_set(v_reuseFailAlloc_1412_, 1, v___x_1409_);
v___x_1411_ = v_reuseFailAlloc_1412_;
goto v_reusejp_1410_;
}
v_reusejp_1410_:
{
return v___x_1411_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__0_spec__0___redArg(lean_object* v_a_1414_, lean_object* v_fallback_1415_, lean_object* v_x_1416_){
_start:
{
if (!lean_is_scalar(v_x_1416_))
{
lean_object* v_key_1417_; lean_object* v_value_1418_; lean_object* v_tail_1419_; uint8_t v___x_1420_; 
v_key_1417_ = lean_ctor_get(v_x_1416_, 0);
v_value_1418_ = lean_ctor_get(v_x_1416_, 1);
v_tail_1419_ = lean_ctor_get(v_x_1416_, 2);
v___x_1420_ = lean_string_dec_eq(v_key_1417_, v_a_1414_);
if (v___x_1420_ == 0)
{
v_x_1416_ = v_tail_1419_;
goto _start;
}
else
{
lean_inc(v_value_1418_);
return v_value_1418_;
}
}
else
{
lean_inc(v_fallback_1415_);
return v_fallback_1415_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__0_spec__0___redArg___boxed(lean_object* v_a_1422_, lean_object* v_fallback_1423_, lean_object* v_x_1424_){
_start:
{
lean_object* v_res_1425_; 
v_res_1425_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__0_spec__0___redArg(v_a_1422_, v_fallback_1423_, v_x_1424_);
lean_dec(v_x_1424_);
lean_dec(v_fallback_1423_);
lean_dec_ref(v_a_1422_);
return v_res_1425_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__0___redArg(lean_object* v_m_1426_, lean_object* v_a_1427_, lean_object* v_fallback_1428_){
_start:
{
lean_object* v_buckets_1429_; lean_object* v___x_1430_; uint64_t v___x_1431_; uint64_t v___x_1432_; uint64_t v___x_1433_; uint64_t v_fold_1434_; uint64_t v___x_1435_; uint64_t v___x_1436_; uint64_t v___x_1437_; size_t v___x_1438_; size_t v___x_1439_; size_t v___x_1440_; size_t v___x_1441_; size_t v___x_1442_; lean_object* v___x_1443_; lean_object* v___x_1444_; 
v_buckets_1429_ = lean_ctor_get(v_m_1426_, 1);
v___x_1430_ = lean_array_get_size(v_buckets_1429_);
v___x_1431_ = lean_string_hash(v_a_1427_);
v___x_1432_ = 32ULL;
v___x_1433_ = lean_uint64_shift_right(v___x_1431_, v___x_1432_);
v_fold_1434_ = lean_uint64_xor(v___x_1431_, v___x_1433_);
v___x_1435_ = 16ULL;
v___x_1436_ = lean_uint64_shift_right(v_fold_1434_, v___x_1435_);
v___x_1437_ = lean_uint64_xor(v_fold_1434_, v___x_1436_);
v___x_1438_ = lean_uint64_to_usize(v___x_1437_);
v___x_1439_ = lean_usize_of_nat(v___x_1430_);
v___x_1440_ = ((size_t)1ULL);
v___x_1441_ = lean_usize_sub(v___x_1439_, v___x_1440_);
v___x_1442_ = lean_usize_land(v___x_1438_, v___x_1441_);
v___x_1443_ = lean_array_uget_borrowed(v_buckets_1429_, v___x_1442_);
v___x_1444_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__0_spec__0___redArg(v_a_1427_, v_fallback_1428_, v___x_1443_);
return v___x_1444_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__0___redArg___boxed(lean_object* v_m_1445_, lean_object* v_a_1446_, lean_object* v_fallback_1447_){
_start:
{
lean_object* v_res_1448_; 
v_res_1448_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__0___redArg(v_m_1445_, v_a_1446_, v_fallback_1447_);
lean_dec(v_fallback_1447_);
lean_dec_ref(v_a_1446_);
lean_dec_ref(v_m_1445_);
return v_res_1448_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__2(lean_object* v_as_1451_, size_t v_sz_1452_, size_t v_i_1453_, lean_object* v_b_1454_){
_start:
{
uint8_t v___x_1456_; 
v___x_1456_ = lean_usize_dec_lt(v_i_1453_, v_sz_1452_);
if (v___x_1456_ == 0)
{
lean_object* v___x_1457_; 
v___x_1457_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1457_, 0, v_b_1454_);
return v___x_1457_;
}
else
{
lean_object* v_a_1458_; lean_object* v_file_1459_; lean_object* v_pos_1460_; lean_object* v_option_1461_; lean_object* v___x_1462_; lean_object* v___x_1463_; lean_object* v___x_1464_; lean_object* v_fst_1465_; lean_object* v_snd_1466_; lean_object* v___x_1468_; uint8_t v_isShared_1469_; uint8_t v_isSharedCheck_1487_; 
v_a_1458_ = lean_array_uget_borrowed(v_as_1451_, v_i_1453_);
v_file_1459_ = lean_ctor_get(v_a_1458_, 0);
v_pos_1460_ = lean_ctor_get(v_a_1458_, 1);
lean_inc_ref(v_pos_1460_);
v_option_1461_ = lean_ctor_get(v_a_1458_, 2);
v___x_1462_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__2___closed__0));
lean_inc_ref(v_file_1459_);
v___x_1463_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1463_, 0, v_file_1459_);
lean_ctor_set(v___x_1463_, 1, v___x_1462_);
v___x_1464_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__0___redArg(v_b_1454_, v_file_1459_, v___x_1463_);
lean_dec_ref_known(v___x_1463_, 2);
v_fst_1465_ = lean_ctor_get(v___x_1464_, 0);
v_snd_1466_ = lean_ctor_get(v___x_1464_, 1);
v_isSharedCheck_1487_ = !lean_is_exclusive(v___x_1464_);
if (v_isSharedCheck_1487_ == 0)
{
v___x_1468_ = v___x_1464_;
v_isShared_1469_ = v_isSharedCheck_1487_;
goto v_resetjp_1467_;
}
else
{
lean_inc(v_snd_1466_);
lean_inc(v_fst_1465_);
lean_dec(v___x_1464_);
v___x_1468_ = lean_box(0);
v_isShared_1469_ = v_isSharedCheck_1487_;
goto v_resetjp_1467_;
}
v_resetjp_1467_:
{
lean_object* v_line_1470_; lean_object* v___x_1472_; uint8_t v_isShared_1473_; uint8_t v_isSharedCheck_1485_; 
v_line_1470_ = lean_ctor_get(v_pos_1460_, 0);
v_isSharedCheck_1485_ = !lean_is_exclusive(v_pos_1460_);
if (v_isSharedCheck_1485_ == 0)
{
lean_object* v_unused_1486_; 
v_unused_1486_ = lean_ctor_get(v_pos_1460_, 1);
lean_dec(v_unused_1486_);
v___x_1472_ = v_pos_1460_;
v_isShared_1473_ = v_isSharedCheck_1485_;
goto v_resetjp_1471_;
}
else
{
lean_inc(v_line_1470_);
lean_dec(v_pos_1460_);
v___x_1472_ = lean_box(0);
v_isShared_1473_ = v_isSharedCheck_1485_;
goto v_resetjp_1471_;
}
v_resetjp_1471_:
{
lean_object* v___x_1475_; 
lean_inc(v_option_1461_);
if (v_isShared_1469_ == 0)
{
lean_ctor_set(v___x_1468_, 1, v_option_1461_);
lean_ctor_set(v___x_1468_, 0, v_line_1470_);
v___x_1475_ = v___x_1468_;
goto v_reusejp_1474_;
}
else
{
lean_object* v_reuseFailAlloc_1484_; 
v_reuseFailAlloc_1484_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1484_, 0, v_line_1470_);
lean_ctor_set(v_reuseFailAlloc_1484_, 1, v_option_1461_);
v___x_1475_ = v_reuseFailAlloc_1484_;
goto v_reusejp_1474_;
}
v_reusejp_1474_:
{
lean_object* v___x_1476_; lean_object* v___x_1478_; 
v___x_1476_ = lean_array_push(v_snd_1466_, v___x_1475_);
if (v_isShared_1473_ == 0)
{
lean_ctor_set(v___x_1472_, 1, v___x_1476_);
lean_ctor_set(v___x_1472_, 0, v_fst_1465_);
v___x_1478_ = v___x_1472_;
goto v_reusejp_1477_;
}
else
{
lean_object* v_reuseFailAlloc_1483_; 
v_reuseFailAlloc_1483_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1483_, 0, v_fst_1465_);
lean_ctor_set(v_reuseFailAlloc_1483_, 1, v___x_1476_);
v___x_1478_ = v_reuseFailAlloc_1483_;
goto v_reusejp_1477_;
}
v_reusejp_1477_:
{
lean_object* v___x_1479_; size_t v___x_1480_; size_t v___x_1481_; 
lean_inc_ref(v_file_1459_);
v___x_1479_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1___redArg(v_b_1454_, v_file_1459_, v___x_1478_);
v___x_1480_ = ((size_t)1ULL);
v___x_1481_ = lean_usize_add(v_i_1453_, v___x_1480_);
v_i_1453_ = v___x_1481_;
v_b_1454_ = v___x_1479_;
goto _start;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__2___boxed(lean_object* v_as_1488_, lean_object* v_sz_1489_, lean_object* v_i_1490_, lean_object* v_b_1491_, lean_object* v___y_1492_){
_start:
{
size_t v_sz_boxed_1493_; size_t v_i_boxed_1494_; lean_object* v_res_1495_; 
v_sz_boxed_1493_ = lean_unbox_usize(v_sz_1489_);
lean_dec(v_sz_1489_);
v_i_boxed_1494_ = lean_unbox_usize(v_i_1490_);
lean_dec(v_i_1490_);
v_res_1495_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__2(v_as_1488_, v_sz_boxed_1493_, v_i_boxed_1494_, v_b_1491_);
lean_dec_ref(v_as_1488_);
return v_res_1495_;
}
}
static lean_object* _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles___closed__0(void){
_start:
{
lean_object* v___x_1496_; lean_object* v___x_1497_; lean_object* v___x_1498_; 
v___x_1496_ = lean_box(0);
v___x_1497_ = lean_unsigned_to_nat(16u);
v___x_1498_ = lean_mk_array(v___x_1497_, v___x_1496_);
return v___x_1498_;
}
}
static lean_object* _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles___closed__1(void){
_start:
{
lean_object* v___x_1499_; lean_object* v___x_1500_; lean_object* v_byFile_1501_; 
v___x_1499_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles___closed__0, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles___closed__0_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles___closed__0);
v___x_1500_ = lean_unsigned_to_nat(0u);
v_byFile_1501_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_byFile_1501_, 0, v___x_1500_);
lean_ctor_set(v_byFile_1501_, 1, v___x_1499_);
return v_byFile_1501_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles(lean_object* v_records_1502_){
_start:
{
lean_object* v___x_1504_; lean_object* v_byFile_1505_; size_t v_sz_1506_; size_t v___x_1507_; lean_object* v___x_1508_; 
v___x_1504_ = lean_unsigned_to_nat(0u);
v_byFile_1505_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles___closed__1, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles___closed__1_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles___closed__1);
v_sz_1506_ = lean_array_size(v_records_1502_);
v___x_1507_ = ((size_t)0ULL);
v___x_1508_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__2(v_records_1502_, v_sz_1506_, v___x_1507_, v_byFile_1505_);
if (lean_ptr_tag(v___x_1508_) == 0)
{
lean_object* v_a_1509_; lean_object* v___y_1511_; lean_object* v_size_1523_; lean_object* v_buckets_1524_; lean_object* v___x_1525_; lean_object* v___x_1526_; uint8_t v___x_1527_; 
v_a_1509_ = lean_ctor_get(v___x_1508_, 0);
lean_inc(v_a_1509_);
lean_dec_ref_known(v___x_1508_, 1);
v_size_1523_ = lean_ctor_get(v_a_1509_, 0);
lean_inc(v_size_1523_);
v_buckets_1524_ = lean_ctor_get(v_a_1509_, 1);
lean_inc_ref(v_buckets_1524_);
lean_dec(v_a_1509_);
v___x_1525_ = lean_mk_empty_array_with_capacity(v_size_1523_);
lean_dec(v_size_1523_);
v___x_1526_ = lean_array_get_size(v_buckets_1524_);
v___x_1527_ = lean_nat_dec_lt(v___x_1504_, v___x_1526_);
if (v___x_1527_ == 0)
{
lean_dec_ref(v_buckets_1524_);
v___y_1511_ = v___x_1525_;
goto v___jp_1510_;
}
else
{
size_t v___x_1528_; lean_object* v___x_1529_; 
v___x_1528_ = lean_usize_of_nat(v___x_1526_);
v___x_1529_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__20(v_buckets_1524_, v___x_1507_, v___x_1528_, v___x_1525_);
lean_dec_ref(v_buckets_1524_);
v___y_1511_ = v___x_1529_;
goto v___jp_1510_;
}
v___jp_1510_:
{
lean_object* v___x_1512_; size_t v_sz_1513_; lean_object* v___x_1514_; 
v___x_1512_ = lean_box(0);
v_sz_1513_ = lean_array_size(v___y_1511_);
v___x_1514_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__18(v___y_1511_, v_sz_1513_, v___x_1507_, v___x_1512_);
lean_dec_ref(v___y_1511_);
if (lean_ptr_tag(v___x_1514_) == 0)
{
lean_object* v___x_1516_; uint8_t v_isShared_1517_; uint8_t v_isSharedCheck_1521_; 
v_isSharedCheck_1521_ = !lean_is_exclusive(v___x_1514_);
if (v_isSharedCheck_1521_ == 0)
{
lean_object* v_unused_1522_; 
v_unused_1522_ = lean_ctor_get(v___x_1514_, 0);
lean_dec(v_unused_1522_);
v___x_1516_ = v___x_1514_;
v_isShared_1517_ = v_isSharedCheck_1521_;
goto v_resetjp_1515_;
}
else
{
lean_dec(v___x_1514_);
v___x_1516_ = lean_box(0);
v_isShared_1517_ = v_isSharedCheck_1521_;
goto v_resetjp_1515_;
}
v_resetjp_1515_:
{
lean_object* v___x_1519_; 
if (v_isShared_1517_ == 0)
{
lean_ctor_set(v___x_1516_, 0, v___x_1512_);
v___x_1519_ = v___x_1516_;
goto v_reusejp_1518_;
}
else
{
lean_object* v_reuseFailAlloc_1520_; 
v_reuseFailAlloc_1520_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1520_, 0, v___x_1512_);
v___x_1519_ = v_reuseFailAlloc_1520_;
goto v_reusejp_1518_;
}
v_reusejp_1518_:
{
return v___x_1519_;
}
}
}
else
{
return v___x_1514_;
}
}
}
else
{
lean_object* v_a_1530_; lean_object* v___x_1532_; uint8_t v_isShared_1533_; uint8_t v_isSharedCheck_1537_; 
v_a_1530_ = lean_ctor_get(v___x_1508_, 0);
v_isSharedCheck_1537_ = !lean_is_exclusive(v___x_1508_);
if (v_isSharedCheck_1537_ == 0)
{
v___x_1532_ = v___x_1508_;
v_isShared_1533_ = v_isSharedCheck_1537_;
goto v_resetjp_1531_;
}
else
{
lean_inc(v_a_1530_);
lean_dec(v___x_1508_);
v___x_1532_ = lean_box(0);
v_isShared_1533_ = v_isSharedCheck_1537_;
goto v_resetjp_1531_;
}
v_resetjp_1531_:
{
lean_object* v___x_1535_; 
if (v_isShared_1533_ == 0)
{
v___x_1535_ = v___x_1532_;
goto v_reusejp_1534_;
}
else
{
lean_object* v_reuseFailAlloc_1536_; 
v_reuseFailAlloc_1536_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1536_, 0, v_a_1530_);
v___x_1535_ = v_reuseFailAlloc_1536_;
goto v_reusejp_1534_;
}
v_reusejp_1534_:
{
return v___x_1535_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles___boxed(lean_object* v_records_1538_, lean_object* v_a_1539_){
_start:
{
lean_object* v_res_1540_; 
v_res_1540_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles(v_records_1538_);
lean_dec_ref(v_records_1538_);
return v_res_1540_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__0(lean_object* v_00_u03b2_1541_, lean_object* v_m_1542_, lean_object* v_a_1543_, lean_object* v_fallback_1544_){
_start:
{
lean_object* v___x_1545_; 
v___x_1545_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__0___redArg(v_m_1542_, v_a_1543_, v_fallback_1544_);
return v___x_1545_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__0___boxed(lean_object* v_00_u03b2_1546_, lean_object* v_m_1547_, lean_object* v_a_1548_, lean_object* v_fallback_1549_){
_start:
{
lean_object* v_res_1550_; 
v_res_1550_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__0(v_00_u03b2_1546_, v_m_1547_, v_a_1548_, v_fallback_1549_);
lean_dec(v_fallback_1549_);
lean_dec_ref(v_a_1548_);
lean_dec_ref(v_m_1547_);
return v_res_1550_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1(lean_object* v_00_u03b2_1551_, lean_object* v_m_1552_, lean_object* v_a_1553_, lean_object* v_b_1554_){
_start:
{
lean_object* v___x_1555_; 
v___x_1555_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1___redArg(v_m_1552_, v_a_1553_, v_b_1554_);
return v___x_1555_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__3(lean_object* v_00_u03b2_1556_, lean_object* v_m_1557_, lean_object* v_a_1558_, lean_object* v_fallback_1559_){
_start:
{
lean_object* v___x_1560_; 
v___x_1560_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__3___redArg(v_m_1557_, v_a_1558_, v_fallback_1559_);
return v___x_1560_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__3___boxed(lean_object* v_00_u03b2_1561_, lean_object* v_m_1562_, lean_object* v_a_1563_, lean_object* v_fallback_1564_){
_start:
{
lean_object* v_res_1565_; 
v_res_1565_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__3(v_00_u03b2_1561_, v_m_1562_, v_a_1563_, v_fallback_1564_);
lean_dec(v_fallback_1564_);
lean_dec(v_a_1563_);
lean_dec_ref(v_m_1562_);
return v_res_1565_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5(lean_object* v_00_u03b2_1566_, lean_object* v_m_1567_, lean_object* v_a_1568_, lean_object* v_b_1569_){
_start:
{
lean_object* v___x_1570_; 
v___x_1570_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5___redArg(v_m_1567_, v_a_1568_, v_b_1569_);
return v___x_1570_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__8(lean_object* v_a_1571_, lean_object* v___x_1572_, lean_object* v___x_1573_, lean_object* v_inst_1574_, lean_object* v_R_1575_, lean_object* v_a_1576_, lean_object* v_b_1577_){
_start:
{
lean_object* v___x_1578_; 
v___x_1578_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__8___redArg(v_a_1571_, v___x_1572_, v___x_1573_, v_a_1576_, v_b_1577_);
return v___x_1578_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__8___boxed(lean_object* v_a_1579_, lean_object* v___x_1580_, lean_object* v___x_1581_, lean_object* v_inst_1582_, lean_object* v_R_1583_, lean_object* v_a_1584_, lean_object* v_b_1585_){
_start:
{
lean_object* v_res_1586_; 
v_res_1586_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__8(v_a_1579_, v___x_1580_, v___x_1581_, v_inst_1582_, v_R_1583_, v_a_1584_, v_b_1585_);
lean_dec_ref(v___x_1580_);
return v_res_1586_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11(lean_object* v___x_1587_, lean_object* v___x_1588_, lean_object* v_n_1589_, lean_object* v_as_1590_, lean_object* v_lo_1591_, lean_object* v_hi_1592_, lean_object* v_w_1593_, lean_object* v_hlo_1594_, lean_object* v_hhi_1595_){
_start:
{
lean_object* v___x_1596_; 
v___x_1596_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11___redArg(v___x_1587_, v___x_1588_, v_n_1589_, v_as_1590_, v_lo_1591_, v_hi_1592_);
return v___x_1596_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11___boxed(lean_object* v___x_1597_, lean_object* v___x_1598_, lean_object* v_n_1599_, lean_object* v_as_1600_, lean_object* v_lo_1601_, lean_object* v_hi_1602_, lean_object* v_w_1603_, lean_object* v_hlo_1604_, lean_object* v_hhi_1605_){
_start:
{
lean_object* v_res_1606_; 
v_res_1606_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11(v___x_1597_, v___x_1598_, v_n_1599_, v_as_1600_, v_lo_1601_, v_hi_1602_, v_w_1603_, v_hlo_1604_, v_hhi_1605_);
lean_dec(v_hi_1602_);
lean_dec(v_n_1599_);
lean_dec(v___x_1598_);
lean_dec(v___x_1597_);
return v_res_1606_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14(lean_object* v_n_1607_, lean_object* v_as_1608_, lean_object* v_lo_1609_, lean_object* v_hi_1610_, lean_object* v_w_1611_, lean_object* v_hlo_1612_, lean_object* v_hhi_1613_){
_start:
{
lean_object* v___x_1614_; 
v___x_1614_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14___redArg(v_n_1607_, v_as_1608_, v_lo_1609_, v_hi_1610_);
return v___x_1614_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14___boxed(lean_object* v_n_1615_, lean_object* v_as_1616_, lean_object* v_lo_1617_, lean_object* v_hi_1618_, lean_object* v_w_1619_, lean_object* v_hlo_1620_, lean_object* v_hhi_1621_){
_start:
{
lean_object* v_res_1622_; 
v_res_1622_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14(v_n_1615_, v_as_1616_, v_lo_1617_, v_hi_1618_, v_w_1619_, v_hlo_1620_, v_hhi_1621_);
lean_dec(v_hi_1618_);
lean_dec(v_n_1615_);
return v_res_1622_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__0_spec__0(lean_object* v_00_u03b2_1623_, lean_object* v_a_1624_, lean_object* v_fallback_1625_, lean_object* v_x_1626_){
_start:
{
lean_object* v___x_1627_; 
v___x_1627_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__0_spec__0___redArg(v_a_1624_, v_fallback_1625_, v_x_1626_);
return v___x_1627_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1628_, lean_object* v_a_1629_, lean_object* v_fallback_1630_, lean_object* v_x_1631_){
_start:
{
lean_object* v_res_1632_; 
v_res_1632_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__0_spec__0(v_00_u03b2_1628_, v_a_1629_, v_fallback_1630_, v_x_1631_);
lean_dec(v_x_1631_);
lean_dec(v_fallback_1630_);
lean_dec_ref(v_a_1629_);
return v_res_1632_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__2(lean_object* v_00_u03b2_1633_, lean_object* v_a_1634_, lean_object* v_x_1635_){
_start:
{
uint8_t v___x_1636_; 
v___x_1636_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__2___redArg(v_a_1634_, v_x_1635_);
return v___x_1636_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__2___boxed(lean_object* v_00_u03b2_1637_, lean_object* v_a_1638_, lean_object* v_x_1639_){
_start:
{
uint8_t v_res_1640_; lean_object* v_r_1641_; 
v_res_1640_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__2(v_00_u03b2_1637_, v_a_1638_, v_x_1639_);
lean_dec(v_x_1639_);
lean_dec_ref(v_a_1638_);
v_r_1641_ = lean_box(v_res_1640_);
return v_r_1641_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__3(lean_object* v_00_u03b2_1642_, lean_object* v_data_1643_){
_start:
{
lean_object* v___x_1644_; 
v___x_1644_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__3___redArg(v_data_1643_);
return v___x_1644_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__4(lean_object* v_00_u03b2_1645_, lean_object* v_a_1646_, lean_object* v_b_1647_, lean_object* v_x_1648_){
_start:
{
lean_object* v___x_1649_; 
v___x_1649_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__4___redArg(v_a_1646_, v_b_1647_, v_x_1648_);
return v___x_1649_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__3_spec__7(lean_object* v_00_u03b2_1650_, lean_object* v_a_1651_, lean_object* v_fallback_1652_, lean_object* v_x_1653_){
_start:
{
lean_object* v___x_1654_; 
v___x_1654_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__3_spec__7___redArg(v_a_1651_, v_fallback_1652_, v_x_1653_);
return v___x_1654_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__3_spec__7___boxed(lean_object* v_00_u03b2_1655_, lean_object* v_a_1656_, lean_object* v_fallback_1657_, lean_object* v_x_1658_){
_start:
{
lean_object* v_res_1659_; 
v_res_1659_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__3_spec__7(v_00_u03b2_1655_, v_a_1656_, v_fallback_1657_, v_x_1658_);
lean_dec(v_x_1658_);
lean_dec(v_fallback_1657_);
lean_dec(v_a_1656_);
return v_res_1659_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__11(lean_object* v_00_u03b2_1660_, lean_object* v_a_1661_, lean_object* v_x_1662_){
_start:
{
uint8_t v___x_1663_; 
v___x_1663_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__11___redArg(v_a_1661_, v_x_1662_);
return v___x_1663_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__11___boxed(lean_object* v_00_u03b2_1664_, lean_object* v_a_1665_, lean_object* v_x_1666_){
_start:
{
uint8_t v_res_1667_; lean_object* v_r_1668_; 
v_res_1667_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__11(v_00_u03b2_1664_, v_a_1665_, v_x_1666_);
lean_dec(v_x_1666_);
lean_dec(v_a_1665_);
v_r_1668_ = lean_box(v_res_1667_);
return v_r_1668_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__12(lean_object* v_00_u03b2_1669_, lean_object* v_data_1670_){
_start:
{
lean_object* v___x_1671_; 
v___x_1671_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__12___redArg(v_data_1670_);
return v___x_1671_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__13(lean_object* v_00_u03b2_1672_, lean_object* v_a_1673_, lean_object* v_b_1674_, lean_object* v_x_1675_){
_start:
{
lean_object* v___x_1676_; 
v___x_1676_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__13___redArg(v_a_1673_, v_b_1674_, v_x_1675_);
return v___x_1676_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11_spec__20(lean_object* v___x_1677_, lean_object* v___x_1678_, lean_object* v_n_1679_, lean_object* v_lo_1680_, lean_object* v_hi_1681_, lean_object* v_hhi_1682_, lean_object* v_pivot_1683_, lean_object* v_as_1684_, lean_object* v_i_1685_, lean_object* v_k_1686_, lean_object* v_ilo_1687_, lean_object* v_ik_1688_, lean_object* v_w_1689_){
_start:
{
lean_object* v___x_1690_; 
v___x_1690_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11_spec__20___redArg(v___x_1677_, v___x_1678_, v_hi_1681_, v_pivot_1683_, v_as_1684_, v_i_1685_, v_k_1686_);
return v___x_1690_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11_spec__20___boxed(lean_object* v___x_1691_, lean_object* v___x_1692_, lean_object* v_n_1693_, lean_object* v_lo_1694_, lean_object* v_hi_1695_, lean_object* v_hhi_1696_, lean_object* v_pivot_1697_, lean_object* v_as_1698_, lean_object* v_i_1699_, lean_object* v_k_1700_, lean_object* v_ilo_1701_, lean_object* v_ik_1702_, lean_object* v_w_1703_){
_start:
{
lean_object* v_res_1704_; 
v_res_1704_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__11_spec__20(v___x_1691_, v___x_1692_, v_n_1693_, v_lo_1694_, v_hi_1695_, v_hhi_1696_, v_pivot_1697_, v_as_1698_, v_i_1699_, v_k_1700_, v_ilo_1701_, v_ik_1702_, v_w_1703_);
lean_dec(v_hi_1695_);
lean_dec(v_lo_1694_);
lean_dec(v_n_1693_);
lean_dec(v___x_1692_);
lean_dec(v___x_1691_);
return v_res_1704_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14_spec__25(lean_object* v_n_1705_, lean_object* v_lo_1706_, lean_object* v_hi_1707_, lean_object* v_hhi_1708_, lean_object* v_pivot_1709_, lean_object* v_as_1710_, lean_object* v_i_1711_, lean_object* v_k_1712_, lean_object* v_ilo_1713_, lean_object* v_ik_1714_, lean_object* v_w_1715_){
_start:
{
lean_object* v___x_1716_; 
v___x_1716_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14_spec__25___redArg(v_hi_1707_, v_pivot_1709_, v_as_1710_, v_i_1711_, v_k_1712_);
return v___x_1716_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14_spec__25___boxed(lean_object* v_n_1717_, lean_object* v_lo_1718_, lean_object* v_hi_1719_, lean_object* v_hhi_1720_, lean_object* v_pivot_1721_, lean_object* v_as_1722_, lean_object* v_i_1723_, lean_object* v_k_1724_, lean_object* v_ilo_1725_, lean_object* v_ik_1726_, lean_object* v_w_1727_){
_start:
{
lean_object* v_res_1728_; 
v_res_1728_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__14_spec__25(v_n_1717_, v_lo_1718_, v_hi_1719_, v_hhi_1720_, v_pivot_1721_, v_as_1722_, v_i_1723_, v_k_1724_, v_ilo_1725_, v_ik_1726_, v_w_1727_);
lean_dec_ref(v_pivot_1721_);
lean_dec(v_hi_1719_);
lean_dec(v_lo_1718_);
lean_dec(v_n_1717_);
return v_res_1728_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__3_spec__5(lean_object* v_00_u03b2_1729_, lean_object* v_i_1730_, lean_object* v_source_1731_, lean_object* v_target_1732_){
_start:
{
lean_object* v___x_1733_; 
v___x_1733_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__3_spec__5___redArg(v_i_1730_, v_source_1731_, v_target_1732_);
return v___x_1733_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__12_spec__15(lean_object* v_00_u03b2_1734_, lean_object* v_i_1735_, lean_object* v_source_1736_, lean_object* v_target_1737_){
_start:
{
lean_object* v___x_1738_; 
v___x_1738_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__12_spec__15___redArg(v_i_1735_, v_source_1736_, v_target_1737_);
return v___x_1738_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__3_spec__5_spec__26(lean_object* v_00_u03b2_1739_, lean_object* v_x_1740_, lean_object* v_x_1741_){
_start:
{
lean_object* v___x_1742_; 
v___x_1742_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__1_spec__3_spec__5_spec__26___redArg(v_x_1740_, v_x_1741_);
return v___x_1742_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__12_spec__15_spec__33(lean_object* v_00_u03b2_1743_, lean_object* v_x_1744_, lean_object* v_x_1745_){
_start:
{
lean_object* v___x_1746_; 
v___x_1746_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__5_spec__12_spec__15_spec__33___redArg(v_x_1744_, v_x_1745_);
return v___x_1746_;
}
}
LEAN_EXPORT lean_object* l_Lean_findDeclarationRangesCore_x3f___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__1___redArg(lean_object* v_declName_1747_, lean_object* v___y_1748_){
_start:
{
lean_object* v___x_1750_; lean_object* v_env_1751_; lean_object* v___x_1752_; lean_object* v_env_1753_; lean_object* v___x_1754_; lean_object* v_toEnvExtension_1755_; lean_object* v_asyncMode_1756_; uint8_t v___x_1757_; lean_object* v___x_1758_; 
v___x_1750_ = lean_st_ref_get(v___y_1748_);
v_env_1751_ = lean_ctor_get(v___x_1750_, 0);
lean_inc_ref(v_env_1751_);
lean_dec(v___x_1750_);
v___x_1752_ = lean_st_ref_get(v___y_1748_);
v_env_1753_ = lean_ctor_get(v___x_1752_, 0);
lean_inc_ref(v_env_1753_);
lean_dec(v___x_1752_);
v___x_1754_ = l_Lean_declRangeExt;
v_toEnvExtension_1755_ = lean_ctor_get(v___x_1754_, 0);
v_asyncMode_1756_ = lean_ctor_get(v_toEnvExtension_1755_, 2);
v___x_1757_ = 0;
lean_inc(v_declName_1747_);
v___x_1758_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v___x_1754_, v_env_1751_, v_declName_1747_, v_asyncMode_1756_, v___x_1757_);
lean_dec_ref(v_env_1751_);
if (!lean_is_scalar(v___x_1758_))
{
lean_object* v___x_1762_; 
lean_dec_ref(v_env_1753_);
lean_dec(v_declName_1747_);
v___x_1762_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1762_, 0, v___x_1758_);
return v___x_1762_;
}
else
{
uint8_t v___x_1759_; lean_object* v___x_1760_; lean_object* v___x_1761_; 
v___x_1759_ = 1;
v___x_1760_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v___x_1754_, v_env_1753_, v_declName_1747_, v_asyncMode_1756_, v___x_1759_);
lean_dec_ref(v_env_1753_);
v___x_1761_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1761_, 0, v___x_1760_);
return v___x_1761_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_findDeclarationRangesCore_x3f___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__1___redArg___boxed(lean_object* v_declName_1763_, lean_object* v___y_1764_, lean_object* v___y_1765_){
_start:
{
lean_object* v_res_1766_; 
v_res_1766_ = l_Lean_findDeclarationRangesCore_x3f___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__1___redArg(v_declName_1763_, v___y_1764_);
lean_dec(v___y_1764_);
return v_res_1766_;
}
}
LEAN_EXPORT lean_object* l_Lean_isRec___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__0___redArg(lean_object* v_declName_1767_, lean_object* v___y_1768_){
_start:
{
lean_object* v___x_1770_; lean_object* v_env_1771_; uint8_t v___x_1772_; lean_object* v___x_1773_; lean_object* v___x_1774_; 
v___x_1770_ = lean_st_ref_get(v___y_1768_);
v_env_1771_ = lean_ctor_get(v___x_1770_, 0);
lean_inc_ref(v_env_1771_);
lean_dec(v___x_1770_);
v___x_1772_ = l_Lean_isRecCore(v_env_1771_, v_declName_1767_);
lean_dec_ref(v_env_1771_);
v___x_1773_ = lean_box(v___x_1772_);
v___x_1774_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1774_, 0, v___x_1773_);
return v___x_1774_;
}
}
LEAN_EXPORT lean_object* l_Lean_isRec___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_declName_1775_, lean_object* v___y_1776_, lean_object* v___y_1777_){
_start:
{
lean_object* v_res_1778_; 
v_res_1778_ = l_Lean_isRec___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__0___redArg(v_declName_1775_, v___y_1776_);
lean_dec(v___y_1776_);
lean_dec(v_declName_1775_);
return v_res_1778_;
}
}
LEAN_EXPORT lean_object* l_Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0(lean_object* v_declName_1779_, lean_object* v___y_1780_, lean_object* v___y_1781_){
_start:
{
lean_object* v_ranges_1784_; lean_object* v___x_1790_; lean_object* v_env_1791_; lean_object* v___x_1792_; lean_object* v_a_1793_; uint8_t v___x_1798_; 
v___x_1790_ = lean_st_ref_get(v___y_1781_);
v_env_1791_ = lean_ctor_get(v___x_1790_, 0);
lean_inc_ref(v_env_1791_);
lean_dec(v___x_1790_);
v___x_1792_ = l_Lean_isRec___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__0___redArg(v_declName_1779_, v___y_1781_);
v_a_1793_ = lean_ctor_get(v___x_1792_, 0);
lean_inc(v_a_1793_);
lean_dec_ref(v___x_1792_);
lean_inc(v_declName_1779_);
v___x_1798_ = l_Lean_isAuxRecursor(v_env_1791_, v_declName_1779_);
if (v___x_1798_ == 0)
{
uint8_t v___x_1799_; 
lean_inc(v_declName_1779_);
v___x_1799_ = l_Lean_isNoConfusion(v_env_1791_, v_declName_1779_);
lean_dec_ref(v_env_1791_);
if (v___x_1799_ == 0)
{
uint8_t v___x_1800_; 
v___x_1800_ = lean_unbox(v_a_1793_);
lean_dec(v_a_1793_);
if (v___x_1800_ == 0)
{
lean_object* v___x_1801_; lean_object* v_a_1802_; 
lean_inc(v_declName_1779_);
v___x_1801_ = l_Lean_findDeclarationRangesCore_x3f___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__1___redArg(v_declName_1779_, v___y_1781_);
v_a_1802_ = lean_ctor_get(v___x_1801_, 0);
lean_inc(v_a_1802_);
lean_dec_ref(v___x_1801_);
v_ranges_1784_ = v_a_1802_;
goto v___jp_1783_;
}
else
{
goto v___jp_1794_;
}
}
else
{
lean_dec(v_a_1793_);
goto v___jp_1794_;
}
}
else
{
lean_dec(v_a_1793_);
lean_dec_ref(v_env_1791_);
goto v___jp_1794_;
}
v___jp_1783_:
{
if (!lean_is_scalar(v_ranges_1784_))
{
lean_object* v___x_1789_; 
lean_dec(v_declName_1779_);
v___x_1789_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1789_, 0, v_ranges_1784_);
return v___x_1789_;
}
else
{
lean_object* v___x_1785_; lean_object* v___x_1786_; lean_object* v___x_1787_; lean_object* v___x_1788_; 
v___x_1785_ = l_Lean_builtinDeclRanges;
v___x_1786_ = lean_st_ref_get(v___x_1785_);
v___x_1787_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___x_1786_, v_declName_1779_);
lean_dec(v_declName_1779_);
lean_dec(v___x_1786_);
v___x_1788_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1788_, 0, v___x_1787_);
return v___x_1788_;
}
}
v___jp_1794_:
{
lean_object* v___x_1795_; lean_object* v___x_1796_; lean_object* v_a_1797_; 
v___x_1795_ = l_Lean_Name_getPrefix(v_declName_1779_);
v___x_1796_ = l_Lean_findDeclarationRangesCore_x3f___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__1___redArg(v___x_1795_, v___y_1781_);
v_a_1797_ = lean_ctor_get(v___x_1796_, 0);
lean_inc(v_a_1797_);
lean_dec_ref(v___x_1796_);
v_ranges_1784_ = v_a_1797_;
goto v___jp_1783_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0___boxed(lean_object* v_declName_1803_, lean_object* v___y_1804_, lean_object* v___y_1805_, lean_object* v___y_1806_){
_start:
{
lean_object* v_res_1807_; 
v_res_1807_ = l_Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0(v_declName_1803_, v___y_1804_, v___y_1805_);
lean_dec(v___y_1805_);
lean_dec_ref(v___y_1804_);
return v_res_1807_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f(lean_object* v_failMod_1808_, lean_object* v_site_1809_, lean_object* v_a_1810_, lean_object* v_a_1811_){
_start:
{
if (lean_ptr_tag(v_site_1809_) == 0)
{
lean_object* v_name_1813_; lean_object* v___x_1814_; 
v_name_1813_ = lean_ctor_get(v_site_1809_, 0);
lean_inc(v_name_1813_);
lean_dec_ref_known(v_site_1809_, 1);
v___x_1814_ = l_Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0(v_name_1813_, v_a_1810_, v_a_1811_);
if (lean_ptr_tag(v___x_1814_) == 0)
{
lean_object* v_a_1815_; lean_object* v___x_1817_; uint8_t v_isShared_1818_; uint8_t v_isSharedCheck_1836_; 
v_a_1815_ = lean_ctor_get(v___x_1814_, 0);
v_isSharedCheck_1836_ = !lean_is_exclusive(v___x_1814_);
if (v_isSharedCheck_1836_ == 0)
{
v___x_1817_ = v___x_1814_;
v_isShared_1818_ = v_isSharedCheck_1836_;
goto v_resetjp_1816_;
}
else
{
lean_inc(v_a_1815_);
lean_dec(v___x_1814_);
v___x_1817_ = lean_box(0);
v_isShared_1818_ = v_isSharedCheck_1836_;
goto v_resetjp_1816_;
}
v_resetjp_1816_:
{
if (!lean_is_scalar(v_a_1815_))
{
lean_object* v_val_1823_; lean_object* v___x_1825_; uint8_t v_isShared_1826_; uint8_t v_isSharedCheck_1835_; 
v_val_1823_ = lean_ctor_get(v_a_1815_, 0);
v_isSharedCheck_1835_ = !lean_is_exclusive(v_a_1815_);
if (v_isSharedCheck_1835_ == 0)
{
v___x_1825_ = v_a_1815_;
v_isShared_1826_ = v_isSharedCheck_1835_;
goto v_resetjp_1824_;
}
else
{
lean_inc(v_val_1823_);
lean_dec(v_a_1815_);
v___x_1825_ = lean_box(0);
v_isShared_1826_ = v_isSharedCheck_1835_;
goto v_resetjp_1824_;
}
v_resetjp_1824_:
{
lean_object* v_range_1827_; lean_object* v_pos_1828_; lean_object* v___x_1830_; 
v_range_1827_ = lean_ctor_get(v_val_1823_, 0);
lean_inc_ref(v_range_1827_);
lean_dec(v_val_1823_);
v_pos_1828_ = lean_ctor_get(v_range_1827_, 0);
lean_inc_ref(v_pos_1828_);
lean_dec_ref(v_range_1827_);
if (v_isShared_1826_ == 0)
{
lean_ctor_set(v___x_1825_, 0, v_pos_1828_);
v___x_1830_ = v___x_1825_;
goto v_reusejp_1829_;
}
else
{
lean_object* v_reuseFailAlloc_1834_; 
v_reuseFailAlloc_1834_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1834_, 0, v_pos_1828_);
v___x_1830_ = v_reuseFailAlloc_1834_;
goto v_reusejp_1829_;
}
v_reusejp_1829_:
{
lean_object* v___x_1832_; 
if (v_isShared_1818_ == 0)
{
lean_ctor_set(v___x_1817_, 0, v___x_1830_);
v___x_1832_ = v___x_1817_;
goto v_reusejp_1831_;
}
else
{
lean_object* v_reuseFailAlloc_1833_; 
v_reuseFailAlloc_1833_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1833_, 0, v___x_1830_);
v___x_1832_ = v_reuseFailAlloc_1833_;
goto v_reusejp_1831_;
}
v_reusejp_1831_:
{
return v___x_1832_;
}
}
}
}
else
{
lean_object* v___x_1819_; lean_object* v___x_1821_; 
v___x_1819_ = lean_box(0);
if (v_isShared_1818_ == 0)
{
lean_ctor_set(v___x_1817_, 0, v___x_1819_);
v___x_1821_ = v___x_1817_;
goto v_reusejp_1820_;
}
else
{
lean_object* v_reuseFailAlloc_1822_; 
v_reuseFailAlloc_1822_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1822_, 0, v___x_1819_);
v___x_1821_ = v_reuseFailAlloc_1822_;
goto v_reusejp_1820_;
}
v_reusejp_1820_:
{
return v___x_1821_;
}
}
}
}
else
{
lean_object* v_a_1837_; lean_object* v___x_1839_; uint8_t v_isShared_1840_; uint8_t v_isSharedCheck_1844_; 
v_a_1837_ = lean_ctor_get(v___x_1814_, 0);
v_isSharedCheck_1844_ = !lean_is_exclusive(v___x_1814_);
if (v_isSharedCheck_1844_ == 0)
{
v___x_1839_ = v___x_1814_;
v_isShared_1840_ = v_isSharedCheck_1844_;
goto v_resetjp_1838_;
}
else
{
lean_inc(v_a_1837_);
lean_dec(v___x_1814_);
v___x_1839_ = lean_box(0);
v_isShared_1840_ = v_isSharedCheck_1844_;
goto v_resetjp_1838_;
}
v_resetjp_1838_:
{
lean_object* v___x_1842_; 
if (v_isShared_1840_ == 0)
{
v___x_1842_ = v___x_1839_;
goto v_reusejp_1841_;
}
else
{
lean_object* v_reuseFailAlloc_1843_; 
v_reuseFailAlloc_1843_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1843_, 0, v_a_1837_);
v___x_1842_ = v_reuseFailAlloc_1843_;
goto v_reusejp_1841_;
}
v_reusejp_1841_:
{
return v___x_1842_;
}
}
}
}
else
{
lean_object* v_n_1845_; lean_object* v___x_1847_; uint8_t v_isShared_1848_; uint8_t v_isSharedCheck_1876_; 
v_n_1845_ = lean_ctor_get(v_site_1809_, 0);
v_isSharedCheck_1876_ = !lean_is_exclusive(v_site_1809_);
if (v_isSharedCheck_1876_ == 0)
{
v___x_1847_ = v_site_1809_;
v_isShared_1848_ = v_isSharedCheck_1876_;
goto v_resetjp_1846_;
}
else
{
lean_inc(v_n_1845_);
lean_dec(v_site_1809_);
v___x_1847_ = lean_box(0);
v_isShared_1848_ = v_isSharedCheck_1876_;
goto v_resetjp_1846_;
}
v_resetjp_1846_:
{
lean_object* v___x_1849_; lean_object* v_env_1850_; lean_object* v___x_1851_; 
v___x_1849_ = lean_st_ref_get(v_a_1811_);
v_env_1850_ = lean_ctor_get(v___x_1849_, 0);
lean_inc_ref(v_env_1850_);
lean_dec(v___x_1849_);
v___x_1851_ = l_Lean_getVersoModuleDoc_x3f(v_env_1850_, v_failMod_1808_);
lean_dec_ref(v_env_1850_);
if (lean_obj_tag(v___x_1851_) == 1)
{
lean_object* v_val_1852_; lean_object* v___x_1854_; uint8_t v_isShared_1855_; uint8_t v_isSharedCheck_1871_; 
v_val_1852_ = lean_ctor_get(v___x_1851_, 0);
v_isSharedCheck_1871_ = !lean_is_exclusive(v___x_1851_);
if (v_isSharedCheck_1871_ == 0)
{
v___x_1854_ = v___x_1851_;
v_isShared_1855_ = v_isSharedCheck_1871_;
goto v_resetjp_1853_;
}
else
{
lean_inc(v_val_1852_);
lean_dec(v___x_1851_);
v___x_1854_ = lean_box(0);
v_isShared_1855_ = v_isSharedCheck_1871_;
goto v_resetjp_1853_;
}
v_resetjp_1853_:
{
lean_object* v___x_1856_; uint8_t v___x_1857_; 
v___x_1856_ = lean_array_get_size(v_val_1852_);
v___x_1857_ = lean_nat_dec_lt(v_n_1845_, v___x_1856_);
if (v___x_1857_ == 0)
{
lean_object* v___x_1858_; lean_object* v___x_1860_; 
lean_del_object(v___x_1854_);
lean_dec(v_val_1852_);
lean_dec(v_n_1845_);
v___x_1858_ = lean_box(0);
if (v_isShared_1848_ == 0)
{
lean_ctor_set_tag(v___x_1847_, 0);
lean_ctor_set(v___x_1847_, 0, v___x_1858_);
v___x_1860_ = v___x_1847_;
goto v_reusejp_1859_;
}
else
{
lean_object* v_reuseFailAlloc_1861_; 
v_reuseFailAlloc_1861_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1861_, 0, v___x_1858_);
v___x_1860_ = v_reuseFailAlloc_1861_;
goto v_reusejp_1859_;
}
v_reusejp_1859_:
{
return v___x_1860_;
}
}
else
{
lean_object* v___x_1862_; lean_object* v_declarationRange_1863_; lean_object* v_pos_1864_; lean_object* v___x_1866_; 
v___x_1862_ = lean_array_fget(v_val_1852_, v_n_1845_);
lean_dec(v_n_1845_);
lean_dec(v_val_1852_);
v_declarationRange_1863_ = lean_ctor_get(v___x_1862_, 2);
lean_inc_ref(v_declarationRange_1863_);
lean_dec(v___x_1862_);
v_pos_1864_ = lean_ctor_get(v_declarationRange_1863_, 0);
lean_inc_ref(v_pos_1864_);
lean_dec_ref(v_declarationRange_1863_);
if (v_isShared_1855_ == 0)
{
lean_ctor_set(v___x_1854_, 0, v_pos_1864_);
v___x_1866_ = v___x_1854_;
goto v_reusejp_1865_;
}
else
{
lean_object* v_reuseFailAlloc_1870_; 
v_reuseFailAlloc_1870_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1870_, 0, v_pos_1864_);
v___x_1866_ = v_reuseFailAlloc_1870_;
goto v_reusejp_1865_;
}
v_reusejp_1865_:
{
lean_object* v___x_1868_; 
if (v_isShared_1848_ == 0)
{
lean_ctor_set_tag(v___x_1847_, 0);
lean_ctor_set(v___x_1847_, 0, v___x_1866_);
v___x_1868_ = v___x_1847_;
goto v_reusejp_1867_;
}
else
{
lean_object* v_reuseFailAlloc_1869_; 
v_reuseFailAlloc_1869_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1869_, 0, v___x_1866_);
v___x_1868_ = v_reuseFailAlloc_1869_;
goto v_reusejp_1867_;
}
v_reusejp_1867_:
{
return v___x_1868_;
}
}
}
}
}
else
{
lean_object* v___x_1872_; lean_object* v___x_1874_; 
lean_dec(v___x_1851_);
lean_dec(v_n_1845_);
v___x_1872_ = lean_box(0);
if (v_isShared_1848_ == 0)
{
lean_ctor_set_tag(v___x_1847_, 0);
lean_ctor_set(v___x_1847_, 0, v___x_1872_);
v___x_1874_ = v___x_1847_;
goto v_reusejp_1873_;
}
else
{
lean_object* v_reuseFailAlloc_1875_; 
v_reuseFailAlloc_1875_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1875_, 0, v___x_1872_);
v___x_1874_ = v_reuseFailAlloc_1875_;
goto v_reusejp_1873_;
}
v_reusejp_1873_:
{
return v___x_1874_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f___boxed(lean_object* v_failMod_1877_, lean_object* v_site_1878_, lean_object* v_a_1879_, lean_object* v_a_1880_, lean_object* v_a_1881_){
_start:
{
lean_object* v_res_1882_; 
v_res_1882_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f(v_failMod_1877_, v_site_1878_, v_a_1879_, v_a_1880_);
lean_dec(v_a_1880_);
lean_dec_ref(v_a_1879_);
lean_dec(v_failMod_1877_);
return v_res_1882_;
}
}
LEAN_EXPORT lean_object* l_Lean_isRec___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__0(lean_object* v_declName_1883_, lean_object* v___y_1884_, lean_object* v___y_1885_){
_start:
{
lean_object* v___x_1887_; 
v___x_1887_ = l_Lean_isRec___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__0___redArg(v_declName_1883_, v___y_1885_);
return v___x_1887_;
}
}
LEAN_EXPORT lean_object* l_Lean_isRec___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__0___boxed(lean_object* v_declName_1888_, lean_object* v___y_1889_, lean_object* v___y_1890_, lean_object* v___y_1891_){
_start:
{
lean_object* v_res_1892_; 
v_res_1892_ = l_Lean_isRec___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__0(v_declName_1888_, v___y_1889_, v___y_1890_);
lean_dec(v___y_1890_);
lean_dec_ref(v___y_1889_);
lean_dec(v_declName_1888_);
return v_res_1892_;
}
}
LEAN_EXPORT lean_object* l_Lean_findDeclarationRangesCore_x3f___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__1(lean_object* v_declName_1893_, lean_object* v___y_1894_, lean_object* v___y_1895_){
_start:
{
lean_object* v___x_1897_; 
v___x_1897_ = l_Lean_findDeclarationRangesCore_x3f___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__1___redArg(v_declName_1893_, v___y_1895_);
return v___x_1897_;
}
}
LEAN_EXPORT lean_object* l_Lean_findDeclarationRangesCore_x3f___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__1___boxed(lean_object* v_declName_1898_, lean_object* v___y_1899_, lean_object* v___y_1900_, lean_object* v___y_1901_){
_start:
{
lean_object* v_res_1902_; 
v_res_1902_ = l_Lean_findDeclarationRangesCore_x3f___at___00Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0_spec__1(v_declName_1898_, v___y_1899_, v___y_1900_);
lean_dec(v___y_1900_);
lean_dec_ref(v___y_1899_);
return v_res_1902_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_describeSite(lean_object* v_x_1906_){
_start:
{
if (lean_ptr_tag(v_x_1906_) == 0)
{
lean_object* v_name_1907_; lean_object* v___x_1908_; uint8_t v___x_1909_; lean_object* v___x_1910_; lean_object* v___x_1911_; lean_object* v___x_1912_; lean_object* v___x_1913_; 
v_name_1907_ = lean_ctor_get(v_x_1906_, 0);
lean_inc(v_name_1907_);
lean_dec_ref_known(v_x_1906_, 1);
v___x_1908_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_describeSite___closed__0));
v___x_1909_ = 1;
v___x_1910_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1907_, v___x_1909_);
v___x_1911_ = lean_string_append(v___x_1908_, v___x_1910_);
lean_dec_ref(v___x_1910_);
v___x_1912_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_describeSite___closed__1));
v___x_1913_ = lean_string_append(v___x_1911_, v___x_1912_);
return v___x_1913_;
}
else
{
lean_object* v_n_1914_; lean_object* v___x_1915_; lean_object* v___x_1916_; lean_object* v___x_1917_; lean_object* v___x_1918_; lean_object* v___x_1919_; 
v_n_1914_ = lean_ctor_get(v_x_1906_, 0);
lean_inc(v_n_1914_);
lean_dec_ref_known(v_x_1906_, 1);
v___x_1915_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_describeSite___closed__2));
v___x_1916_ = lean_unsigned_to_nat(1u);
v___x_1917_ = lean_nat_add(v_n_1914_, v___x_1916_);
lean_dec(v_n_1914_);
v___x_1918_ = l_Nat_reprFast(v___x_1917_);
lean_dec(v___x_1917_);
v___x_1919_ = lean_string_append(v___x_1915_, v___x_1918_);
lean_dec_ref(v___x_1918_);
return v___x_1919_;
}
}
}
static lean_object* _init_l_Lean_Options_toLinterOptions___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_1920_; lean_object* v___x_1921_; 
v___x_1920_ = l_Lean_Linter_instInhabitedLinterSetsState_default;
v___x_1921_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_1920_);
return v___x_1921_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__0___redArg(lean_object* v_o_1922_, lean_object* v___y_1923_){
_start:
{
lean_object* v___x_1925_; lean_object* v_env_1926_; lean_object* v___x_1927_; lean_object* v_toEnvExtension_1928_; lean_object* v_asyncMode_1929_; lean_object* v___x_1930_; uint8_t v___x_1931_; lean_object* v___x_1932_; lean_object* v___x_1933_; lean_object* v_state_1934_; lean_object* v_merged_1935_; lean_object* v___x_1937_; uint8_t v_isShared_1938_; uint8_t v_isSharedCheck_1943_; 
v___x_1925_ = lean_st_ref_get(v___y_1923_);
v_env_1926_ = lean_ctor_get(v___x_1925_, 0);
lean_inc_ref(v_env_1926_);
lean_dec(v___x_1925_);
v___x_1927_ = l_Lean_Linter_linterSetsExt;
v_toEnvExtension_1928_ = lean_ctor_get(v___x_1927_, 0);
v_asyncMode_1929_ = lean_ctor_get(v_toEnvExtension_1928_, 2);
v___x_1930_ = lean_box(0);
v___x_1931_ = 0;
v___x_1932_ = lean_obj_once(&l_Lean_Options_toLinterOptions___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__0___redArg___closed__0, &l_Lean_Options_toLinterOptions___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__0___redArg___closed__0_once, _init_l_Lean_Options_toLinterOptions___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__0___redArg___closed__0);
v___x_1933_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1932_, v_toEnvExtension_1928_, v_env_1926_, v_asyncMode_1929_, v___x_1930_, v___x_1931_);
lean_dec_ref(v_env_1926_);
v_state_1934_ = lean_ctor_get(v___x_1933_, 1);
lean_inc(v_state_1934_);
lean_dec(v___x_1933_);
v_merged_1935_ = lean_ctor_get(v_state_1934_, 0);
v_isSharedCheck_1943_ = !lean_is_exclusive(v_state_1934_);
if (v_isSharedCheck_1943_ == 0)
{
lean_object* v_unused_1944_; 
v_unused_1944_ = lean_ctor_get(v_state_1934_, 1);
lean_dec(v_unused_1944_);
v___x_1937_ = v_state_1934_;
v_isShared_1938_ = v_isSharedCheck_1943_;
goto v_resetjp_1936_;
}
else
{
lean_inc(v_merged_1935_);
lean_dec(v_state_1934_);
v___x_1937_ = lean_box(0);
v_isShared_1938_ = v_isSharedCheck_1943_;
goto v_resetjp_1936_;
}
v_resetjp_1936_:
{
lean_object* v___x_1940_; 
if (v_isShared_1938_ == 0)
{
lean_ctor_set(v___x_1937_, 1, v_merged_1935_);
lean_ctor_set(v___x_1937_, 0, v_o_1922_);
v___x_1940_ = v___x_1937_;
goto v_reusejp_1939_;
}
else
{
lean_object* v_reuseFailAlloc_1942_; 
v_reuseFailAlloc_1942_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1942_, 0, v_o_1922_);
lean_ctor_set(v_reuseFailAlloc_1942_, 1, v_merged_1935_);
v___x_1940_ = v_reuseFailAlloc_1942_;
goto v_reusejp_1939_;
}
v_reusejp_1939_:
{
lean_object* v___x_1941_; 
v___x_1941_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1941_, 0, v___x_1940_);
return v___x_1941_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__0___redArg___boxed(lean_object* v_o_1945_, lean_object* v___y_1946_, lean_object* v___y_1947_){
_start:
{
lean_object* v_res_1948_; 
v_res_1948_ = l_Lean_Options_toLinterOptions___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__0___redArg(v_o_1945_, v___y_1946_);
lean_dec(v___y_1946_);
return v_res_1948_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__0(lean_object* v_o_1949_, lean_object* v___y_1950_, lean_object* v___y_1951_){
_start:
{
lean_object* v___x_1953_; 
v___x_1953_ = l_Lean_Options_toLinterOptions___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__0___redArg(v_o_1949_, v___y_1951_);
return v___x_1953_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__0___boxed(lean_object* v_o_1954_, lean_object* v___y_1955_, lean_object* v___y_1956_, lean_object* v___y_1957_){
_start:
{
lean_object* v_res_1958_; 
v_res_1958_ = l_Lean_Options_toLinterOptions___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__0(v_o_1954_, v___y_1955_, v___y_1956_);
lean_dec(v___y_1956_);
lean_dec_ref(v___y_1955_);
return v_res_1958_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__2(lean_object* v_opts_1959_, lean_object* v_opt_1960_){
_start:
{
lean_object* v_name_1961_; lean_object* v_defValue_1962_; lean_object* v_map_1963_; lean_object* v___x_1964_; 
v_name_1961_ = lean_ctor_get(v_opt_1960_, 0);
v_defValue_1962_ = lean_ctor_get(v_opt_1960_, 1);
v_map_1963_ = lean_ctor_get(v_opts_1959_, 0);
v___x_1964_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1963_, v_name_1961_);
if (!lean_is_scalar(v___x_1964_))
{
lean_object* v_val_1965_; 
v_val_1965_ = lean_ctor_get(v___x_1964_, 0);
lean_inc(v_val_1965_);
lean_dec_ref_known(v___x_1964_, 1);
if (lean_obj_tag(v_val_1965_) == 3)
{
lean_object* v_v_1966_; 
v_v_1966_ = lean_ctor_get(v_val_1965_, 0);
lean_inc(v_v_1966_);
lean_dec_ref_known(v_val_1965_, 1);
return v_v_1966_;
}
else
{
lean_dec(v_val_1965_);
lean_inc(v_defValue_1962_);
return v_defValue_1962_;
}
}
else
{
lean_inc(v_defValue_1962_);
return v_defValue_1962_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__2___boxed(lean_object* v_opts_1967_, lean_object* v_opt_1968_){
_start:
{
lean_object* v_res_1969_; 
v_res_1969_ = l_Lean_Option_get___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__2(v_opts_1967_, v_opt_1968_);
lean_dec_ref(v_opt_1968_);
lean_dec_ref(v_opts_1967_);
return v_res_1969_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___lam__0(lean_object* v_c_1970_, lean_object* v___y_1971_, lean_object* v___y_1972_){
_start:
{
lean_object* v_options_1974_; lean_object* v___x_1975_; lean_object* v_a_1976_; lean_object* v___x_1978_; uint8_t v_isShared_1979_; uint8_t v_isSharedCheck_1986_; 
v_options_1974_ = lean_ctor_get(v_c_1970_, 6);
lean_inc_ref(v_options_1974_);
lean_dec_ref(v_c_1970_);
v___x_1975_ = l_Lean_Options_toLinterOptions___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__0___redArg(v_options_1974_, v___y_1972_);
v_a_1976_ = lean_ctor_get(v___x_1975_, 0);
v_isSharedCheck_1986_ = !lean_is_exclusive(v___x_1975_);
if (v_isSharedCheck_1986_ == 0)
{
v___x_1978_ = v___x_1975_;
v_isShared_1979_ = v_isSharedCheck_1986_;
goto v_resetjp_1977_;
}
else
{
lean_inc(v_a_1976_);
lean_dec(v___x_1975_);
v___x_1978_ = lean_box(0);
v_isShared_1979_ = v_isSharedCheck_1986_;
goto v_resetjp_1977_;
}
v_resetjp_1977_:
{
lean_object* v___x_1980_; uint8_t v___x_1981_; lean_object* v___x_1982_; lean_object* v___x_1984_; 
v___x_1980_ = l_Lean_linter_doc_deferred;
v___x_1981_ = l_Lean_Linter_getLinterValue(v___x_1980_, v_a_1976_);
lean_dec(v_a_1976_);
v___x_1982_ = lean_box(v___x_1981_);
if (v_isShared_1979_ == 0)
{
lean_ctor_set(v___x_1978_, 0, v___x_1982_);
v___x_1984_ = v___x_1978_;
goto v_reusejp_1983_;
}
else
{
lean_object* v_reuseFailAlloc_1985_; 
v_reuseFailAlloc_1985_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1985_, 0, v___x_1982_);
v___x_1984_ = v_reuseFailAlloc_1985_;
goto v_reusejp_1983_;
}
v_reusejp_1983_:
{
return v___x_1984_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___lam__0___boxed(lean_object* v_c_1987_, lean_object* v___y_1988_, lean_object* v___y_1989_, lean_object* v___y_1990_){
_start:
{
lean_object* v_res_1991_; 
v_res_1991_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___lam__0(v_c_1987_, v___y_1988_, v___y_1989_);
lean_dec(v___y_1989_);
lean_dec_ref(v___y_1988_);
return v_res_1991_;
}
}
LEAN_EXPORT uint8_t l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___lam__1(lean_object* v_pkgRoot_1992_, lean_object* v_docCheckedModules_1993_, uint8_t v___y_1994_, lean_object* v_m_1995_){
_start:
{
uint8_t v___x_1996_; 
v___x_1996_ = l_Lean_Name_isPrefixOf(v_pkgRoot_1992_, v_m_1995_);
if (v___x_1996_ == 0)
{
return v___x_1996_;
}
else
{
uint8_t v___x_1997_; 
v___x_1997_ = l_Lean_NameSet_contains(v_docCheckedModules_1993_, v_m_1995_);
if (v___x_1997_ == 0)
{
return v___y_1994_;
}
else
{
uint8_t v___x_1998_; 
v___x_1998_ = 0;
return v___x_1998_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___lam__1___boxed(lean_object* v_pkgRoot_1999_, lean_object* v_docCheckedModules_2000_, lean_object* v___y_2001_, lean_object* v_m_2002_){
_start:
{
uint8_t v___y_6779__boxed_2003_; uint8_t v_res_2004_; lean_object* v_r_2005_; 
v___y_6779__boxed_2003_ = lean_unbox(v___y_2001_);
v_res_2004_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___lam__1(v_pkgRoot_1999_, v_docCheckedModules_2000_, v___y_6779__boxed_2003_, v_m_2002_);
lean_dec(v_m_2002_);
lean_dec(v_docCheckedModules_2000_);
lean_dec(v_pkgRoot_1999_);
v_r_2005_ = lean_box(v_res_2004_);
return v_r_2005_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4(uint8_t v___x_2013_, lean_object* v_sp_2014_, lean_object* v_as_2015_, size_t v_sz_2016_, size_t v_i_2017_, lean_object* v_b_2018_, lean_object* v___y_2019_, lean_object* v___y_2020_){
_start:
{
lean_object* v_a_2023_; uint8_t v_unlocated_2027_; 
v_unlocated_2027_ = lean_usize_dec_lt(v_i_2017_, v_sz_2016_);
if (v_unlocated_2027_ == 0)
{
lean_object* v___x_2028_; 
lean_dec(v_sp_2014_);
v___x_2028_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2028_, 0, v_b_2018_);
return v___x_2028_;
}
else
{
lean_object* v_a_2029_; lean_object* v_snd_2030_; lean_object* v_fst_2031_; lean_object* v___x_2033_; uint8_t v_isShared_2034_; uint8_t v_isSharedCheck_2153_; 
v_a_2029_ = lean_array_uget_borrowed(v_as_2015_, v_i_2017_);
v_snd_2030_ = lean_ctor_get(v_a_2029_, 1);
lean_inc(v_snd_2030_);
v_fst_2031_ = lean_ctor_get(v_snd_2030_, 0);
v_isSharedCheck_2153_ = !lean_is_exclusive(v_snd_2030_);
if (v_isSharedCheck_2153_ == 0)
{
lean_object* v_unused_2154_; 
v_unused_2154_ = lean_ctor_get(v_snd_2030_, 1);
lean_dec(v_unused_2154_);
v___x_2033_ = v_snd_2030_;
v_isShared_2034_ = v_isSharedCheck_2153_;
goto v_resetjp_2032_;
}
else
{
lean_inc(v_fst_2031_);
lean_dec(v_snd_2030_);
v___x_2033_ = lean_box(0);
v_isShared_2034_ = v_isSharedCheck_2153_;
goto v_resetjp_2032_;
}
v_resetjp_2032_:
{
lean_object* v_fst_2035_; lean_object* v_fst_2036_; lean_object* v_snd_2037_; lean_object* v___x_2039_; uint8_t v_isShared_2040_; uint8_t v_isSharedCheck_2152_; 
v_fst_2035_ = lean_ctor_get(v_a_2029_, 0);
v_fst_2036_ = lean_ctor_get(v_b_2018_, 0);
v_snd_2037_ = lean_ctor_get(v_b_2018_, 1);
v_isSharedCheck_2152_ = !lean_is_exclusive(v_b_2018_);
if (v_isSharedCheck_2152_ == 0)
{
v___x_2039_ = v_b_2018_;
v_isShared_2040_ = v_isSharedCheck_2152_;
goto v_resetjp_2038_;
}
else
{
lean_inc(v_snd_2037_);
lean_inc(v_fst_2036_);
lean_dec(v_b_2018_);
v___x_2039_ = lean_box(0);
v_isShared_2040_ = v_isSharedCheck_2152_;
goto v_resetjp_2038_;
}
v_resetjp_2038_:
{
lean_object* v_site_2041_; lean_object* v___x_2042_; 
v_site_2041_ = lean_ctor_get(v_fst_2031_, 0);
lean_inc_ref_n(v_site_2041_, 2);
lean_dec(v_fst_2031_);
v___x_2042_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f(v_fst_2035_, v_site_2041_, v___y_2019_, v___y_2020_);
if (lean_ptr_tag(v___x_2042_) == 0)
{
lean_object* v_a_2043_; 
v_a_2043_ = lean_ctor_get(v___x_2042_, 0);
lean_inc(v_a_2043_);
lean_dec_ref_known(v___x_2042_, 1);
if (!lean_is_scalar(v_a_2043_))
{
lean_object* v_val_2079_; lean_object* v___x_2081_; uint8_t v_isShared_2082_; uint8_t v_isSharedCheck_2143_; 
lean_dec_ref(v_site_2041_);
v_val_2079_ = lean_ctor_get(v_a_2043_, 0);
v_isSharedCheck_2143_ = !lean_is_exclusive(v_a_2043_);
if (v_isSharedCheck_2143_ == 0)
{
v___x_2081_ = v_a_2043_;
v_isShared_2082_ = v_isSharedCheck_2143_;
goto v_resetjp_2080_;
}
else
{
lean_inc(v_val_2079_);
lean_dec(v_a_2043_);
v___x_2081_ = lean_box(0);
v_isShared_2082_ = v_isSharedCheck_2143_;
goto v_resetjp_2080_;
}
v_resetjp_2080_:
{
lean_object* v_ref_2083_; lean_object* v___x_2084_; lean_object* v___x_2085_; 
v_ref_2083_ = lean_ctor_get(v___y_2019_, 2);
v___x_2084_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__4));
lean_inc(v_fst_2035_);
lean_inc(v_sp_2014_);
v___x_2085_ = l_Lean_SearchPath_findWithExt(v_sp_2014_, v___x_2084_, v_fst_2035_);
if (lean_ptr_tag(v___x_2085_) == 0)
{
lean_object* v_a_2086_; 
v_a_2086_ = lean_ctor_get(v___x_2085_, 0);
lean_inc(v_a_2086_);
lean_dec_ref_known(v___x_2085_, 1);
if (!lean_is_scalar(v_a_2086_))
{
lean_object* v_val_2119_; lean_object* v___x_2120_; lean_object* v_name_2121_; lean_object* v___x_2122_; lean_object* v___x_2123_; lean_object* v___x_2125_; 
lean_del_object(v___x_2081_);
lean_del_object(v___x_2033_);
v_val_2119_ = lean_ctor_get(v_a_2086_, 0);
lean_inc(v_val_2119_);
lean_dec_ref_known(v_a_2086_, 1);
v___x_2120_ = l_Lean_linter_doc_deferred;
v_name_2121_ = lean_ctor_get(v___x_2120_, 0);
lean_inc(v_name_2121_);
v___x_2122_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2122_, 0, v_val_2119_);
lean_ctor_set(v___x_2122_, 1, v_val_2079_);
lean_ctor_set(v___x_2122_, 2, v_name_2121_);
v___x_2123_ = lean_array_push(v_fst_2036_, v___x_2122_);
if (v_isShared_2040_ == 0)
{
lean_ctor_set(v___x_2039_, 0, v___x_2123_);
v___x_2125_ = v___x_2039_;
goto v_reusejp_2124_;
}
else
{
lean_object* v_reuseFailAlloc_2126_; 
v_reuseFailAlloc_2126_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2126_, 0, v___x_2123_);
lean_ctor_set(v_reuseFailAlloc_2126_, 1, v_snd_2037_);
v___x_2125_ = v_reuseFailAlloc_2126_;
goto v_reusejp_2124_;
}
v_reusejp_2124_:
{
v_a_2023_ = v___x_2125_;
goto v___jp_2022_;
}
}
else
{
lean_object* v___x_2087_; lean_object* v_name_2088_; lean_object* v___x_2089_; lean_object* v___x_2090_; lean_object* v___x_2091_; lean_object* v___x_2092_; lean_object* v___x_2093_; lean_object* v___x_2094_; lean_object* v___x_2095_; lean_object* v___x_2096_; lean_object* v___x_2097_; lean_object* v___x_2098_; 
lean_dec(v_val_2079_);
lean_dec(v_snd_2037_);
v___x_2087_ = l_Lean_linter_doc_deferred;
v_name_2088_ = lean_ctor_get(v___x_2087_, 0);
v___x_2089_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__5));
lean_inc(v_fst_2035_);
v___x_2090_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_fst_2035_, v___x_2013_);
v___x_2091_ = lean_string_append(v___x_2089_, v___x_2090_);
lean_dec_ref(v___x_2090_);
v___x_2092_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__6));
v___x_2093_ = lean_string_append(v___x_2091_, v___x_2092_);
lean_inc(v_name_2088_);
v___x_2094_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_2088_, v___x_2013_);
v___x_2095_ = lean_string_append(v___x_2093_, v___x_2094_);
lean_dec_ref(v___x_2094_);
v___x_2096_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__3));
v___x_2097_ = lean_string_append(v___x_2095_, v___x_2096_);
v___x_2098_ = l_IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17(v___x_2097_);
if (lean_ptr_tag(v___x_2098_) == 0)
{
lean_object* v___x_2099_; lean_object* v___x_2101_; 
lean_dec_ref_known(v___x_2098_, 1);
lean_del_object(v___x_2081_);
lean_del_object(v___x_2033_);
v___x_2099_ = lean_box(v_unlocated_2027_);
if (v_isShared_2040_ == 0)
{
lean_ctor_set(v___x_2039_, 1, v___x_2099_);
v___x_2101_ = v___x_2039_;
goto v_reusejp_2100_;
}
else
{
lean_object* v_reuseFailAlloc_2102_; 
v_reuseFailAlloc_2102_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2102_, 0, v_fst_2036_);
lean_ctor_set(v_reuseFailAlloc_2102_, 1, v___x_2099_);
v___x_2101_ = v_reuseFailAlloc_2102_;
goto v_reusejp_2100_;
}
v_reusejp_2100_:
{
v_a_2023_ = v___x_2101_;
goto v___jp_2022_;
}
}
else
{
lean_object* v_a_2103_; lean_object* v___x_2105_; uint8_t v_isShared_2106_; uint8_t v_isSharedCheck_2118_; 
lean_del_object(v___x_2039_);
lean_dec(v_fst_2036_);
lean_dec(v_sp_2014_);
v_a_2103_ = lean_ctor_get(v___x_2098_, 0);
v_isSharedCheck_2118_ = !lean_is_exclusive(v___x_2098_);
if (v_isSharedCheck_2118_ == 0)
{
v___x_2105_ = v___x_2098_;
v_isShared_2106_ = v_isSharedCheck_2118_;
goto v_resetjp_2104_;
}
else
{
lean_inc(v_a_2103_);
lean_dec(v___x_2098_);
v___x_2105_ = lean_box(0);
v_isShared_2106_ = v_isSharedCheck_2118_;
goto v_resetjp_2104_;
}
v_resetjp_2104_:
{
lean_object* v___x_2107_; lean_object* v___x_2109_; 
v___x_2107_ = lean_io_error_to_string(v_a_2103_);
if (v_isShared_2082_ == 0)
{
lean_ctor_set_tag(v___x_2081_, 3);
lean_ctor_set(v___x_2081_, 0, v___x_2107_);
v___x_2109_ = v___x_2081_;
goto v_reusejp_2108_;
}
else
{
lean_object* v_reuseFailAlloc_2117_; 
v_reuseFailAlloc_2117_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2117_, 0, v___x_2107_);
v___x_2109_ = v_reuseFailAlloc_2117_;
goto v_reusejp_2108_;
}
v_reusejp_2108_:
{
lean_object* v___x_2110_; lean_object* v___x_2112_; 
v___x_2110_ = l_Lean_MessageData_ofFormat(v___x_2109_);
lean_inc(v_ref_2083_);
if (v_isShared_2034_ == 0)
{
lean_ctor_set(v___x_2033_, 1, v___x_2110_);
lean_ctor_set(v___x_2033_, 0, v_ref_2083_);
v___x_2112_ = v___x_2033_;
goto v_reusejp_2111_;
}
else
{
lean_object* v_reuseFailAlloc_2116_; 
v_reuseFailAlloc_2116_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2116_, 0, v_ref_2083_);
lean_ctor_set(v_reuseFailAlloc_2116_, 1, v___x_2110_);
v___x_2112_ = v_reuseFailAlloc_2116_;
goto v_reusejp_2111_;
}
v_reusejp_2111_:
{
lean_object* v___x_2114_; 
if (v_isShared_2106_ == 0)
{
lean_ctor_set(v___x_2105_, 0, v___x_2112_);
v___x_2114_ = v___x_2105_;
goto v_reusejp_2113_;
}
else
{
lean_object* v_reuseFailAlloc_2115_; 
v_reuseFailAlloc_2115_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2115_, 0, v___x_2112_);
v___x_2114_ = v_reuseFailAlloc_2115_;
goto v_reusejp_2113_;
}
v_reusejp_2113_:
{
return v___x_2114_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_2127_; lean_object* v___x_2129_; uint8_t v_isShared_2130_; uint8_t v_isSharedCheck_2142_; 
lean_dec(v_val_2079_);
lean_del_object(v___x_2039_);
lean_dec(v_snd_2037_);
lean_dec(v_fst_2036_);
lean_dec(v_sp_2014_);
v_a_2127_ = lean_ctor_get(v___x_2085_, 0);
v_isSharedCheck_2142_ = !lean_is_exclusive(v___x_2085_);
if (v_isSharedCheck_2142_ == 0)
{
v___x_2129_ = v___x_2085_;
v_isShared_2130_ = v_isSharedCheck_2142_;
goto v_resetjp_2128_;
}
else
{
lean_inc(v_a_2127_);
lean_dec(v___x_2085_);
v___x_2129_ = lean_box(0);
v_isShared_2130_ = v_isSharedCheck_2142_;
goto v_resetjp_2128_;
}
v_resetjp_2128_:
{
lean_object* v___x_2131_; lean_object* v___x_2133_; 
v___x_2131_ = lean_io_error_to_string(v_a_2127_);
if (v_isShared_2082_ == 0)
{
lean_ctor_set_tag(v___x_2081_, 3);
lean_ctor_set(v___x_2081_, 0, v___x_2131_);
v___x_2133_ = v___x_2081_;
goto v_reusejp_2132_;
}
else
{
lean_object* v_reuseFailAlloc_2141_; 
v_reuseFailAlloc_2141_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2141_, 0, v___x_2131_);
v___x_2133_ = v_reuseFailAlloc_2141_;
goto v_reusejp_2132_;
}
v_reusejp_2132_:
{
lean_object* v___x_2134_; lean_object* v___x_2136_; 
v___x_2134_ = l_Lean_MessageData_ofFormat(v___x_2133_);
lean_inc(v_ref_2083_);
if (v_isShared_2034_ == 0)
{
lean_ctor_set(v___x_2033_, 1, v___x_2134_);
lean_ctor_set(v___x_2033_, 0, v_ref_2083_);
v___x_2136_ = v___x_2033_;
goto v_reusejp_2135_;
}
else
{
lean_object* v_reuseFailAlloc_2140_; 
v_reuseFailAlloc_2140_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2140_, 0, v_ref_2083_);
lean_ctor_set(v_reuseFailAlloc_2140_, 1, v___x_2134_);
v___x_2136_ = v_reuseFailAlloc_2140_;
goto v_reusejp_2135_;
}
v_reusejp_2135_:
{
lean_object* v___x_2138_; 
if (v_isShared_2130_ == 0)
{
lean_ctor_set(v___x_2129_, 0, v___x_2136_);
v___x_2138_ = v___x_2129_;
goto v_reusejp_2137_;
}
else
{
lean_object* v_reuseFailAlloc_2139_; 
v_reuseFailAlloc_2139_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2139_, 0, v___x_2136_);
v___x_2138_ = v_reuseFailAlloc_2139_;
goto v_reusejp_2137_;
}
v_reusejp_2137_:
{
return v___x_2138_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_2044_; lean_object* v_name_2045_; lean_object* v_ref_2046_; lean_object* v___x_2047_; lean_object* v___x_2048_; lean_object* v___x_2049_; lean_object* v___x_2050_; lean_object* v___x_2051_; lean_object* v___x_2052_; lean_object* v___x_2053_; lean_object* v___x_2054_; lean_object* v___x_2055_; lean_object* v___x_2056_; lean_object* v___x_2057_; lean_object* v___x_2058_; lean_object* v___x_2059_; lean_object* v___x_2060_; 
lean_dec(v_snd_2037_);
v___x_2044_ = l_Lean_linter_doc_deferred;
v_name_2045_ = lean_ctor_get(v___x_2044_, 0);
v_ref_2046_ = lean_ctor_get(v___y_2019_, 2);
lean_inc(v_fst_2035_);
v___x_2047_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_fst_2035_, v___x_2013_);
v___x_2048_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__0));
v___x_2049_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_describeSite(v_site_2041_);
v___x_2050_ = lean_string_append(v___x_2048_, v___x_2049_);
lean_dec_ref(v___x_2049_);
v___x_2051_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__1));
v___x_2052_ = lean_string_append(v___x_2050_, v___x_2051_);
v___x_2053_ = lean_string_append(v___x_2052_, v___x_2047_);
lean_dec_ref(v___x_2047_);
v___x_2054_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__2));
v___x_2055_ = lean_string_append(v___x_2053_, v___x_2054_);
lean_inc(v_name_2045_);
v___x_2056_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_2045_, v___x_2013_);
v___x_2057_ = lean_string_append(v___x_2055_, v___x_2056_);
lean_dec_ref(v___x_2056_);
v___x_2058_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__3));
v___x_2059_ = lean_string_append(v___x_2057_, v___x_2058_);
v___x_2060_ = l_IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17(v___x_2059_);
if (lean_ptr_tag(v___x_2060_) == 0)
{
lean_object* v___x_2061_; lean_object* v___x_2063_; 
lean_dec_ref_known(v___x_2060_, 1);
lean_del_object(v___x_2033_);
v___x_2061_ = lean_box(v_unlocated_2027_);
if (v_isShared_2040_ == 0)
{
lean_ctor_set(v___x_2039_, 1, v___x_2061_);
v___x_2063_ = v___x_2039_;
goto v_reusejp_2062_;
}
else
{
lean_object* v_reuseFailAlloc_2064_; 
v_reuseFailAlloc_2064_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2064_, 0, v_fst_2036_);
lean_ctor_set(v_reuseFailAlloc_2064_, 1, v___x_2061_);
v___x_2063_ = v_reuseFailAlloc_2064_;
goto v_reusejp_2062_;
}
v_reusejp_2062_:
{
v_a_2023_ = v___x_2063_;
goto v___jp_2022_;
}
}
else
{
lean_object* v_a_2065_; lean_object* v___x_2067_; uint8_t v_isShared_2068_; uint8_t v_isSharedCheck_2078_; 
lean_del_object(v___x_2039_);
lean_dec(v_fst_2036_);
lean_dec(v_sp_2014_);
v_a_2065_ = lean_ctor_get(v___x_2060_, 0);
v_isSharedCheck_2078_ = !lean_is_exclusive(v___x_2060_);
if (v_isSharedCheck_2078_ == 0)
{
v___x_2067_ = v___x_2060_;
v_isShared_2068_ = v_isSharedCheck_2078_;
goto v_resetjp_2066_;
}
else
{
lean_inc(v_a_2065_);
lean_dec(v___x_2060_);
v___x_2067_ = lean_box(0);
v_isShared_2068_ = v_isSharedCheck_2078_;
goto v_resetjp_2066_;
}
v_resetjp_2066_:
{
lean_object* v___x_2069_; lean_object* v___x_2070_; lean_object* v___x_2071_; lean_object* v___x_2073_; 
v___x_2069_ = lean_io_error_to_string(v_a_2065_);
v___x_2070_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2070_, 0, v___x_2069_);
v___x_2071_ = l_Lean_MessageData_ofFormat(v___x_2070_);
lean_inc(v_ref_2046_);
if (v_isShared_2034_ == 0)
{
lean_ctor_set(v___x_2033_, 1, v___x_2071_);
lean_ctor_set(v___x_2033_, 0, v_ref_2046_);
v___x_2073_ = v___x_2033_;
goto v_reusejp_2072_;
}
else
{
lean_object* v_reuseFailAlloc_2077_; 
v_reuseFailAlloc_2077_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2077_, 0, v_ref_2046_);
lean_ctor_set(v_reuseFailAlloc_2077_, 1, v___x_2071_);
v___x_2073_ = v_reuseFailAlloc_2077_;
goto v_reusejp_2072_;
}
v_reusejp_2072_:
{
lean_object* v___x_2075_; 
if (v_isShared_2068_ == 0)
{
lean_ctor_set(v___x_2067_, 0, v___x_2073_);
v___x_2075_ = v___x_2067_;
goto v_reusejp_2074_;
}
else
{
lean_object* v_reuseFailAlloc_2076_; 
v_reuseFailAlloc_2076_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2076_, 0, v___x_2073_);
v___x_2075_ = v_reuseFailAlloc_2076_;
goto v_reusejp_2074_;
}
v_reusejp_2074_:
{
return v___x_2075_;
}
}
}
}
}
}
else
{
lean_object* v_a_2144_; lean_object* v___x_2146_; uint8_t v_isShared_2147_; uint8_t v_isSharedCheck_2151_; 
lean_dec_ref(v_site_2041_);
lean_del_object(v___x_2039_);
lean_dec(v_snd_2037_);
lean_dec(v_fst_2036_);
lean_del_object(v___x_2033_);
lean_dec(v_sp_2014_);
v_a_2144_ = lean_ctor_get(v___x_2042_, 0);
v_isSharedCheck_2151_ = !lean_is_exclusive(v___x_2042_);
if (v_isSharedCheck_2151_ == 0)
{
v___x_2146_ = v___x_2042_;
v_isShared_2147_ = v_isSharedCheck_2151_;
goto v_resetjp_2145_;
}
else
{
lean_inc(v_a_2144_);
lean_dec(v___x_2042_);
v___x_2146_ = lean_box(0);
v_isShared_2147_ = v_isSharedCheck_2151_;
goto v_resetjp_2145_;
}
v_resetjp_2145_:
{
lean_object* v___x_2149_; 
if (v_isShared_2147_ == 0)
{
v___x_2149_ = v___x_2146_;
goto v_reusejp_2148_;
}
else
{
lean_object* v_reuseFailAlloc_2150_; 
v_reuseFailAlloc_2150_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2150_, 0, v_a_2144_);
v___x_2149_ = v_reuseFailAlloc_2150_;
goto v_reusejp_2148_;
}
v_reusejp_2148_:
{
return v___x_2149_;
}
}
}
}
}
}
v___jp_2022_:
{
size_t v___x_2024_; size_t v___x_2025_; 
v___x_2024_ = ((size_t)1ULL);
v___x_2025_ = lean_usize_add(v_i_2017_, v___x_2024_);
v_i_2017_ = v___x_2025_;
v_b_2018_ = v_a_2023_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___boxed(lean_object* v___x_2155_, lean_object* v_sp_2156_, lean_object* v_as_2157_, lean_object* v_sz_2158_, lean_object* v_i_2159_, lean_object* v_b_2160_, lean_object* v___y_2161_, lean_object* v___y_2162_, lean_object* v___y_2163_){
_start:
{
uint8_t v___x_6803__boxed_2164_; size_t v_sz_boxed_2165_; size_t v_i_boxed_2166_; lean_object* v_res_2167_; 
v___x_6803__boxed_2164_ = lean_unbox(v___x_2155_);
v_sz_boxed_2165_ = lean_unbox_usize(v_sz_2158_);
lean_dec(v_sz_2158_);
v_i_boxed_2166_ = lean_unbox_usize(v_i_2159_);
lean_dec(v_i_2159_);
v_res_2167_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4(v___x_6803__boxed_2164_, v_sp_2156_, v_as_2157_, v_sz_boxed_2165_, v_i_boxed_2166_, v_b_2160_, v___y_2161_, v___y_2162_);
lean_dec(v___y_2162_);
lean_dec_ref(v___y_2161_);
lean_dec_ref(v_as_2157_);
return v_res_2167_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___redArg(lean_object* v_sp_2174_, uint8_t v___y_2175_, lean_object* v_as_2176_, size_t v_sz_2177_, size_t v_i_2178_, lean_object* v_b_2179_, lean_object* v___y_2180_){
_start:
{
lean_object* v_a_2183_; uint8_t v___x_2187_; 
v___x_2187_ = lean_usize_dec_lt(v_i_2178_, v_sz_2177_);
if (v___x_2187_ == 0)
{
lean_object* v___x_2188_; 
lean_dec(v_sp_2174_);
v___x_2188_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2188_, 0, v_b_2179_);
return v___x_2188_;
}
else
{
lean_object* v_a_2189_; lean_object* v_snd_2190_; lean_object* v_fst_2191_; lean_object* v_fst_2192_; lean_object* v_snd_2193_; lean_object* v___x_2195_; uint8_t v_isShared_2196_; uint8_t v_isSharedCheck_2286_; 
v_a_2189_ = lean_array_uget_borrowed(v_as_2176_, v_i_2178_);
v_snd_2190_ = lean_ctor_get(v_a_2189_, 1);
lean_inc(v_snd_2190_);
v_fst_2191_ = lean_ctor_get(v_snd_2190_, 0);
lean_inc(v_fst_2191_);
v_fst_2192_ = lean_ctor_get(v_a_2189_, 0);
v_snd_2193_ = lean_ctor_get(v_snd_2190_, 1);
v_isSharedCheck_2286_ = !lean_is_exclusive(v_snd_2190_);
if (v_isSharedCheck_2286_ == 0)
{
lean_object* v_unused_2287_; 
v_unused_2287_ = lean_ctor_get(v_snd_2190_, 0);
lean_dec(v_unused_2287_);
v___x_2195_ = v_snd_2190_;
v_isShared_2196_ = v_isSharedCheck_2286_;
goto v_resetjp_2194_;
}
else
{
lean_inc(v_snd_2193_);
lean_dec(v_snd_2190_);
v___x_2195_ = lean_box(0);
v_isShared_2196_ = v_isSharedCheck_2286_;
goto v_resetjp_2194_;
}
v_resetjp_2194_:
{
lean_object* v_site_2197_; lean_object* v_sourceString_2198_; lean_object* v___x_2199_; lean_object* v___y_2201_; lean_object* v___x_2278_; lean_object* v___x_2279_; uint8_t v___x_2280_; 
v_site_2197_ = lean_ctor_get(v_fst_2191_, 0);
lean_inc_ref(v_site_2197_);
v_sourceString_2198_ = lean_ctor_get(v_fst_2191_, 2);
lean_inc_ref(v_sourceString_2198_);
lean_dec(v_fst_2191_);
v___x_2199_ = lean_box(0);
v___x_2278_ = lean_string_utf8_byte_size(v_sourceString_2198_);
v___x_2279_ = lean_unsigned_to_nat(0u);
v___x_2280_ = lean_nat_dec_eq(v___x_2278_, v___x_2279_);
if (v___x_2280_ == 0)
{
lean_object* v___x_2281_; lean_object* v___x_2282_; lean_object* v___x_2283_; lean_object* v___x_2284_; 
v___x_2281_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___redArg___closed__4));
v___x_2282_ = lean_string_append(v___x_2281_, v_sourceString_2198_);
lean_dec_ref(v_sourceString_2198_);
v___x_2283_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___redArg___closed__5));
v___x_2284_ = lean_string_append(v___x_2282_, v___x_2283_);
v___y_2201_ = v___x_2284_;
goto v___jp_2200_;
}
else
{
lean_object* v___x_2285_; 
lean_dec_ref(v_sourceString_2198_);
v___x_2285_ = ((lean_object*)(l_Lake_BuiltinLint_instInhabitedExceptionRecord_default___closed__0));
v___y_2201_ = v___x_2285_;
goto v___jp_2200_;
}
v___jp_2200_:
{
lean_object* v_ref_2202_; lean_object* v___x_2203_; lean_object* v___x_2204_; 
v_ref_2202_ = lean_ctor_get(v___y_2180_, 2);
v___x_2203_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__4));
lean_inc(v_fst_2192_);
lean_inc(v_sp_2174_);
v___x_2204_ = l_Lean_SearchPath_findWithExt(v_sp_2174_, v___x_2203_, v_fst_2192_);
if (lean_ptr_tag(v___x_2204_) == 0)
{
lean_object* v_a_2205_; 
v_a_2205_ = lean_ctor_get(v___x_2204_, 0);
lean_inc(v_a_2205_);
lean_dec_ref_known(v___x_2204_, 1);
if (!lean_is_scalar(v_a_2205_))
{
lean_object* v_val_2233_; lean_object* v___x_2235_; uint8_t v_isShared_2236_; uint8_t v_isSharedCheck_2263_; 
v_val_2233_ = lean_ctor_get(v_a_2205_, 0);
v_isSharedCheck_2263_ = !lean_is_exclusive(v_a_2205_);
if (v_isSharedCheck_2263_ == 0)
{
v___x_2235_ = v_a_2205_;
v_isShared_2236_ = v_isSharedCheck_2263_;
goto v_resetjp_2234_;
}
else
{
lean_inc(v_val_2233_);
lean_dec(v_a_2205_);
v___x_2235_ = lean_box(0);
v_isShared_2236_ = v_isSharedCheck_2263_;
goto v_resetjp_2234_;
}
v_resetjp_2234_:
{
lean_object* v___x_2237_; lean_object* v___x_2238_; lean_object* v___x_2239_; lean_object* v___x_2240_; lean_object* v___x_2241_; lean_object* v___x_2242_; lean_object* v___x_2243_; lean_object* v___x_2244_; lean_object* v___x_2245_; lean_object* v___x_2246_; 
v___x_2237_ = l_Lean_MessageData_toString(v_snd_2193_);
v___x_2238_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___redArg___closed__3));
v___x_2239_ = lean_string_append(v_val_2233_, v___x_2238_);
v___x_2240_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_describeSite(v_site_2197_);
v___x_2241_ = lean_string_append(v___x_2239_, v___x_2240_);
lean_dec_ref(v___x_2240_);
v___x_2242_ = lean_string_append(v___x_2241_, v___y_2201_);
lean_dec_ref(v___y_2201_);
v___x_2243_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___redArg___closed__2));
v___x_2244_ = lean_string_append(v___x_2242_, v___x_2243_);
v___x_2245_ = lean_string_append(v___x_2244_, v___x_2237_);
lean_dec_ref(v___x_2237_);
v___x_2246_ = l_IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17(v___x_2245_);
if (lean_ptr_tag(v___x_2246_) == 0)
{
lean_dec_ref_known(v___x_2246_, 1);
lean_del_object(v___x_2235_);
lean_del_object(v___x_2195_);
v_a_2183_ = v___x_2199_;
goto v___jp_2182_;
}
else
{
lean_object* v_a_2247_; lean_object* v___x_2249_; uint8_t v_isShared_2250_; uint8_t v_isSharedCheck_2262_; 
lean_dec(v_sp_2174_);
v_a_2247_ = lean_ctor_get(v___x_2246_, 0);
v_isSharedCheck_2262_ = !lean_is_exclusive(v___x_2246_);
if (v_isSharedCheck_2262_ == 0)
{
v___x_2249_ = v___x_2246_;
v_isShared_2250_ = v_isSharedCheck_2262_;
goto v_resetjp_2248_;
}
else
{
lean_inc(v_a_2247_);
lean_dec(v___x_2246_);
v___x_2249_ = lean_box(0);
v_isShared_2250_ = v_isSharedCheck_2262_;
goto v_resetjp_2248_;
}
v_resetjp_2248_:
{
lean_object* v___x_2251_; lean_object* v___x_2253_; 
v___x_2251_ = lean_io_error_to_string(v_a_2247_);
if (v_isShared_2236_ == 0)
{
lean_ctor_set_tag(v___x_2235_, 3);
lean_ctor_set(v___x_2235_, 0, v___x_2251_);
v___x_2253_ = v___x_2235_;
goto v_reusejp_2252_;
}
else
{
lean_object* v_reuseFailAlloc_2261_; 
v_reuseFailAlloc_2261_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2261_, 0, v___x_2251_);
v___x_2253_ = v_reuseFailAlloc_2261_;
goto v_reusejp_2252_;
}
v_reusejp_2252_:
{
lean_object* v___x_2254_; lean_object* v___x_2256_; 
v___x_2254_ = l_Lean_MessageData_ofFormat(v___x_2253_);
lean_inc(v_ref_2202_);
if (v_isShared_2196_ == 0)
{
lean_ctor_set(v___x_2195_, 1, v___x_2254_);
lean_ctor_set(v___x_2195_, 0, v_ref_2202_);
v___x_2256_ = v___x_2195_;
goto v_reusejp_2255_;
}
else
{
lean_object* v_reuseFailAlloc_2260_; 
v_reuseFailAlloc_2260_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2260_, 0, v_ref_2202_);
lean_ctor_set(v_reuseFailAlloc_2260_, 1, v___x_2254_);
v___x_2256_ = v_reuseFailAlloc_2260_;
goto v_reusejp_2255_;
}
v_reusejp_2255_:
{
lean_object* v___x_2258_; 
if (v_isShared_2250_ == 0)
{
lean_ctor_set(v___x_2249_, 0, v___x_2256_);
v___x_2258_ = v___x_2249_;
goto v_reusejp_2257_;
}
else
{
lean_object* v_reuseFailAlloc_2259_; 
v_reuseFailAlloc_2259_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2259_, 0, v___x_2256_);
v___x_2258_ = v_reuseFailAlloc_2259_;
goto v_reusejp_2257_;
}
v_reusejp_2257_:
{
return v___x_2258_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_2206_; lean_object* v___x_2207_; lean_object* v___x_2208_; lean_object* v___x_2209_; lean_object* v___x_2210_; lean_object* v___x_2211_; lean_object* v___x_2212_; lean_object* v___x_2213_; lean_object* v___x_2214_; lean_object* v___x_2215_; lean_object* v___x_2216_; lean_object* v___x_2217_; lean_object* v___x_2218_; 
v___x_2206_ = l_Lean_MessageData_toString(v_snd_2193_);
v___x_2207_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___redArg___closed__0));
lean_inc(v_fst_2192_);
v___x_2208_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_fst_2192_, v___y_2175_);
v___x_2209_ = lean_string_append(v___x_2207_, v___x_2208_);
lean_dec_ref(v___x_2208_);
v___x_2210_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___redArg___closed__1));
v___x_2211_ = lean_string_append(v___x_2209_, v___x_2210_);
v___x_2212_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_describeSite(v_site_2197_);
v___x_2213_ = lean_string_append(v___x_2211_, v___x_2212_);
lean_dec_ref(v___x_2212_);
v___x_2214_ = lean_string_append(v___x_2213_, v___y_2201_);
lean_dec_ref(v___y_2201_);
v___x_2215_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___redArg___closed__2));
v___x_2216_ = lean_string_append(v___x_2214_, v___x_2215_);
v___x_2217_ = lean_string_append(v___x_2216_, v___x_2206_);
lean_dec_ref(v___x_2206_);
v___x_2218_ = l_IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17(v___x_2217_);
if (lean_ptr_tag(v___x_2218_) == 0)
{
lean_dec_ref_known(v___x_2218_, 1);
lean_del_object(v___x_2195_);
v_a_2183_ = v___x_2199_;
goto v___jp_2182_;
}
else
{
lean_object* v_a_2219_; lean_object* v___x_2221_; uint8_t v_isShared_2222_; uint8_t v_isSharedCheck_2232_; 
lean_dec(v_sp_2174_);
v_a_2219_ = lean_ctor_get(v___x_2218_, 0);
v_isSharedCheck_2232_ = !lean_is_exclusive(v___x_2218_);
if (v_isSharedCheck_2232_ == 0)
{
v___x_2221_ = v___x_2218_;
v_isShared_2222_ = v_isSharedCheck_2232_;
goto v_resetjp_2220_;
}
else
{
lean_inc(v_a_2219_);
lean_dec(v___x_2218_);
v___x_2221_ = lean_box(0);
v_isShared_2222_ = v_isSharedCheck_2232_;
goto v_resetjp_2220_;
}
v_resetjp_2220_:
{
lean_object* v___x_2223_; lean_object* v___x_2224_; lean_object* v___x_2225_; lean_object* v___x_2227_; 
v___x_2223_ = lean_io_error_to_string(v_a_2219_);
v___x_2224_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2224_, 0, v___x_2223_);
v___x_2225_ = l_Lean_MessageData_ofFormat(v___x_2224_);
lean_inc(v_ref_2202_);
if (v_isShared_2196_ == 0)
{
lean_ctor_set(v___x_2195_, 1, v___x_2225_);
lean_ctor_set(v___x_2195_, 0, v_ref_2202_);
v___x_2227_ = v___x_2195_;
goto v_reusejp_2226_;
}
else
{
lean_object* v_reuseFailAlloc_2231_; 
v_reuseFailAlloc_2231_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2231_, 0, v_ref_2202_);
lean_ctor_set(v_reuseFailAlloc_2231_, 1, v___x_2225_);
v___x_2227_ = v_reuseFailAlloc_2231_;
goto v_reusejp_2226_;
}
v_reusejp_2226_:
{
lean_object* v___x_2229_; 
if (v_isShared_2222_ == 0)
{
lean_ctor_set(v___x_2221_, 0, v___x_2227_);
v___x_2229_ = v___x_2221_;
goto v_reusejp_2228_;
}
else
{
lean_object* v_reuseFailAlloc_2230_; 
v_reuseFailAlloc_2230_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2230_, 0, v___x_2227_);
v___x_2229_ = v_reuseFailAlloc_2230_;
goto v_reusejp_2228_;
}
v_reusejp_2228_:
{
return v___x_2229_;
}
}
}
}
}
}
else
{
lean_object* v_a_2264_; lean_object* v___x_2266_; uint8_t v_isShared_2267_; uint8_t v_isSharedCheck_2277_; 
lean_dec_ref(v___y_2201_);
lean_dec_ref(v_site_2197_);
lean_dec(v_snd_2193_);
lean_dec(v_sp_2174_);
v_a_2264_ = lean_ctor_get(v___x_2204_, 0);
v_isSharedCheck_2277_ = !lean_is_exclusive(v___x_2204_);
if (v_isSharedCheck_2277_ == 0)
{
v___x_2266_ = v___x_2204_;
v_isShared_2267_ = v_isSharedCheck_2277_;
goto v_resetjp_2265_;
}
else
{
lean_inc(v_a_2264_);
lean_dec(v___x_2204_);
v___x_2266_ = lean_box(0);
v_isShared_2267_ = v_isSharedCheck_2277_;
goto v_resetjp_2265_;
}
v_resetjp_2265_:
{
lean_object* v___x_2268_; lean_object* v___x_2269_; lean_object* v___x_2270_; lean_object* v___x_2272_; 
v___x_2268_ = lean_io_error_to_string(v_a_2264_);
v___x_2269_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2269_, 0, v___x_2268_);
v___x_2270_ = l_Lean_MessageData_ofFormat(v___x_2269_);
lean_inc(v_ref_2202_);
if (v_isShared_2196_ == 0)
{
lean_ctor_set(v___x_2195_, 1, v___x_2270_);
lean_ctor_set(v___x_2195_, 0, v_ref_2202_);
v___x_2272_ = v___x_2195_;
goto v_reusejp_2271_;
}
else
{
lean_object* v_reuseFailAlloc_2276_; 
v_reuseFailAlloc_2276_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2276_, 0, v_ref_2202_);
lean_ctor_set(v_reuseFailAlloc_2276_, 1, v___x_2270_);
v___x_2272_ = v_reuseFailAlloc_2276_;
goto v_reusejp_2271_;
}
v_reusejp_2271_:
{
lean_object* v___x_2274_; 
if (v_isShared_2267_ == 0)
{
lean_ctor_set(v___x_2266_, 0, v___x_2272_);
v___x_2274_ = v___x_2266_;
goto v_reusejp_2273_;
}
else
{
lean_object* v_reuseFailAlloc_2275_; 
v_reuseFailAlloc_2275_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2275_, 0, v___x_2272_);
v___x_2274_ = v_reuseFailAlloc_2275_;
goto v_reusejp_2273_;
}
v_reusejp_2273_:
{
return v___x_2274_;
}
}
}
}
}
}
}
v___jp_2182_:
{
size_t v___x_2184_; size_t v___x_2185_; 
v___x_2184_ = ((size_t)1ULL);
v___x_2185_ = lean_usize_add(v_i_2178_, v___x_2184_);
v_i_2178_ = v___x_2185_;
v_b_2179_ = v_a_2183_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___redArg___boxed(lean_object* v_sp_2288_, lean_object* v___y_2289_, lean_object* v_as_2290_, lean_object* v_sz_2291_, lean_object* v_i_2292_, lean_object* v_b_2293_, lean_object* v___y_2294_, lean_object* v___y_2295_){
_start:
{
uint8_t v___y_7085__boxed_2296_; size_t v_sz_boxed_2297_; size_t v_i_boxed_2298_; lean_object* v_res_2299_; 
v___y_7085__boxed_2296_ = lean_unbox(v___y_2289_);
v_sz_boxed_2297_ = lean_unbox_usize(v_sz_2291_);
lean_dec(v_sz_2291_);
v_i_boxed_2298_ = lean_unbox_usize(v_i_2292_);
lean_dec(v_i_2292_);
v_res_2299_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___redArg(v_sp_2288_, v___y_7085__boxed_2296_, v_as_2290_, v_sz_boxed_2297_, v_i_boxed_2298_, v_b_2293_, v___y_2294_);
lean_dec_ref(v___y_2294_);
lean_dec_ref(v_as_2290_);
return v_res_2299_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__1(lean_object* v_pkgRoot_2300_, lean_object* v_as_2301_, size_t v_sz_2302_, size_t v_i_2303_, lean_object* v_b_2304_){
_start:
{
lean_object* v_a_2307_; uint8_t v___x_2311_; 
v___x_2311_ = lean_usize_dec_lt(v_i_2303_, v_sz_2302_);
if (v___x_2311_ == 0)
{
lean_object* v___x_2312_; 
v___x_2312_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2312_, 0, v_b_2304_);
return v___x_2312_;
}
else
{
lean_object* v_a_2313_; uint8_t v___x_2314_; 
v_a_2313_ = lean_array_uget_borrowed(v_as_2301_, v_i_2303_);
v___x_2314_ = l_Lean_Name_isPrefixOf(v_pkgRoot_2300_, v_a_2313_);
if (v___x_2314_ == 0)
{
v_a_2307_ = v_b_2304_;
goto v___jp_2306_;
}
else
{
lean_object* v___x_2315_; 
lean_inc(v_a_2313_);
v___x_2315_ = l_Lean_NameSet_insert(v_b_2304_, v_a_2313_);
v_a_2307_ = v___x_2315_;
goto v___jp_2306_;
}
}
v___jp_2306_:
{
size_t v___x_2308_; size_t v___x_2309_; 
v___x_2308_ = ((size_t)1ULL);
v___x_2309_ = lean_usize_add(v_i_2303_, v___x_2308_);
v_i_2303_ = v___x_2309_;
v_b_2304_ = v_a_2307_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__1___boxed(lean_object* v_pkgRoot_2316_, lean_object* v_as_2317_, lean_object* v_sz_2318_, lean_object* v_i_2319_, lean_object* v_b_2320_, lean_object* v___y_2321_){
_start:
{
size_t v_sz_boxed_2322_; size_t v_i_boxed_2323_; lean_object* v_res_2324_; 
v_sz_boxed_2322_ = lean_unbox_usize(v_sz_2318_);
lean_dec(v_sz_2318_);
v_i_boxed_2323_ = lean_unbox_usize(v_i_2319_);
lean_dec(v_i_2319_);
v_res_2324_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__1(v_pkgRoot_2316_, v_as_2317_, v_sz_boxed_2322_, v_i_boxed_2323_, v_b_2320_);
lean_dec_ref(v_as_2317_);
lean_dec(v_pkgRoot_2316_);
return v_res_2324_;
}
}
static lean_object* _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__5(void){
_start:
{
lean_object* v___x_2331_; lean_object* v___x_2332_; 
v___x_2331_ = l_Lean_Options_empty;
v___x_2332_ = l_Lean_Core_getMaxHeartbeats(v___x_2331_);
return v___x_2332_;
}
}
static uint16_t _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__6(void){
_start:
{
lean_object* v___x_2333_; uint16_t v___x_2334_; 
v___x_2333_ = l_Lean_Options_empty;
v___x_2334_ = l_Lean_OptionFlags_ofOptions(v___x_2333_);
return v___x_2334_;
}
}
static lean_object* _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__7(void){
_start:
{
lean_object* v___x_2335_; lean_object* v___x_2336_; lean_object* v___x_2337_; 
v___x_2335_ = lean_unsigned_to_nat(1u);
v___x_2336_ = l_Lean_firstFrontendMacroScope;
v___x_2337_ = lean_nat_add(v___x_2336_, v___x_2335_);
return v___x_2337_;
}
}
static lean_object* _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__12(void){
_start:
{
lean_object* v___x_2348_; lean_object* v___x_2349_; lean_object* v___x_2350_; 
v___x_2348_ = lean_unsigned_to_nat(32u);
v___x_2349_ = lean_mk_empty_array_with_capacity(v___x_2348_);
v___x_2350_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2350_, 0, v___x_2349_);
return v___x_2350_;
}
}
static lean_object* _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__13(void){
_start:
{
size_t v___x_2351_; lean_object* v___x_2352_; lean_object* v___x_2353_; lean_object* v___x_2354_; lean_object* v___x_2355_; lean_object* v___x_2356_; 
v___x_2351_ = ((size_t)5ULL);
v___x_2352_ = lean_unsigned_to_nat(0u);
v___x_2353_ = lean_unsigned_to_nat(32u);
v___x_2354_ = lean_mk_empty_array_with_capacity(v___x_2353_);
v___x_2355_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__12, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__12_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__12);
v___x_2356_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2356_, 0, v___x_2355_);
lean_ctor_set(v___x_2356_, 1, v___x_2354_);
lean_ctor_set(v___x_2356_, 2, v___x_2352_);
lean_ctor_set(v___x_2356_, 3, v___x_2352_);
lean_ctor_set_usize(v___x_2356_, 4, v___x_2351_);
return v___x_2356_;
}
}
static lean_object* _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__14(void){
_start:
{
lean_object* v___x_2357_; uint64_t v___x_2358_; lean_object* v___x_2359_; 
v___x_2357_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__13, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__13_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__13);
v___x_2358_ = 0ULL;
v___x_2359_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_2359_, 0, v___x_2357_);
lean_ctor_set_uint64(v___x_2359_, sizeof(void*)*1, v___x_2358_);
return v___x_2359_;
}
}
static lean_object* _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__15(void){
_start:
{
lean_object* v___x_2360_; 
v___x_2360_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_2360_;
}
}
static lean_object* _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__16(void){
_start:
{
lean_object* v___x_2361_; lean_object* v___x_2362_; 
v___x_2361_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__15, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__15_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__15);
v___x_2362_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2362_, 0, v___x_2361_);
return v___x_2362_;
}
}
static lean_object* _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__17(void){
_start:
{
lean_object* v___x_2363_; lean_object* v___x_2364_; 
v___x_2363_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__16, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__16_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__16);
v___x_2364_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2364_, 0, v___x_2363_);
lean_ctor_set(v___x_2364_, 1, v___x_2363_);
return v___x_2364_;
}
}
static lean_object* _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__18(void){
_start:
{
lean_object* v___x_2365_; lean_object* v___x_2366_; lean_object* v___x_2367_; lean_object* v___x_2368_; 
v___x_2365_ = lean_unsigned_to_nat(0u);
v___x_2366_ = l_Lean_Options_empty;
v___x_2367_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__6___closed__0));
v___x_2368_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_2368_, 0, v___x_2367_);
lean_ctor_set(v___x_2368_, 1, v___x_2366_);
lean_ctor_set(v___x_2368_, 2, v___x_2367_);
lean_ctor_set(v___x_2368_, 3, v___x_2365_);
lean_ctor_set(v___x_2368_, 4, v___x_2365_);
lean_ctor_set(v___x_2368_, 5, v___x_2365_);
lean_ctor_set(v___x_2368_, 6, v___x_2367_);
lean_ctor_set(v___x_2368_, 7, v___x_2367_);
return v___x_2368_;
}
}
static lean_object* _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__19(void){
_start:
{
lean_object* v___x_2369_; lean_object* v___x_2370_; lean_object* v___x_2371_; 
v___x_2369_ = l_Lean_NameSet_empty;
v___x_2370_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__13, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__13_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__13);
v___x_2371_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2371_, 0, v___x_2370_);
lean_ctor_set(v___x_2371_, 1, v___x_2370_);
lean_ctor_set(v___x_2371_, 2, v___x_2369_);
return v___x_2371_;
}
}
static lean_object* _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__20(void){
_start:
{
lean_object* v___x_2372_; lean_object* v___x_2373_; uint8_t v_unlocated_2374_; lean_object* v___x_2375_; 
v___x_2372_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__13, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__13_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__13);
v___x_2373_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__16, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__16_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__16);
v_unlocated_2374_ = 1;
v___x_2375_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_2375_, 0, v___x_2373_);
lean_ctor_set(v___x_2375_, 1, v___x_2373_);
lean_ctor_set(v___x_2375_, 2, v___x_2372_);
lean_ctor_set_uint8(v___x_2375_, sizeof(void*)*3, v_unlocated_2374_);
return v___x_2375_;
}
}
static uint16_t _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__21(void){
_start:
{
uint16_t v___x_2376_; uint16_t v___x_2377_; uint16_t v___x_2378_; 
v___x_2376_ = 512;
v___x_2377_ = lean_uint16_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__6, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__6_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__6);
v___x_2378_ = lean_uint16_land(v___x_2377_, v___x_2376_);
return v___x_2378_;
}
}
static uint8_t _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__22(void){
_start:
{
uint16_t v___x_2379_; uint16_t v___x_2380_; uint8_t v___x_2381_; 
v___x_2379_ = 0;
v___x_2380_ = lean_uint16_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__21, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__21_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__21);
v___x_2381_ = lean_uint16_dec_eq(v___x_2380_, v___x_2379_);
return v___x_2381_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks(lean_object* v_args_2382_, lean_object* v_linterOpts_2383_, lean_object* v_sp_2384_, lean_object* v_env_2385_, lean_object* v_pkgRoot_2386_, lean_object* v_docCheckedModules_2387_){
_start:
{
lean_object* v___y_2390_; lean_object* v_a_2394_; uint8_t v___y_2398_; lean_object* v_a_2399_; lean_object* v___y_2416_; lean_object* v_a_2417_; lean_object* v___y_2442_; uint8_t v___y_2443_; uint8_t v_lintOnly_2445_; uint8_t v_mode_2446_; lean_object* v___f_2447_; lean_object* v___y_2449_; lean_object* v___y_2450_; uint8_t v___y_2451_; lean_object* v___y_2452_; uint16_t v___y_2453_; uint8_t v___y_2454_; lean_object* v___y_2455_; lean_object* v_fileName_2456_; lean_object* v_fileMap_2457_; lean_object* v_currNamespace_2458_; lean_object* v_openDecls_2459_; lean_object* v_initHeartbeats_2460_; lean_object* v_maxHeartbeats_2461_; lean_object* v_quotContext_2462_; lean_object* v_currMacroScope_2463_; lean_object* v_cancelTk_x3f_2464_; lean_object* v_inheritedTraceOptions_2465_; lean_object* v_currRecDepth_2466_; lean_object* v_ref_2467_; uint8_t v_suppressElabErrors_2468_; uint8_t v_checkDeprecated_2469_; uint8_t v_isRecordingDeps_2470_; lean_object* v___y_2471_; lean_object* v___y_2501_; lean_object* v___y_2502_; lean_object* v___y_2503_; uint8_t v___y_2504_; lean_object* v___y_2505_; uint16_t v___y_2506_; uint8_t v___y_2507_; lean_object* v___y_2508_; lean_object* v___y_2509_; uint8_t v___y_2510_; uint8_t v___y_2548_; 
v_lintOnly_2445_ = lean_ctor_get_uint8(v_args_2382_, sizeof(void*)*4);
v_mode_2446_ = lean_ctor_get_uint8(v_args_2382_, sizeof(void*)*4 + 1);
v___f_2447_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__3));
if (v_lintOnly_2445_ == 0)
{
lean_object* v___x_2590_; uint8_t v___x_2591_; 
v___x_2590_ = l_Lean_linter_doc_deferred;
v___x_2591_ = l_Lean_Linter_getLinterValue(v___x_2590_, v_linterOpts_2383_);
v___y_2548_ = v___x_2591_;
goto v___jp_2547_;
}
else
{
lean_object* v___x_2592_; lean_object* v_name_2593_; uint8_t v___x_2594_; 
v___x_2592_ = l_Lean_linter_doc_deferred;
v_name_2593_ = lean_ctor_get(v___x_2592_, 0);
v___x_2594_ = l_Lean_Linter_isLinterEnabledByOptions(v_name_2593_, v_linterOpts_2383_);
v___y_2548_ = v___x_2594_;
goto v___jp_2547_;
}
v___jp_2389_:
{
lean_object* v___x_2391_; lean_object* v___x_2392_; 
v___x_2391_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2391_, 0, v___y_2390_);
lean_ctor_set(v___x_2391_, 1, v_docCheckedModules_2387_);
v___x_2392_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2392_, 0, v___x_2391_);
return v___x_2392_;
}
v___jp_2393_:
{
lean_object* v___x_2395_; lean_object* v___x_2396_; 
v___x_2395_ = lean_mk_io_user_error(v_a_2394_);
v___x_2396_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2396_, 0, v___x_2395_);
return v___x_2396_;
}
v___jp_2397_:
{
if (lean_ptr_tag(v_a_2399_) == 0)
{
lean_object* v_msg_2400_; lean_object* v___x_2401_; lean_object* v___x_2402_; lean_object* v___x_2403_; 
v_msg_2400_ = lean_ctor_get(v_a_2399_, 1);
lean_inc_ref(v_msg_2400_);
lean_dec_ref_known(v_a_2399_, 2);
v___x_2401_ = l_Lean_MessageData_toString(v_msg_2400_);
v___x_2402_ = lean_mk_io_user_error(v___x_2401_);
v___x_2403_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2403_, 0, v___x_2402_);
return v___x_2403_;
}
else
{
lean_object* v_id_2404_; lean_object* v___x_2405_; 
v_id_2404_ = lean_ctor_get(v_a_2399_, 0);
lean_inc(v_id_2404_);
lean_dec_ref_known(v_a_2399_, 2);
v___x_2405_ = l_Lean_InternalExceptionId_getName(v_id_2404_);
if (lean_ptr_tag(v___x_2405_) == 0)
{
lean_object* v_a_2406_; lean_object* v___x_2407_; lean_object* v___x_2408_; lean_object* v___x_2409_; 
lean_dec(v_id_2404_);
v_a_2406_ = lean_ctor_get(v___x_2405_, 0);
lean_inc(v_a_2406_);
lean_dec_ref_known(v___x_2405_, 1);
v___x_2407_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__0));
v___x_2408_ = l_Lean_Name_toString(v_a_2406_, v___y_2398_);
v___x_2409_ = lean_string_append(v___x_2407_, v___x_2408_);
lean_dec_ref(v___x_2408_);
v_a_2394_ = v___x_2409_;
goto v___jp_2393_;
}
else
{
lean_object* v___x_2410_; lean_object* v___x_2411_; lean_object* v___x_2412_; lean_object* v___x_2413_; lean_object* v___x_2414_; 
lean_dec_ref_known(v___x_2405_, 1);
v___x_2410_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__1));
v___x_2411_ = l_Nat_reprFast(v_id_2404_);
lean_dec(v_id_2404_);
v___x_2412_ = lean_string_append(v___x_2410_, v___x_2411_);
lean_dec_ref(v___x_2411_);
v___x_2413_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__2));
v___x_2414_ = lean_string_append(v___x_2412_, v___x_2413_);
v_a_2394_ = v___x_2414_;
goto v___jp_2393_;
}
}
}
v___jp_2415_:
{
lean_object* v___x_2418_; lean_object* v___x_2419_; lean_object* v_moduleNames_2420_; size_t v_sz_2421_; size_t v___x_2422_; lean_object* v___x_2423_; 
v___x_2418_ = lean_st_ref_get(v___y_2416_);
lean_dec(v___y_2416_);
lean_dec(v___x_2418_);
v___x_2419_ = l_Lean_Environment_header(v_env_2385_);
lean_dec_ref(v_env_2385_);
v_moduleNames_2420_ = lean_ctor_get(v___x_2419_, 4);
lean_inc_ref(v_moduleNames_2420_);
lean_dec_ref(v___x_2419_);
v_sz_2421_ = lean_array_size(v_moduleNames_2420_);
v___x_2422_ = ((size_t)0ULL);
v___x_2423_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__1(v_pkgRoot_2386_, v_moduleNames_2420_, v_sz_2421_, v___x_2422_, v_docCheckedModules_2387_);
lean_dec_ref(v_moduleNames_2420_);
lean_dec(v_pkgRoot_2386_);
if (lean_ptr_tag(v___x_2423_) == 0)
{
lean_object* v_a_2424_; lean_object* v___x_2426_; uint8_t v_isShared_2427_; uint8_t v_isSharedCheck_2432_; 
v_a_2424_ = lean_ctor_get(v___x_2423_, 0);
v_isSharedCheck_2432_ = !lean_is_exclusive(v___x_2423_);
if (v_isSharedCheck_2432_ == 0)
{
v___x_2426_ = v___x_2423_;
v_isShared_2427_ = v_isSharedCheck_2432_;
goto v_resetjp_2425_;
}
else
{
lean_inc(v_a_2424_);
lean_dec(v___x_2423_);
v___x_2426_ = lean_box(0);
v_isShared_2427_ = v_isSharedCheck_2432_;
goto v_resetjp_2425_;
}
v_resetjp_2425_:
{
lean_object* v___x_2428_; lean_object* v___x_2430_; 
v___x_2428_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2428_, 0, v_a_2417_);
lean_ctor_set(v___x_2428_, 1, v_a_2424_);
if (v_isShared_2427_ == 0)
{
lean_ctor_set(v___x_2426_, 0, v___x_2428_);
v___x_2430_ = v___x_2426_;
goto v_reusejp_2429_;
}
else
{
lean_object* v_reuseFailAlloc_2431_; 
v_reuseFailAlloc_2431_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2431_, 0, v___x_2428_);
v___x_2430_ = v_reuseFailAlloc_2431_;
goto v_reusejp_2429_;
}
v_reusejp_2429_:
{
return v___x_2430_;
}
}
}
else
{
lean_object* v_a_2433_; lean_object* v___x_2435_; uint8_t v_isShared_2436_; uint8_t v_isSharedCheck_2440_; 
lean_dec_ref(v_a_2417_);
v_a_2433_ = lean_ctor_get(v___x_2423_, 0);
v_isSharedCheck_2440_ = !lean_is_exclusive(v___x_2423_);
if (v_isSharedCheck_2440_ == 0)
{
v___x_2435_ = v___x_2423_;
v_isShared_2436_ = v_isSharedCheck_2440_;
goto v_resetjp_2434_;
}
else
{
lean_inc(v_a_2433_);
lean_dec(v___x_2423_);
v___x_2435_ = lean_box(0);
v_isShared_2436_ = v_isSharedCheck_2440_;
goto v_resetjp_2434_;
}
v_resetjp_2434_:
{
lean_object* v___x_2438_; 
if (v_isShared_2436_ == 0)
{
v___x_2438_ = v___x_2435_;
goto v_reusejp_2437_;
}
else
{
lean_object* v_reuseFailAlloc_2439_; 
v_reuseFailAlloc_2439_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2439_, 0, v_a_2433_);
v___x_2438_ = v_reuseFailAlloc_2439_;
goto v_reusejp_2437_;
}
v_reusejp_2437_:
{
return v___x_2438_;
}
}
}
}
v___jp_2441_:
{
lean_object* v___x_2444_; 
v___x_2444_ = lean_alloc_ctor(0, 0, 1);
lean_ctor_set_uint8(v___x_2444_, 0, v___y_2443_);
v___y_2416_ = v___y_2442_;
v_a_2417_ = v___x_2444_;
goto v___jp_2415_;
}
v___jp_2448_:
{
lean_object* v___x_2472_; lean_object* v___x_2473_; lean_object* v___x_2474_; lean_object* v___x_2475_; lean_object* v___x_2476_; 
v___x_2472_ = l_Lean_maxRecDepth;
v___x_2473_ = l_Lean_Option_get___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__2(v___y_2449_, v___x_2472_);
lean_inc_ref(v___y_2449_);
v___x_2474_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_2474_, 0, v_fileName_2456_);
lean_ctor_set(v___x_2474_, 1, v_fileMap_2457_);
lean_ctor_set(v___x_2474_, 2, v___y_2449_);
lean_ctor_set(v___x_2474_, 3, v___x_2473_);
lean_ctor_set(v___x_2474_, 4, v_currNamespace_2458_);
lean_ctor_set(v___x_2474_, 5, v_openDecls_2459_);
lean_ctor_set(v___x_2474_, 6, v_initHeartbeats_2460_);
lean_ctor_set(v___x_2474_, 7, v_maxHeartbeats_2461_);
lean_ctor_set(v___x_2474_, 8, v_quotContext_2462_);
lean_ctor_set(v___x_2474_, 9, v_currMacroScope_2463_);
lean_ctor_set(v___x_2474_, 10, v_cancelTk_x3f_2464_);
lean_ctor_set(v___x_2474_, 11, v_inheritedTraceOptions_2465_);
v___x_2475_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2475_, 0, v___x_2474_);
lean_ctor_set(v___x_2475_, 1, v_currRecDepth_2466_);
lean_ctor_set(v___x_2475_, 2, v_ref_2467_);
lean_ctor_set_uint16(v___x_2475_, sizeof(void*)*3, v___y_2453_);
lean_ctor_set_uint8(v___x_2475_, sizeof(void*)*3 + 2, v_suppressElabErrors_2468_);
lean_ctor_set_uint8(v___x_2475_, sizeof(void*)*3 + 3, v_checkDeprecated_2469_);
lean_ctor_set_uint8(v___x_2475_, sizeof(void*)*3 + 4, v_isRecordingDeps_2470_);
v___x_2476_ = l_Lean_Doc_DeferredCheck_run(v___y_2452_, v___f_2447_, v___x_2475_, v___y_2471_);
if (lean_ptr_tag(v___x_2476_) == 0)
{
lean_object* v_a_2477_; uint8_t v___x_2478_; uint8_t v___x_2479_; 
v_a_2477_ = lean_ctor_get(v___x_2476_, 0);
lean_inc(v_a_2477_);
lean_dec_ref_known(v___x_2476_, 1);
v___x_2478_ = 1;
v___x_2479_ = l_Lake_BuiltinLint_instBEqMode_beq(v_mode_2446_, v___x_2478_);
if (v___x_2479_ == 0)
{
lean_object* v___x_2480_; size_t v_sz_2481_; size_t v___x_2482_; lean_object* v___x_2483_; 
lean_dec(v___y_2471_);
v___x_2480_ = lean_box(0);
v_sz_2481_ = lean_array_size(v_a_2477_);
v___x_2482_ = ((size_t)0ULL);
v___x_2483_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___redArg(v_sp_2384_, v___y_2451_, v_a_2477_, v_sz_2481_, v___x_2482_, v___x_2480_, v___x_2475_);
lean_dec_ref_known(v___x_2475_, 3);
if (lean_ptr_tag(v___x_2483_) == 0)
{
lean_object* v___x_2484_; uint8_t v___x_2485_; 
lean_dec_ref_known(v___x_2483_, 1);
v___x_2484_ = lean_array_get_size(v_a_2477_);
lean_dec(v_a_2477_);
v___x_2485_ = lean_nat_dec_eq(v___x_2484_, v___y_2455_);
lean_dec(v___y_2455_);
if (v___x_2485_ == 0)
{
v___y_2442_ = v___y_2450_;
v___y_2443_ = v___y_2451_;
goto v___jp_2441_;
}
else
{
v___y_2442_ = v___y_2450_;
v___y_2443_ = v___x_2479_;
goto v___jp_2441_;
}
}
else
{
lean_object* v_a_2486_; 
lean_dec(v_a_2477_);
lean_dec(v___y_2455_);
lean_dec(v___y_2450_);
lean_dec(v_docCheckedModules_2387_);
lean_dec(v_pkgRoot_2386_);
lean_dec_ref(v_env_2385_);
v_a_2486_ = lean_ctor_get(v___x_2483_, 0);
lean_inc(v_a_2486_);
lean_dec_ref_known(v___x_2483_, 1);
v___y_2398_ = v___y_2451_;
v_a_2399_ = v_a_2486_;
goto v___jp_2397_;
}
}
else
{
lean_object* v___x_2487_; lean_object* v___x_2488_; lean_object* v___x_2489_; size_t v_sz_2490_; size_t v___x_2491_; lean_object* v___x_2492_; 
v___x_2487_ = lean_mk_empty_array_with_capacity(v___y_2455_);
lean_dec(v___y_2455_);
v___x_2488_ = lean_box(v___y_2454_);
v___x_2489_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2489_, 0, v___x_2487_);
lean_ctor_set(v___x_2489_, 1, v___x_2488_);
v_sz_2490_ = lean_array_size(v_a_2477_);
v___x_2491_ = ((size_t)0ULL);
v___x_2492_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4(v___x_2479_, v_sp_2384_, v_a_2477_, v_sz_2490_, v___x_2491_, v___x_2489_, v___x_2475_, v___y_2471_);
lean_dec(v___y_2471_);
lean_dec_ref_known(v___x_2475_, 3);
lean_dec(v_a_2477_);
if (lean_ptr_tag(v___x_2492_) == 0)
{
lean_object* v_a_2493_; lean_object* v_fst_2494_; lean_object* v_snd_2495_; lean_object* v___x_2496_; uint8_t v___x_2497_; 
v_a_2493_ = lean_ctor_get(v___x_2492_, 0);
lean_inc(v_a_2493_);
lean_dec_ref_known(v___x_2492_, 1);
v_fst_2494_ = lean_ctor_get(v_a_2493_, 0);
lean_inc(v_fst_2494_);
v_snd_2495_ = lean_ctor_get(v_a_2493_, 1);
lean_inc(v_snd_2495_);
lean_dec(v_a_2493_);
v___x_2496_ = lean_alloc_ctor(1, 1, 1);
lean_ctor_set(v___x_2496_, 0, v_fst_2494_);
v___x_2497_ = lean_unbox(v_snd_2495_);
lean_dec(v_snd_2495_);
lean_ctor_set_uint8(v___x_2496_, sizeof(void*)*1, v___x_2497_);
v___y_2416_ = v___y_2450_;
v_a_2417_ = v___x_2496_;
goto v___jp_2415_;
}
else
{
lean_object* v_a_2498_; 
lean_dec(v___y_2450_);
lean_dec(v_docCheckedModules_2387_);
lean_dec(v_pkgRoot_2386_);
lean_dec_ref(v_env_2385_);
v_a_2498_ = lean_ctor_get(v___x_2492_, 0);
lean_inc(v_a_2498_);
lean_dec_ref_known(v___x_2492_, 1);
v___y_2398_ = v___y_2451_;
v_a_2399_ = v_a_2498_;
goto v___jp_2397_;
}
}
}
else
{
lean_object* v_a_2499_; 
lean_dec_ref_known(v___x_2475_, 3);
lean_dec(v___y_2471_);
lean_dec(v___y_2455_);
lean_dec(v___y_2450_);
lean_dec(v_docCheckedModules_2387_);
lean_dec(v_pkgRoot_2386_);
lean_dec_ref(v_env_2385_);
lean_dec(v_sp_2384_);
v_a_2499_ = lean_ctor_get(v___x_2476_, 0);
lean_inc(v_a_2499_);
lean_dec_ref_known(v___x_2476_, 1);
v___y_2398_ = v___y_2451_;
v_a_2399_ = v_a_2499_;
goto v___jp_2397_;
}
}
v___jp_2500_:
{
lean_object* v___x_2511_; lean_object* v_env_2512_; lean_object* v_nextMacroScope_2513_; lean_object* v_ngen_2514_; lean_object* v_auxDeclNGen_2515_; lean_object* v_traceState_2516_; lean_object* v_recordedDeps_2517_; lean_object* v_messages_2518_; lean_object* v_infoState_2519_; lean_object* v_snapshotTasks_2520_; lean_object* v___x_2522_; uint8_t v_isShared_2523_; uint8_t v_isSharedCheck_2545_; 
v___x_2511_ = lean_st_ref_take(v___y_2503_);
v_env_2512_ = lean_ctor_get(v___x_2511_, 0);
v_nextMacroScope_2513_ = lean_ctor_get(v___x_2511_, 1);
v_ngen_2514_ = lean_ctor_get(v___x_2511_, 2);
v_auxDeclNGen_2515_ = lean_ctor_get(v___x_2511_, 3);
v_traceState_2516_ = lean_ctor_get(v___x_2511_, 4);
v_recordedDeps_2517_ = lean_ctor_get(v___x_2511_, 6);
v_messages_2518_ = lean_ctor_get(v___x_2511_, 7);
v_infoState_2519_ = lean_ctor_get(v___x_2511_, 8);
v_snapshotTasks_2520_ = lean_ctor_get(v___x_2511_, 9);
v_isSharedCheck_2545_ = !lean_is_exclusive(v___x_2511_);
if (v_isSharedCheck_2545_ == 0)
{
lean_object* v_unused_2546_; 
v_unused_2546_ = lean_ctor_get(v___x_2511_, 5);
lean_dec(v_unused_2546_);
v___x_2522_ = v___x_2511_;
v_isShared_2523_ = v_isSharedCheck_2545_;
goto v_resetjp_2521_;
}
else
{
lean_inc(v_snapshotTasks_2520_);
lean_inc(v_infoState_2519_);
lean_inc(v_messages_2518_);
lean_inc(v_recordedDeps_2517_);
lean_inc(v_traceState_2516_);
lean_inc(v_auxDeclNGen_2515_);
lean_inc(v_ngen_2514_);
lean_inc(v_nextMacroScope_2513_);
lean_inc(v_env_2512_);
lean_dec(v___x_2511_);
v___x_2522_ = lean_box(0);
v_isShared_2523_ = v_isSharedCheck_2545_;
goto v_resetjp_2521_;
}
v_resetjp_2521_:
{
lean_object* v___x_2524_; lean_object* v___x_2526_; 
v___x_2524_ = l_Lean_Kernel_enableDiag(v_env_2512_, v___y_2510_);
lean_inc_ref(v___y_2509_);
if (v_isShared_2523_ == 0)
{
lean_ctor_set(v___x_2522_, 5, v___y_2509_);
lean_ctor_set(v___x_2522_, 0, v___x_2524_);
v___x_2526_ = v___x_2522_;
goto v_reusejp_2525_;
}
else
{
lean_object* v_reuseFailAlloc_2544_; 
v_reuseFailAlloc_2544_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2544_, 0, v___x_2524_);
lean_ctor_set(v_reuseFailAlloc_2544_, 1, v_nextMacroScope_2513_);
lean_ctor_set(v_reuseFailAlloc_2544_, 2, v_ngen_2514_);
lean_ctor_set(v_reuseFailAlloc_2544_, 3, v_auxDeclNGen_2515_);
lean_ctor_set(v_reuseFailAlloc_2544_, 4, v_traceState_2516_);
lean_ctor_set(v_reuseFailAlloc_2544_, 5, v___y_2509_);
lean_ctor_set(v_reuseFailAlloc_2544_, 6, v_recordedDeps_2517_);
lean_ctor_set(v_reuseFailAlloc_2544_, 7, v_messages_2518_);
lean_ctor_set(v_reuseFailAlloc_2544_, 8, v_infoState_2519_);
lean_ctor_set(v_reuseFailAlloc_2544_, 9, v_snapshotTasks_2520_);
v___x_2526_ = v_reuseFailAlloc_2544_;
goto v_reusejp_2525_;
}
v_reusejp_2525_:
{
lean_object* v___x_2527_; lean_object* v_toCold_2528_; lean_object* v_currRecDepth_2529_; lean_object* v_ref_2530_; uint8_t v_suppressElabErrors_2531_; uint8_t v_checkDeprecated_2532_; uint8_t v_isRecordingDeps_2533_; lean_object* v_fileName_2534_; lean_object* v_fileMap_2535_; lean_object* v_currNamespace_2536_; lean_object* v_openDecls_2537_; lean_object* v_initHeartbeats_2538_; lean_object* v_maxHeartbeats_2539_; lean_object* v_quotContext_2540_; lean_object* v_currMacroScope_2541_; lean_object* v_cancelTk_x3f_2542_; lean_object* v_inheritedTraceOptions_2543_; 
v___x_2527_ = lean_st_ref_put(v___y_2503_, v___x_2526_);
v_toCold_2528_ = lean_ctor_get(v___y_2502_, 0);
lean_inc_ref(v_toCold_2528_);
v_currRecDepth_2529_ = lean_ctor_get(v___y_2502_, 1);
lean_inc(v_currRecDepth_2529_);
v_ref_2530_ = lean_ctor_get(v___y_2502_, 2);
lean_inc(v_ref_2530_);
v_suppressElabErrors_2531_ = lean_ctor_get_uint8(v___y_2502_, sizeof(void*)*3 + 2);
v_checkDeprecated_2532_ = lean_ctor_get_uint8(v___y_2502_, sizeof(void*)*3 + 3);
v_isRecordingDeps_2533_ = lean_ctor_get_uint8(v___y_2502_, sizeof(void*)*3 + 4);
lean_dec_ref(v___y_2502_);
v_fileName_2534_ = lean_ctor_get(v_toCold_2528_, 0);
lean_inc_ref(v_fileName_2534_);
v_fileMap_2535_ = lean_ctor_get(v_toCold_2528_, 1);
lean_inc_ref(v_fileMap_2535_);
v_currNamespace_2536_ = lean_ctor_get(v_toCold_2528_, 4);
lean_inc(v_currNamespace_2536_);
v_openDecls_2537_ = lean_ctor_get(v_toCold_2528_, 5);
lean_inc(v_openDecls_2537_);
v_initHeartbeats_2538_ = lean_ctor_get(v_toCold_2528_, 6);
lean_inc(v_initHeartbeats_2538_);
v_maxHeartbeats_2539_ = lean_ctor_get(v_toCold_2528_, 7);
lean_inc(v_maxHeartbeats_2539_);
v_quotContext_2540_ = lean_ctor_get(v_toCold_2528_, 8);
lean_inc(v_quotContext_2540_);
v_currMacroScope_2541_ = lean_ctor_get(v_toCold_2528_, 9);
lean_inc(v_currMacroScope_2541_);
v_cancelTk_x3f_2542_ = lean_ctor_get(v_toCold_2528_, 10);
lean_inc(v_cancelTk_x3f_2542_);
v_inheritedTraceOptions_2543_ = lean_ctor_get(v_toCold_2528_, 11);
lean_inc_ref(v_inheritedTraceOptions_2543_);
lean_dec_ref(v_toCold_2528_);
lean_inc(v___y_2503_);
v___y_2449_ = v___y_2501_;
v___y_2450_ = v___y_2503_;
v___y_2451_ = v___y_2504_;
v___y_2452_ = v___y_2505_;
v___y_2453_ = v___y_2506_;
v___y_2454_ = v___y_2507_;
v___y_2455_ = v___y_2508_;
v_fileName_2456_ = v_fileName_2534_;
v_fileMap_2457_ = v_fileMap_2535_;
v_currNamespace_2458_ = v_currNamespace_2536_;
v_openDecls_2459_ = v_openDecls_2537_;
v_initHeartbeats_2460_ = v_initHeartbeats_2538_;
v_maxHeartbeats_2461_ = v_maxHeartbeats_2539_;
v_quotContext_2462_ = v_quotContext_2540_;
v_currMacroScope_2463_ = v_currMacroScope_2541_;
v_cancelTk_x3f_2464_ = v_cancelTk_x3f_2542_;
v_inheritedTraceOptions_2465_ = v_inheritedTraceOptions_2543_;
v_currRecDepth_2466_ = v_currRecDepth_2529_;
v_ref_2467_ = v_ref_2530_;
v_suppressElabErrors_2468_ = v_suppressElabErrors_2531_;
v_checkDeprecated_2469_ = v_checkDeprecated_2532_;
v_isRecordingDeps_2470_ = v_isRecordingDeps_2533_;
v___y_2471_ = v___y_2503_;
goto v___jp_2448_;
}
}
}
v___jp_2547_:
{
if (v___y_2548_ == 0)
{
uint8_t v___x_2549_; uint8_t v___x_2550_; 
lean_dec(v_pkgRoot_2386_);
lean_dec_ref(v_env_2385_);
lean_dec(v_sp_2384_);
v___x_2549_ = 1;
v___x_2550_ = l_Lake_BuiltinLint_instBEqMode_beq(v_mode_2446_, v___x_2549_);
if (v___x_2550_ == 0)
{
lean_object* v___x_2551_; 
v___x_2551_ = lean_alloc_ctor(0, 0, 1);
lean_ctor_set_uint8(v___x_2551_, 0, v___x_2550_);
v___y_2390_ = v___x_2551_;
goto v___jp_2389_;
}
else
{
lean_object* v___x_2552_; lean_object* v___x_2553_; 
v___x_2552_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__4));
v___x_2553_ = lean_alloc_ctor(1, 1, 1);
lean_ctor_set(v___x_2553_, 0, v___x_2552_);
lean_ctor_set_uint8(v___x_2553_, sizeof(void*)*1, v___y_2548_);
v___y_2390_ = v___x_2553_;
goto v___jp_2389_;
}
}
else
{
lean_object* v___x_2554_; lean_object* v___f_2555_; lean_object* v___x_2556_; lean_object* v___x_2557_; lean_object* v___x_2558_; lean_object* v___x_2559_; lean_object* v___x_2560_; lean_object* v___x_2561_; lean_object* v___x_2562_; lean_object* v___x_2563_; lean_object* v___x_2564_; lean_object* v___x_2565_; lean_object* v___x_2566_; uint16_t v___x_2567_; uint8_t v___x_2568_; uint8_t v___x_2569_; lean_object* v___x_2570_; lean_object* v___x_2571_; lean_object* v___x_2572_; lean_object* v___x_2573_; lean_object* v___x_2574_; lean_object* v___x_2575_; lean_object* v___x_2576_; lean_object* v___x_2577_; lean_object* v___x_2578_; lean_object* v___x_2579_; lean_object* v___x_2580_; lean_object* v___x_2581_; lean_object* v___x_2582_; lean_object* v___x_2583_; lean_object* v___x_2584_; lean_object* v___x_2585_; lean_object* v___x_2586_; lean_object* v_env_2587_; uint8_t v___x_2588_; uint8_t v___x_2589_; 
v___x_2554_ = lean_box(v___y_2548_);
lean_inc(v_docCheckedModules_2387_);
lean_inc(v_pkgRoot_2386_);
v___f_2555_ = lean_alloc_closure((void*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___lam__1___boxed), 4, 3);
lean_closure_set(v___f_2555_, 0, v_pkgRoot_2386_);
lean_closure_set(v___f_2555_, 1, v_docCheckedModules_2387_);
lean_closure_set(v___f_2555_, 2, v___x_2554_);
v___x_2556_ = ((lean_object*)(l_Lake_BuiltinLint_instInhabitedExceptionRecord_default___closed__0));
v___x_2557_ = l_Lean_instInhabitedFileMap_default;
v___x_2558_ = l_Lean_Options_empty;
v___x_2559_ = lean_unsigned_to_nat(1000u);
v___x_2560_ = lean_box(0);
v___x_2561_ = lean_box(0);
v___x_2562_ = lean_unsigned_to_nat(0u);
v___x_2563_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__5, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__5_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__5);
v___x_2564_ = l_Lean_firstFrontendMacroScope;
v___x_2565_ = lean_box(0);
v___x_2566_ = lean_box(0);
v___x_2567_ = lean_uint16_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__6, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__6_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__6);
v___x_2568_ = 0;
v___x_2569_ = 0;
v___x_2570_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__7, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__7_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__7);
v___x_2571_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__10));
v___x_2572_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__11));
v___x_2573_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__14, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__14_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__14);
v___x_2574_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__17, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__17_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__17);
v___x_2575_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__6___closed__0));
v___x_2576_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__18, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__18_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__18);
v___x_2577_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__19, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__19_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__19);
v___x_2578_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__20, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__20_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__20);
lean_inc_ref(v_env_2385_);
v___x_2579_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_2579_, 0, v_env_2385_);
lean_ctor_set(v___x_2579_, 1, v___x_2570_);
lean_ctor_set(v___x_2579_, 2, v___x_2571_);
lean_ctor_set(v___x_2579_, 3, v___x_2572_);
lean_ctor_set(v___x_2579_, 4, v___x_2573_);
lean_ctor_set(v___x_2579_, 5, v___x_2574_);
lean_ctor_set(v___x_2579_, 6, v___x_2576_);
lean_ctor_set(v___x_2579_, 7, v___x_2577_);
lean_ctor_set(v___x_2579_, 8, v___x_2578_);
lean_ctor_set(v___x_2579_, 9, v___x_2575_);
v___x_2580_ = lean_io_get_num_heartbeats();
v___x_2581_ = lean_st_mk_ref(v___x_2579_);
v___x_2582_ = l_Lean_inheritedTraceOptions;
v___x_2583_ = lean_st_ref_get(v___x_2582_);
lean_inc(v___x_2583_);
lean_inc(v___x_2580_);
v___x_2584_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_2584_, 0, v___x_2556_);
lean_ctor_set(v___x_2584_, 1, v___x_2557_);
lean_ctor_set(v___x_2584_, 2, v___x_2558_);
lean_ctor_set(v___x_2584_, 3, v___x_2559_);
lean_ctor_set(v___x_2584_, 4, v___x_2560_);
lean_ctor_set(v___x_2584_, 5, v___x_2561_);
lean_ctor_set(v___x_2584_, 6, v___x_2580_);
lean_ctor_set(v___x_2584_, 7, v___x_2563_);
lean_ctor_set(v___x_2584_, 8, v___x_2560_);
lean_ctor_set(v___x_2584_, 9, v___x_2564_);
lean_ctor_set(v___x_2584_, 10, v___x_2565_);
lean_ctor_set(v___x_2584_, 11, v___x_2583_);
v___x_2585_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2585_, 0, v___x_2584_);
lean_ctor_set(v___x_2585_, 1, v___x_2562_);
lean_ctor_set(v___x_2585_, 2, v___x_2566_);
lean_ctor_set_uint16(v___x_2585_, sizeof(void*)*3, v___x_2567_);
lean_ctor_set_uint8(v___x_2585_, sizeof(void*)*3 + 2, v___x_2568_);
lean_ctor_set_uint8(v___x_2585_, sizeof(void*)*3 + 3, v___x_2569_);
lean_ctor_set_uint8(v___x_2585_, sizeof(void*)*3 + 4, v___x_2568_);
v___x_2586_ = lean_st_ref_get(v___x_2581_);
v_env_2587_ = lean_ctor_get(v___x_2586_, 0);
lean_inc_ref(v_env_2587_);
lean_dec(v___x_2586_);
v___x_2588_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_2587_);
lean_dec_ref(v_env_2587_);
v___x_2589_ = lean_uint8_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__22, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__22_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__22);
if (v___x_2589_ == 0)
{
if (v___x_2588_ == 0)
{
lean_dec(v___x_2583_);
lean_dec(v___x_2580_);
v___y_2501_ = v___x_2558_;
v___y_2502_ = v___x_2585_;
v___y_2503_ = v___x_2581_;
v___y_2504_ = v___y_2548_;
v___y_2505_ = v___f_2555_;
v___y_2506_ = v___x_2567_;
v___y_2507_ = v___x_2568_;
v___y_2508_ = v___x_2562_;
v___y_2509_ = v___x_2574_;
v___y_2510_ = v___y_2548_;
goto v___jp_2500_;
}
else
{
lean_dec_ref_known(v___x_2585_, 3);
lean_inc(v___x_2581_);
v___y_2449_ = v___x_2558_;
v___y_2450_ = v___x_2581_;
v___y_2451_ = v___y_2548_;
v___y_2452_ = v___f_2555_;
v___y_2453_ = v___x_2567_;
v___y_2454_ = v___x_2568_;
v___y_2455_ = v___x_2562_;
v_fileName_2456_ = v___x_2556_;
v_fileMap_2457_ = v___x_2557_;
v_currNamespace_2458_ = v___x_2560_;
v_openDecls_2459_ = v___x_2561_;
v_initHeartbeats_2460_ = v___x_2580_;
v_maxHeartbeats_2461_ = v___x_2563_;
v_quotContext_2462_ = v___x_2560_;
v_currMacroScope_2463_ = v___x_2564_;
v_cancelTk_x3f_2464_ = v___x_2565_;
v_inheritedTraceOptions_2465_ = v___x_2583_;
v_currRecDepth_2466_ = v___x_2562_;
v_ref_2467_ = v___x_2566_;
v_suppressElabErrors_2468_ = v___x_2568_;
v_checkDeprecated_2469_ = v___x_2569_;
v_isRecordingDeps_2470_ = v___x_2568_;
v___y_2471_ = v___x_2581_;
goto v___jp_2448_;
}
}
else
{
if (v___x_2588_ == 0)
{
lean_dec_ref_known(v___x_2585_, 3);
lean_inc(v___x_2581_);
v___y_2449_ = v___x_2558_;
v___y_2450_ = v___x_2581_;
v___y_2451_ = v___y_2548_;
v___y_2452_ = v___f_2555_;
v___y_2453_ = v___x_2567_;
v___y_2454_ = v___x_2568_;
v___y_2455_ = v___x_2562_;
v_fileName_2456_ = v___x_2556_;
v_fileMap_2457_ = v___x_2557_;
v_currNamespace_2458_ = v___x_2560_;
v_openDecls_2459_ = v___x_2561_;
v_initHeartbeats_2460_ = v___x_2580_;
v_maxHeartbeats_2461_ = v___x_2563_;
v_quotContext_2462_ = v___x_2560_;
v_currMacroScope_2463_ = v___x_2564_;
v_cancelTk_x3f_2464_ = v___x_2565_;
v_inheritedTraceOptions_2465_ = v___x_2583_;
v_currRecDepth_2466_ = v___x_2562_;
v_ref_2467_ = v___x_2566_;
v_suppressElabErrors_2468_ = v___x_2568_;
v_checkDeprecated_2469_ = v___x_2569_;
v_isRecordingDeps_2470_ = v___x_2568_;
v___y_2471_ = v___x_2581_;
goto v___jp_2448_;
}
else
{
lean_dec(v___x_2583_);
lean_dec(v___x_2580_);
v___y_2501_ = v___x_2558_;
v___y_2502_ = v___x_2585_;
v___y_2503_ = v___x_2581_;
v___y_2504_ = v___y_2548_;
v___y_2505_ = v___f_2555_;
v___y_2506_ = v___x_2567_;
v___y_2507_ = v___x_2568_;
v___y_2508_ = v___x_2562_;
v___y_2509_ = v___x_2574_;
v___y_2510_ = v___x_2568_;
goto v___jp_2500_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___boxed(lean_object* v_args_2595_, lean_object* v_linterOpts_2596_, lean_object* v_sp_2597_, lean_object* v_env_2598_, lean_object* v_pkgRoot_2599_, lean_object* v_docCheckedModules_2600_, lean_object* v_a_2601_){
_start:
{
lean_object* v_res_2602_; 
v_res_2602_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks(v_args_2595_, v_linterOpts_2596_, v_sp_2597_, v_env_2598_, v_pkgRoot_2599_, v_docCheckedModules_2600_);
lean_dec_ref(v_linterOpts_2596_);
lean_dec_ref(v_args_2595_);
return v_res_2602_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3(lean_object* v_sp_2603_, uint8_t v___y_2604_, lean_object* v_as_2605_, size_t v_sz_2606_, size_t v_i_2607_, lean_object* v_b_2608_, lean_object* v___y_2609_, lean_object* v___y_2610_){
_start:
{
lean_object* v___x_2612_; 
v___x_2612_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___redArg(v_sp_2603_, v___y_2604_, v_as_2605_, v_sz_2606_, v_i_2607_, v_b_2608_, v___y_2609_);
return v___x_2612_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3___boxed(lean_object* v_sp_2613_, lean_object* v___y_2614_, lean_object* v_as_2615_, lean_object* v_sz_2616_, lean_object* v_i_2617_, lean_object* v_b_2618_, lean_object* v___y_2619_, lean_object* v___y_2620_, lean_object* v___y_2621_){
_start:
{
uint8_t v___y_7835__boxed_2622_; size_t v_sz_boxed_2623_; size_t v_i_boxed_2624_; lean_object* v_res_2625_; 
v___y_7835__boxed_2622_ = lean_unbox(v___y_2614_);
v_sz_boxed_2623_ = lean_unbox_usize(v_sz_2616_);
lean_dec(v_sz_2616_);
v_i_boxed_2624_ = lean_unbox_usize(v_i_2617_);
lean_dec(v_i_2617_);
v_res_2625_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__3(v_sp_2613_, v___y_7835__boxed_2622_, v_as_2615_, v_sz_boxed_2623_, v_i_boxed_2624_, v_b_2618_, v___y_2619_, v___y_2620_);
lean_dec(v___y_2620_);
lean_dec_ref(v___y_2619_);
lean_dec_ref(v_as_2615_);
return v_res_2625_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__1(lean_object* v_linterOpts_2626_, lean_object* v_as_2627_, size_t v_i_2628_, size_t v_stop_2629_, lean_object* v_b_2630_){
_start:
{
lean_object* v___y_2632_; uint8_t v___x_2636_; 
v___x_2636_ = lean_usize_dec_eq(v_i_2628_, v_stop_2629_);
if (v___x_2636_ == 0)
{
lean_object* v___x_2637_; lean_object* v_linter_2638_; uint8_t v___x_2639_; 
v___x_2637_ = lean_array_uget_borrowed(v_as_2627_, v_i_2628_);
v_linter_2638_ = lean_ctor_get(v___x_2637_, 0);
v___x_2639_ = l_Lean_Linter_isLinterEnabledByOptions(v_linter_2638_, v_linterOpts_2626_);
if (v___x_2639_ == 0)
{
v___y_2632_ = v_b_2630_;
goto v___jp_2631_;
}
else
{
lean_object* v___x_2640_; 
lean_inc(v___x_2637_);
v___x_2640_ = lean_array_push(v_b_2630_, v___x_2637_);
v___y_2632_ = v___x_2640_;
goto v___jp_2631_;
}
}
else
{
return v_b_2630_;
}
v___jp_2631_:
{
size_t v___x_2633_; size_t v___x_2634_; 
v___x_2633_ = ((size_t)1ULL);
v___x_2634_ = lean_usize_add(v_i_2628_, v___x_2633_);
v_i_2628_ = v___x_2634_;
v_b_2630_ = v___y_2632_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__1___boxed(lean_object* v_linterOpts_2641_, lean_object* v_as_2642_, lean_object* v_i_2643_, lean_object* v_stop_2644_, lean_object* v_b_2645_){
_start:
{
size_t v_i_boxed_2646_; size_t v_stop_boxed_2647_; lean_object* v_res_2648_; 
v_i_boxed_2646_ = lean_unbox_usize(v_i_2643_);
lean_dec(v_i_2643_);
v_stop_boxed_2647_ = lean_unbox_usize(v_stop_2644_);
lean_dec(v_stop_2644_);
v_res_2648_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__1(v_linterOpts_2641_, v_as_2642_, v_i_boxed_2646_, v_stop_boxed_2647_, v_b_2645_);
lean_dec_ref(v_as_2642_);
lean_dec_ref(v_linterOpts_2641_);
return v_res_2648_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__9_spec__9(lean_object* v_linterOpts_2651_, lean_object* v_as_2652_, size_t v_i_2653_, size_t v_stop_2654_, lean_object* v_b_2655_){
_start:
{
lean_object* v___y_2657_; uint8_t v___x_2661_; 
v___x_2661_ = lean_usize_dec_eq(v_i_2653_, v_stop_2654_);
if (v___x_2661_ == 0)
{
lean_object* v___x_2662_; lean_object* v_fst_2663_; lean_object* v_snd_2664_; lean_object* v___x_2666_; uint8_t v_isShared_2667_; uint8_t v_isSharedCheck_2684_; 
v___x_2662_ = lean_array_uget(v_as_2652_, v_i_2653_);
v_fst_2663_ = lean_ctor_get(v___x_2662_, 0);
v_snd_2664_ = lean_ctor_get(v___x_2662_, 1);
v_isSharedCheck_2684_ = !lean_is_exclusive(v___x_2662_);
if (v_isSharedCheck_2684_ == 0)
{
v___x_2666_ = v___x_2662_;
v_isShared_2667_ = v_isSharedCheck_2684_;
goto v_resetjp_2665_;
}
else
{
lean_inc(v_snd_2664_);
lean_inc(v_fst_2663_);
lean_dec(v___x_2662_);
v___x_2666_ = lean_box(0);
v_isShared_2667_ = v_isSharedCheck_2684_;
goto v_resetjp_2665_;
}
v_resetjp_2665_:
{
lean_object* v___y_2669_; lean_object* v___x_2677_; lean_object* v___x_2678_; lean_object* v___x_2679_; uint8_t v___x_2680_; 
v___x_2677_ = lean_unsigned_to_nat(0u);
v___x_2678_ = lean_array_get_size(v_snd_2664_);
v___x_2679_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__9_spec__9___closed__0));
v___x_2680_ = lean_nat_dec_lt(v___x_2677_, v___x_2678_);
if (v___x_2680_ == 0)
{
lean_dec(v_snd_2664_);
v___y_2669_ = v___x_2679_;
goto v___jp_2668_;
}
else
{
size_t v___x_2681_; size_t v___x_2682_; lean_object* v___x_2683_; 
v___x_2681_ = ((size_t)0ULL);
v___x_2682_ = lean_usize_of_nat(v___x_2678_);
v___x_2683_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__1(v_linterOpts_2651_, v_snd_2664_, v___x_2681_, v___x_2682_, v___x_2679_);
lean_dec(v_snd_2664_);
v___y_2669_ = v___x_2683_;
goto v___jp_2668_;
}
v___jp_2668_:
{
lean_object* v___x_2670_; lean_object* v___x_2671_; uint8_t v___x_2672_; 
v___x_2670_ = lean_array_get_size(v___y_2669_);
v___x_2671_ = lean_unsigned_to_nat(0u);
v___x_2672_ = lean_nat_dec_eq(v___x_2670_, v___x_2671_);
if (v___x_2672_ == 0)
{
lean_object* v___x_2674_; 
if (v_isShared_2667_ == 0)
{
lean_ctor_set(v___x_2666_, 1, v___y_2669_);
v___x_2674_ = v___x_2666_;
goto v_reusejp_2673_;
}
else
{
lean_object* v_reuseFailAlloc_2676_; 
v_reuseFailAlloc_2676_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2676_, 0, v_fst_2663_);
lean_ctor_set(v_reuseFailAlloc_2676_, 1, v___y_2669_);
v___x_2674_ = v_reuseFailAlloc_2676_;
goto v_reusejp_2673_;
}
v_reusejp_2673_:
{
lean_object* v___x_2675_; 
v___x_2675_ = lean_array_push(v_b_2655_, v___x_2674_);
v___y_2657_ = v___x_2675_;
goto v___jp_2656_;
}
}
else
{
lean_dec_ref(v___y_2669_);
lean_del_object(v___x_2666_);
lean_dec(v_fst_2663_);
v___y_2657_ = v_b_2655_;
goto v___jp_2656_;
}
}
}
}
else
{
return v_b_2655_;
}
v___jp_2656_:
{
size_t v___x_2658_; size_t v___x_2659_; 
v___x_2658_ = ((size_t)1ULL);
v___x_2659_ = lean_usize_add(v_i_2653_, v___x_2658_);
v_i_2653_ = v___x_2659_;
v_b_2655_ = v___y_2657_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__9_spec__9___boxed(lean_object* v_linterOpts_2685_, lean_object* v_as_2686_, lean_object* v_i_2687_, lean_object* v_stop_2688_, lean_object* v_b_2689_){
_start:
{
size_t v_i_boxed_2690_; size_t v_stop_boxed_2691_; lean_object* v_res_2692_; 
v_i_boxed_2690_ = lean_unbox_usize(v_i_2687_);
lean_dec(v_i_2687_);
v_stop_boxed_2691_ = lean_unbox_usize(v_stop_2688_);
lean_dec(v_stop_2688_);
v_res_2692_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__9_spec__9(v_linterOpts_2685_, v_as_2686_, v_i_boxed_2690_, v_stop_boxed_2691_, v_b_2689_);
lean_dec_ref(v_as_2686_);
lean_dec_ref(v_linterOpts_2685_);
return v_res_2692_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__9(lean_object* v_linterOpts_2693_, lean_object* v_as_2694_, lean_object* v_start_2695_, lean_object* v_stop_2696_){
_start:
{
lean_object* v___x_2697_; uint8_t v___x_2698_; 
v___x_2697_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_collectTextLints___closed__0));
v___x_2698_ = lean_nat_dec_lt(v_start_2695_, v_stop_2696_);
if (v___x_2698_ == 0)
{
return v___x_2697_;
}
else
{
lean_object* v___x_2699_; uint8_t v___x_2700_; 
v___x_2699_ = lean_array_get_size(v_as_2694_);
v___x_2700_ = lean_nat_dec_le(v_stop_2696_, v___x_2699_);
if (v___x_2700_ == 0)
{
uint8_t v___x_2701_; 
v___x_2701_ = lean_nat_dec_lt(v_start_2695_, v___x_2699_);
if (v___x_2701_ == 0)
{
return v___x_2697_;
}
else
{
size_t v___x_2702_; size_t v___x_2703_; lean_object* v___x_2704_; 
v___x_2702_ = lean_usize_of_nat(v_start_2695_);
v___x_2703_ = lean_usize_of_nat(v___x_2699_);
v___x_2704_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__9_spec__9(v_linterOpts_2693_, v_as_2694_, v___x_2702_, v___x_2703_, v___x_2697_);
return v___x_2704_;
}
}
else
{
size_t v___x_2705_; size_t v___x_2706_; lean_object* v___x_2707_; 
v___x_2705_ = lean_usize_of_nat(v_start_2695_);
v___x_2706_ = lean_usize_of_nat(v_stop_2696_);
v___x_2707_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__9_spec__9(v_linterOpts_2693_, v_as_2694_, v___x_2705_, v___x_2706_, v___x_2697_);
return v___x_2707_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__9___boxed(lean_object* v_linterOpts_2708_, lean_object* v_as_2709_, lean_object* v_start_2710_, lean_object* v_stop_2711_){
_start:
{
lean_object* v_res_2712_; 
v_res_2712_ = l_Array_filterMapM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__9(v_linterOpts_2708_, v_as_2709_, v_start_2710_, v_stop_2711_);
lean_dec(v_stop_2711_);
lean_dec(v_start_2710_);
lean_dec_ref(v_as_2709_);
lean_dec_ref(v_linterOpts_2708_);
return v_res_2712_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__3(lean_object* v_fst_2713_, lean_object* v_init_2714_, lean_object* v_x_2715_){
_start:
{
if (!lean_is_scalar(v_x_2715_))
{
lean_object* v_k_2717_; lean_object* v_v_2718_; lean_object* v_l_2719_; lean_object* v_r_2720_; uint8_t v_anyUnlocated_2721_; lean_object* v___x_2722_; lean_object* v_a_2723_; lean_object* v_a_2724_; lean_object* v___x_2726_; uint8_t v_isShared_2727_; uint8_t v_isSharedCheck_2737_; 
v_k_2717_ = lean_ctor_get(v_x_2715_, 1);
lean_inc(v_k_2717_);
v_v_2718_ = lean_ctor_get(v_x_2715_, 2);
lean_inc(v_v_2718_);
v_l_2719_ = lean_ctor_get(v_x_2715_, 3);
lean_inc(v_l_2719_);
v_r_2720_ = lean_ctor_get(v_x_2715_, 4);
lean_inc(v_r_2720_);
lean_dec_ref_known(v_x_2715_, 5);
v_anyUnlocated_2721_ = 1;
lean_inc(v_fst_2713_);
v___x_2722_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__3(v_fst_2713_, v_init_2714_, v_l_2719_);
v_a_2723_ = lean_ctor_get(v___x_2722_, 0);
lean_inc(v_a_2723_);
lean_dec_ref(v___x_2722_);
v_a_2724_ = lean_ctor_get(v_a_2723_, 0);
v_isSharedCheck_2737_ = !lean_is_exclusive(v_a_2723_);
if (v_isSharedCheck_2737_ == 0)
{
v___x_2726_ = v_a_2723_;
v_isShared_2727_ = v_isSharedCheck_2737_;
goto v_resetjp_2725_;
}
else
{
lean_inc(v_a_2724_);
lean_dec(v_a_2723_);
v___x_2726_ = lean_box(0);
v_isShared_2727_ = v_isSharedCheck_2737_;
goto v_resetjp_2725_;
}
v_resetjp_2725_:
{
lean_object* v___x_2728_; lean_object* v___x_2730_; 
v___x_2728_ = l_Lean_Name_toString(v_k_2717_, v_anyUnlocated_2721_);
lean_inc(v_fst_2713_);
if (v_isShared_2727_ == 0)
{
lean_ctor_set_tag(v___x_2726_, 0);
lean_ctor_set(v___x_2726_, 0, v_fst_2713_);
v___x_2730_ = v___x_2726_;
goto v_reusejp_2729_;
}
else
{
lean_object* v_reuseFailAlloc_2736_; 
v_reuseFailAlloc_2736_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2736_, 0, v_fst_2713_);
v___x_2730_ = v_reuseFailAlloc_2736_;
goto v_reusejp_2729_;
}
v_reusejp_2729_:
{
double v___x_2731_; lean_object* v___x_2732_; lean_object* v___x_2733_; lean_object* v___x_2734_; 
v___x_2731_ = lean_float_of_nat(v_v_2718_);
lean_dec(v_v_2718_);
v___x_2732_ = lean_alloc_ctor(0, 0, 8);
lean_ctor_set_float(v___x_2732_, 0, v___x_2731_);
v___x_2733_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2733_, 0, v___x_2728_);
lean_ctor_set(v___x_2733_, 1, v___x_2730_);
lean_ctor_set(v___x_2733_, 2, v___x_2732_);
v___x_2734_ = lean_array_push(v_a_2724_, v___x_2733_);
v_init_2714_ = v___x_2734_;
v_x_2715_ = v_r_2720_;
goto _start;
}
}
}
else
{
lean_object* v___x_2738_; lean_object* v___x_2739_; 
lean_dec(v_fst_2713_);
v___x_2738_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2738_, 0, v_init_2714_);
v___x_2739_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2739_, 0, v___x_2738_);
return v___x_2739_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__3___boxed(lean_object* v_fst_2740_, lean_object* v_init_2741_, lean_object* v_x_2742_, lean_object* v___y_2743_){
_start:
{
lean_object* v_res_2744_; 
v_res_2744_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__3(v_fst_2740_, v_init_2741_, v_x_2742_);
return v_res_2744_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__0___redArg(lean_object* v_t_2745_, lean_object* v_k_2746_, lean_object* v_fallback_2747_){
_start:
{
if (!lean_is_scalar(v_t_2745_))
{
lean_object* v_k_2748_; lean_object* v_v_2749_; lean_object* v_l_2750_; lean_object* v_r_2751_; uint8_t v___x_2752_; 
v_k_2748_ = lean_ctor_get(v_t_2745_, 1);
v_v_2749_ = lean_ctor_get(v_t_2745_, 2);
v_l_2750_ = lean_ctor_get(v_t_2745_, 3);
v_r_2751_ = lean_ctor_get(v_t_2745_, 4);
v___x_2752_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_2746_, v_k_2748_);
switch(v___x_2752_)
{
case 0:
{
v_t_2745_ = v_l_2750_;
goto _start;
}
case 1:
{
lean_inc(v_v_2749_);
return v_v_2749_;
}
default: 
{
v_t_2745_ = v_r_2751_;
goto _start;
}
}
}
else
{
lean_inc(v_fallback_2747_);
return v_fallback_2747_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__0___redArg___boxed(lean_object* v_t_2755_, lean_object* v_k_2756_, lean_object* v_fallback_2757_){
_start:
{
lean_object* v_res_2758_; 
v_res_2758_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__0___redArg(v_t_2755_, v_k_2756_, v_fallback_2757_);
lean_dec(v_fallback_2757_);
lean_dec(v_k_2756_);
lean_dec(v_t_2755_);
return v_res_2758_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__4(lean_object* v_as_2759_, size_t v_i_2760_, size_t v_stop_2761_, lean_object* v_b_2762_){
_start:
{
uint8_t v___x_2763_; 
v___x_2763_ = lean_usize_dec_eq(v_i_2760_, v_stop_2761_);
if (v___x_2763_ == 0)
{
lean_object* v___x_2764_; lean_object* v_linter_2765_; lean_object* v___x_2766_; lean_object* v___x_2767_; lean_object* v___x_2768_; lean_object* v___x_2769_; lean_object* v___x_2770_; size_t v___x_2771_; size_t v___x_2772_; 
v___x_2764_ = lean_array_uget_borrowed(v_as_2759_, v_i_2760_);
v_linter_2765_ = lean_ctor_get(v___x_2764_, 0);
v___x_2766_ = lean_unsigned_to_nat(0u);
v___x_2767_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__0___redArg(v_b_2762_, v_linter_2765_, v___x_2766_);
v___x_2768_ = lean_unsigned_to_nat(1u);
v___x_2769_ = lean_nat_add(v___x_2767_, v___x_2768_);
lean_dec(v___x_2767_);
lean_inc(v_linter_2765_);
v___x_2770_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_linter_2765_, v___x_2769_, v_b_2762_);
v___x_2771_ = ((size_t)1ULL);
v___x_2772_ = lean_usize_add(v_i_2760_, v___x_2771_);
v_i_2760_ = v___x_2772_;
v_b_2762_ = v___x_2770_;
goto _start;
}
else
{
return v_b_2762_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__4___boxed(lean_object* v_as_2774_, lean_object* v_i_2775_, lean_object* v_stop_2776_, lean_object* v_b_2777_){
_start:
{
size_t v_i_boxed_2778_; size_t v_stop_boxed_2779_; lean_object* v_res_2780_; 
v_i_boxed_2778_ = lean_unbox_usize(v_i_2775_);
lean_dec(v_i_2775_);
v_stop_boxed_2779_ = lean_unbox_usize(v_stop_2776_);
lean_dec(v_stop_2776_);
v_res_2780_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__4(v_as_2774_, v_i_boxed_2778_, v_stop_boxed_2779_, v_b_2777_);
lean_dec_ref(v_as_2774_);
return v_res_2780_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__8(lean_object* v_as_2781_, size_t v_sz_2782_, size_t v_i_2783_, lean_object* v_b_2784_){
_start:
{
lean_object* v_a_2787_; uint8_t v___x_2791_; 
v___x_2791_ = lean_usize_dec_lt(v_i_2783_, v_sz_2782_);
if (v___x_2791_ == 0)
{
lean_object* v___x_2792_; 
v___x_2792_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2792_, 0, v_b_2784_);
return v___x_2792_;
}
else
{
lean_object* v_a_2793_; lean_object* v_fst_2794_; lean_object* v_snd_2795_; lean_object* v___y_2797_; lean_object* v___x_2809_; lean_object* v___x_2810_; lean_object* v___x_2811_; uint8_t v___x_2812_; 
v_a_2793_ = lean_array_uget_borrowed(v_as_2781_, v_i_2783_);
v_fst_2794_ = lean_ctor_get(v_a_2793_, 0);
v_snd_2795_ = lean_ctor_get(v_a_2793_, 1);
v___x_2809_ = lean_box(1);
v___x_2810_ = lean_unsigned_to_nat(0u);
v___x_2811_ = lean_array_get_size(v_snd_2795_);
v___x_2812_ = lean_nat_dec_lt(v___x_2810_, v___x_2811_);
if (v___x_2812_ == 0)
{
v___y_2797_ = v___x_2809_;
goto v___jp_2796_;
}
else
{
size_t v___x_2813_; size_t v___x_2814_; lean_object* v___x_2815_; 
v___x_2813_ = ((size_t)0ULL);
v___x_2814_ = lean_usize_of_nat(v___x_2811_);
v___x_2815_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__4(v_snd_2795_, v___x_2813_, v___x_2814_, v___x_2809_);
v___y_2797_ = v___x_2815_;
goto v___jp_2796_;
}
v___jp_2796_:
{
lean_object* v___x_2798_; 
lean_inc(v_fst_2794_);
v___x_2798_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__3(v_fst_2794_, v_b_2784_, v___y_2797_);
if (lean_ptr_tag(v___x_2798_) == 0)
{
lean_object* v_a_2799_; lean_object* v_a_2800_; 
v_a_2799_ = lean_ctor_get(v___x_2798_, 0);
lean_inc(v_a_2799_);
lean_dec_ref_known(v___x_2798_, 1);
v_a_2800_ = lean_ctor_get(v_a_2799_, 0);
lean_inc(v_a_2800_);
lean_dec(v_a_2799_);
v_a_2787_ = v_a_2800_;
goto v___jp_2786_;
}
else
{
lean_object* v_a_2801_; lean_object* v___x_2803_; uint8_t v_isShared_2804_; uint8_t v_isSharedCheck_2808_; 
v_a_2801_ = lean_ctor_get(v___x_2798_, 0);
v_isSharedCheck_2808_ = !lean_is_exclusive(v___x_2798_);
if (v_isSharedCheck_2808_ == 0)
{
v___x_2803_ = v___x_2798_;
v_isShared_2804_ = v_isSharedCheck_2808_;
goto v_resetjp_2802_;
}
else
{
lean_inc(v_a_2801_);
lean_dec(v___x_2798_);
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
v_reuseFailAlloc_2807_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2807_, 0, v_a_2801_);
v___x_2806_ = v_reuseFailAlloc_2807_;
goto v_reusejp_2805_;
}
v_reusejp_2805_:
{
return v___x_2806_;
}
}
}
}
}
v___jp_2786_:
{
size_t v___x_2788_; size_t v___x_2789_; 
v___x_2788_ = ((size_t)1ULL);
v___x_2789_ = lean_usize_add(v_i_2783_, v___x_2788_);
v_i_2783_ = v___x_2789_;
v_b_2784_ = v_a_2787_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__8___boxed(lean_object* v_as_2816_, lean_object* v_sz_2817_, lean_object* v_i_2818_, lean_object* v_b_2819_, lean_object* v___y_2820_){
_start:
{
size_t v_sz_boxed_2821_; size_t v_i_boxed_2822_; lean_object* v_res_2823_; 
v_sz_boxed_2821_ = lean_unbox_usize(v_sz_2817_);
lean_dec(v_sz_2817_);
v_i_boxed_2822_ = lean_unbox_usize(v_i_2818_);
lean_dec(v_i_2818_);
v_res_2823_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__8(v_as_2816_, v_sz_boxed_2821_, v_i_boxed_2822_, v_b_2819_);
lean_dec_ref(v_as_2816_);
return v_res_2823_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__2(lean_object* v_fst_2827_, lean_object* v_val_2828_, lean_object* v_as_2829_, size_t v_sz_2830_, size_t v_i_2831_, lean_object* v_b_2832_){
_start:
{
lean_object* v_a_2835_; uint8_t v_anyUnlocated_2839_; 
v_anyUnlocated_2839_ = lean_usize_dec_lt(v_i_2831_, v_sz_2830_);
if (v_anyUnlocated_2839_ == 0)
{
lean_object* v___x_2840_; 
lean_dec_ref(v_val_2828_);
lean_dec(v_fst_2827_);
v___x_2840_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2840_, 0, v_b_2832_);
return v___x_2840_;
}
else
{
lean_object* v_fst_2841_; lean_object* v_snd_2842_; lean_object* v___x_2844_; uint8_t v_isShared_2845_; uint8_t v_isSharedCheck_2886_; 
v_fst_2841_ = lean_ctor_get(v_b_2832_, 0);
v_snd_2842_ = lean_ctor_get(v_b_2832_, 1);
v_isSharedCheck_2886_ = !lean_is_exclusive(v_b_2832_);
if (v_isSharedCheck_2886_ == 0)
{
v___x_2844_ = v_b_2832_;
v_isShared_2845_ = v_isSharedCheck_2886_;
goto v_resetjp_2843_;
}
else
{
lean_inc(v_snd_2842_);
lean_inc(v_fst_2841_);
lean_dec(v_b_2832_);
v___x_2844_ = lean_box(0);
v_isShared_2845_ = v_isSharedCheck_2886_;
goto v_resetjp_2843_;
}
v_resetjp_2843_:
{
lean_object* v_a_2846_; lean_object* v_position_x3f_2847_; 
v_a_2846_ = lean_array_uget(v_as_2829_, v_i_2831_);
v_position_x3f_2847_ = lean_ctor_get(v_a_2846_, 2);
if (!lean_is_scalar(v_position_x3f_2847_))
{
lean_object* v_linter_2871_; lean_object* v___x_2873_; uint8_t v_isShared_2874_; uint8_t v_isSharedCheck_2883_; 
lean_inc_ref(v_position_x3f_2847_);
v_linter_2871_ = lean_ctor_get(v_a_2846_, 0);
v_isSharedCheck_2883_ = !lean_is_exclusive(v_a_2846_);
if (v_isSharedCheck_2883_ == 0)
{
lean_object* v_unused_2884_; lean_object* v_unused_2885_; 
v_unused_2884_ = lean_ctor_get(v_a_2846_, 2);
lean_dec(v_unused_2884_);
v_unused_2885_ = lean_ctor_get(v_a_2846_, 1);
lean_dec(v_unused_2885_);
v___x_2873_ = v_a_2846_;
v_isShared_2874_ = v_isSharedCheck_2883_;
goto v_resetjp_2872_;
}
else
{
lean_inc(v_linter_2871_);
lean_dec(v_a_2846_);
v___x_2873_ = lean_box(0);
v_isShared_2874_ = v_isSharedCheck_2883_;
goto v_resetjp_2872_;
}
v_resetjp_2872_:
{
lean_object* v_val_2875_; lean_object* v___x_2877_; 
v_val_2875_ = lean_ctor_get(v_position_x3f_2847_, 0);
lean_inc(v_val_2875_);
lean_dec_ref_known(v_position_x3f_2847_, 1);
lean_inc_ref(v_val_2828_);
if (v_isShared_2874_ == 0)
{
lean_ctor_set(v___x_2873_, 2, v_linter_2871_);
lean_ctor_set(v___x_2873_, 1, v_val_2875_);
lean_ctor_set(v___x_2873_, 0, v_val_2828_);
v___x_2877_ = v___x_2873_;
goto v_reusejp_2876_;
}
else
{
lean_object* v_reuseFailAlloc_2882_; 
v_reuseFailAlloc_2882_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2882_, 0, v_val_2828_);
lean_ctor_set(v_reuseFailAlloc_2882_, 1, v_val_2875_);
lean_ctor_set(v_reuseFailAlloc_2882_, 2, v_linter_2871_);
v___x_2877_ = v_reuseFailAlloc_2882_;
goto v_reusejp_2876_;
}
v_reusejp_2876_:
{
lean_object* v___x_2878_; lean_object* v___x_2880_; 
v___x_2878_ = lean_array_push(v_fst_2841_, v___x_2877_);
if (v_isShared_2845_ == 0)
{
lean_ctor_set(v___x_2844_, 0, v___x_2878_);
v___x_2880_ = v___x_2844_;
goto v_reusejp_2879_;
}
else
{
lean_object* v_reuseFailAlloc_2881_; 
v_reuseFailAlloc_2881_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2881_, 0, v___x_2878_);
lean_ctor_set(v_reuseFailAlloc_2881_, 1, v_snd_2842_);
v___x_2880_ = v_reuseFailAlloc_2881_;
goto v_reusejp_2879_;
}
v_reusejp_2879_:
{
v_a_2835_ = v___x_2880_;
goto v___jp_2834_;
}
}
}
}
else
{
lean_object* v_linter_2848_; lean_object* v___x_2849_; lean_object* v___x_2850_; lean_object* v___x_2851_; lean_object* v___x_2852_; lean_object* v___x_2853_; lean_object* v___x_2854_; lean_object* v___x_2855_; lean_object* v___x_2856_; lean_object* v___x_2857_; lean_object* v___x_2858_; 
lean_dec(v_snd_2842_);
v_linter_2848_ = lean_ctor_get(v_a_2846_, 0);
lean_inc(v_linter_2848_);
lean_dec(v_a_2846_);
v___x_2849_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__2___closed__0));
v___x_2850_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_linter_2848_, v_anyUnlocated_2839_);
v___x_2851_ = lean_string_append(v___x_2849_, v___x_2850_);
lean_dec_ref(v___x_2850_);
v___x_2852_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__2___closed__1));
v___x_2853_ = lean_string_append(v___x_2851_, v___x_2852_);
lean_inc(v_fst_2827_);
v___x_2854_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_fst_2827_, v_anyUnlocated_2839_);
v___x_2855_ = lean_string_append(v___x_2853_, v___x_2854_);
lean_dec_ref(v___x_2854_);
v___x_2856_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__2___closed__2));
v___x_2857_ = lean_string_append(v___x_2855_, v___x_2856_);
v___x_2858_ = l_IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17(v___x_2857_);
if (lean_ptr_tag(v___x_2858_) == 0)
{
lean_object* v___x_2859_; lean_object* v___x_2861_; 
lean_dec_ref_known(v___x_2858_, 1);
v___x_2859_ = lean_box(v_anyUnlocated_2839_);
if (v_isShared_2845_ == 0)
{
lean_ctor_set(v___x_2844_, 1, v___x_2859_);
v___x_2861_ = v___x_2844_;
goto v_reusejp_2860_;
}
else
{
lean_object* v_reuseFailAlloc_2862_; 
v_reuseFailAlloc_2862_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2862_, 0, v_fst_2841_);
lean_ctor_set(v_reuseFailAlloc_2862_, 1, v___x_2859_);
v___x_2861_ = v_reuseFailAlloc_2862_;
goto v_reusejp_2860_;
}
v_reusejp_2860_:
{
v_a_2835_ = v___x_2861_;
goto v___jp_2834_;
}
}
else
{
lean_object* v_a_2863_; lean_object* v___x_2865_; uint8_t v_isShared_2866_; uint8_t v_isSharedCheck_2870_; 
lean_del_object(v___x_2844_);
lean_dec(v_fst_2841_);
lean_dec_ref(v_val_2828_);
lean_dec(v_fst_2827_);
v_a_2863_ = lean_ctor_get(v___x_2858_, 0);
v_isSharedCheck_2870_ = !lean_is_exclusive(v___x_2858_);
if (v_isSharedCheck_2870_ == 0)
{
v___x_2865_ = v___x_2858_;
v_isShared_2866_ = v_isSharedCheck_2870_;
goto v_resetjp_2864_;
}
else
{
lean_inc(v_a_2863_);
lean_dec(v___x_2858_);
v___x_2865_ = lean_box(0);
v_isShared_2866_ = v_isSharedCheck_2870_;
goto v_resetjp_2864_;
}
v_resetjp_2864_:
{
lean_object* v___x_2868_; 
if (v_isShared_2866_ == 0)
{
v___x_2868_ = v___x_2865_;
goto v_reusejp_2867_;
}
else
{
lean_object* v_reuseFailAlloc_2869_; 
v_reuseFailAlloc_2869_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2869_, 0, v_a_2863_);
v___x_2868_ = v_reuseFailAlloc_2869_;
goto v_reusejp_2867_;
}
v_reusejp_2867_:
{
return v___x_2868_;
}
}
}
}
}
}
v___jp_2834_:
{
size_t v___x_2836_; size_t v___x_2837_; 
v___x_2836_ = ((size_t)1ULL);
v___x_2837_ = lean_usize_add(v_i_2831_, v___x_2836_);
v_i_2831_ = v___x_2837_;
v_b_2832_ = v_a_2835_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__2___boxed(lean_object* v_fst_2887_, lean_object* v_val_2888_, lean_object* v_as_2889_, lean_object* v_sz_2890_, lean_object* v_i_2891_, lean_object* v_b_2892_, lean_object* v___y_2893_){
_start:
{
size_t v_sz_boxed_2894_; size_t v_i_boxed_2895_; lean_object* v_res_2896_; 
v_sz_boxed_2894_ = lean_unbox_usize(v_sz_2890_);
lean_dec(v_sz_2890_);
v_i_boxed_2895_ = lean_unbox_usize(v_i_2891_);
lean_dec(v_i_2891_);
v_res_2896_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__2(v_fst_2887_, v_val_2888_, v_as_2889_, v_sz_boxed_2894_, v_i_boxed_2895_, v_b_2892_);
lean_dec_ref(v_as_2889_);
return v_res_2896_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__7(lean_object* v_sp_2898_, lean_object* v_as_2899_, size_t v_sz_2900_, size_t v_i_2901_, lean_object* v_b_2902_){
_start:
{
lean_object* v_a_2905_; uint8_t v_anyUnlocated_2909_; 
v_anyUnlocated_2909_ = lean_usize_dec_lt(v_i_2901_, v_sz_2900_);
if (v_anyUnlocated_2909_ == 0)
{
lean_object* v___x_2910_; 
lean_dec(v_sp_2898_);
v___x_2910_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2910_, 0, v_b_2902_);
return v___x_2910_;
}
else
{
lean_object* v_a_2911_; lean_object* v_fst_2912_; lean_object* v_snd_2913_; lean_object* v_fst_2914_; lean_object* v_snd_2915_; lean_object* v___x_2917_; uint8_t v_isShared_2918_; uint8_t v_isSharedCheck_2965_; 
v_a_2911_ = lean_array_uget_borrowed(v_as_2899_, v_i_2901_);
v_fst_2912_ = lean_ctor_get(v_a_2911_, 0);
v_snd_2913_ = lean_ctor_get(v_a_2911_, 1);
v_fst_2914_ = lean_ctor_get(v_b_2902_, 0);
v_snd_2915_ = lean_ctor_get(v_b_2902_, 1);
v_isSharedCheck_2965_ = !lean_is_exclusive(v_b_2902_);
if (v_isSharedCheck_2965_ == 0)
{
v___x_2917_ = v_b_2902_;
v_isShared_2918_ = v_isSharedCheck_2965_;
goto v_resetjp_2916_;
}
else
{
lean_inc(v_snd_2915_);
lean_inc(v_fst_2914_);
lean_dec(v_b_2902_);
v___x_2917_ = lean_box(0);
v_isShared_2918_ = v_isSharedCheck_2965_;
goto v_resetjp_2916_;
}
v_resetjp_2916_:
{
lean_object* v___x_2919_; lean_object* v___x_2920_; 
v___x_2919_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__4));
lean_inc(v_fst_2912_);
lean_inc(v_sp_2898_);
v___x_2920_ = l_Lean_SearchPath_findWithExt(v_sp_2898_, v___x_2919_, v_fst_2912_);
if (lean_ptr_tag(v___x_2920_) == 0)
{
lean_object* v_a_2921_; 
v_a_2921_ = lean_ctor_get(v___x_2920_, 0);
lean_inc(v_a_2921_);
lean_dec_ref_known(v___x_2920_, 1);
if (lean_obj_tag(v_a_2921_) == 1)
{
lean_object* v_val_2922_; lean_object* v___x_2924_; 
v_val_2922_ = lean_ctor_get(v_a_2921_, 0);
lean_inc(v_val_2922_);
lean_dec_ref_known(v_a_2921_, 1);
if (v_isShared_2918_ == 0)
{
v___x_2924_ = v___x_2917_;
goto v_reusejp_2923_;
}
else
{
lean_object* v_reuseFailAlloc_2938_; 
v_reuseFailAlloc_2938_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2938_, 0, v_fst_2914_);
lean_ctor_set(v_reuseFailAlloc_2938_, 1, v_snd_2915_);
v___x_2924_ = v_reuseFailAlloc_2938_;
goto v_reusejp_2923_;
}
v_reusejp_2923_:
{
size_t v_sz_2925_; size_t v___x_2926_; lean_object* v___x_2927_; 
v_sz_2925_ = lean_array_size(v_snd_2913_);
v___x_2926_ = ((size_t)0ULL);
lean_inc(v_fst_2912_);
v___x_2927_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__2(v_fst_2912_, v_val_2922_, v_snd_2913_, v_sz_2925_, v___x_2926_, v___x_2924_);
if (lean_ptr_tag(v___x_2927_) == 0)
{
lean_object* v_a_2928_; lean_object* v_fst_2929_; lean_object* v_snd_2930_; lean_object* v___x_2932_; uint8_t v_isShared_2933_; uint8_t v_isSharedCheck_2937_; 
v_a_2928_ = lean_ctor_get(v___x_2927_, 0);
lean_inc(v_a_2928_);
lean_dec_ref_known(v___x_2927_, 1);
v_fst_2929_ = lean_ctor_get(v_a_2928_, 0);
v_snd_2930_ = lean_ctor_get(v_a_2928_, 1);
v_isSharedCheck_2937_ = !lean_is_exclusive(v_a_2928_);
if (v_isSharedCheck_2937_ == 0)
{
v___x_2932_ = v_a_2928_;
v_isShared_2933_ = v_isSharedCheck_2937_;
goto v_resetjp_2931_;
}
else
{
lean_inc(v_snd_2930_);
lean_inc(v_fst_2929_);
lean_dec(v_a_2928_);
v___x_2932_ = lean_box(0);
v_isShared_2933_ = v_isSharedCheck_2937_;
goto v_resetjp_2931_;
}
v_resetjp_2931_:
{
lean_object* v___x_2935_; 
if (v_isShared_2933_ == 0)
{
v___x_2935_ = v___x_2932_;
goto v_reusejp_2934_;
}
else
{
lean_object* v_reuseFailAlloc_2936_; 
v_reuseFailAlloc_2936_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2936_, 0, v_fst_2929_);
lean_ctor_set(v_reuseFailAlloc_2936_, 1, v_snd_2930_);
v___x_2935_ = v_reuseFailAlloc_2936_;
goto v_reusejp_2934_;
}
v_reusejp_2934_:
{
v_a_2905_ = v___x_2935_;
goto v___jp_2904_;
}
}
}
else
{
lean_dec(v_sp_2898_);
return v___x_2927_;
}
}
}
else
{
lean_object* v___x_2939_; lean_object* v___x_2940_; lean_object* v___x_2941_; lean_object* v___x_2942_; lean_object* v___x_2943_; lean_object* v___x_2944_; 
lean_dec(v_a_2921_);
lean_dec(v_snd_2915_);
v___x_2939_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__5));
lean_inc(v_fst_2912_);
v___x_2940_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_fst_2912_, v_anyUnlocated_2909_);
v___x_2941_ = lean_string_append(v___x_2939_, v___x_2940_);
lean_dec_ref(v___x_2940_);
v___x_2942_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__7___closed__0));
v___x_2943_ = lean_string_append(v___x_2941_, v___x_2942_);
v___x_2944_ = l_IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17(v___x_2943_);
if (lean_ptr_tag(v___x_2944_) == 0)
{
lean_object* v___x_2945_; lean_object* v___x_2947_; 
lean_dec_ref_known(v___x_2944_, 1);
v___x_2945_ = lean_box(v_anyUnlocated_2909_);
if (v_isShared_2918_ == 0)
{
lean_ctor_set(v___x_2917_, 1, v___x_2945_);
v___x_2947_ = v___x_2917_;
goto v_reusejp_2946_;
}
else
{
lean_object* v_reuseFailAlloc_2948_; 
v_reuseFailAlloc_2948_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2948_, 0, v_fst_2914_);
lean_ctor_set(v_reuseFailAlloc_2948_, 1, v___x_2945_);
v___x_2947_ = v_reuseFailAlloc_2948_;
goto v_reusejp_2946_;
}
v_reusejp_2946_:
{
v_a_2905_ = v___x_2947_;
goto v___jp_2904_;
}
}
else
{
lean_object* v_a_2949_; lean_object* v___x_2951_; uint8_t v_isShared_2952_; uint8_t v_isSharedCheck_2956_; 
lean_del_object(v___x_2917_);
lean_dec(v_fst_2914_);
lean_dec(v_sp_2898_);
v_a_2949_ = lean_ctor_get(v___x_2944_, 0);
v_isSharedCheck_2956_ = !lean_is_exclusive(v___x_2944_);
if (v_isSharedCheck_2956_ == 0)
{
v___x_2951_ = v___x_2944_;
v_isShared_2952_ = v_isSharedCheck_2956_;
goto v_resetjp_2950_;
}
else
{
lean_inc(v_a_2949_);
lean_dec(v___x_2944_);
v___x_2951_ = lean_box(0);
v_isShared_2952_ = v_isSharedCheck_2956_;
goto v_resetjp_2950_;
}
v_resetjp_2950_:
{
lean_object* v___x_2954_; 
if (v_isShared_2952_ == 0)
{
v___x_2954_ = v___x_2951_;
goto v_reusejp_2953_;
}
else
{
lean_object* v_reuseFailAlloc_2955_; 
v_reuseFailAlloc_2955_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2955_, 0, v_a_2949_);
v___x_2954_ = v_reuseFailAlloc_2955_;
goto v_reusejp_2953_;
}
v_reusejp_2953_:
{
return v___x_2954_;
}
}
}
}
}
else
{
lean_object* v_a_2957_; lean_object* v___x_2959_; uint8_t v_isShared_2960_; uint8_t v_isSharedCheck_2964_; 
lean_del_object(v___x_2917_);
lean_dec(v_snd_2915_);
lean_dec(v_fst_2914_);
lean_dec(v_sp_2898_);
v_a_2957_ = lean_ctor_get(v___x_2920_, 0);
v_isSharedCheck_2964_ = !lean_is_exclusive(v___x_2920_);
if (v_isSharedCheck_2964_ == 0)
{
v___x_2959_ = v___x_2920_;
v_isShared_2960_ = v_isSharedCheck_2964_;
goto v_resetjp_2958_;
}
else
{
lean_inc(v_a_2957_);
lean_dec(v___x_2920_);
v___x_2959_ = lean_box(0);
v_isShared_2960_ = v_isSharedCheck_2964_;
goto v_resetjp_2958_;
}
v_resetjp_2958_:
{
lean_object* v___x_2962_; 
if (v_isShared_2960_ == 0)
{
v___x_2962_ = v___x_2959_;
goto v_reusejp_2961_;
}
else
{
lean_object* v_reuseFailAlloc_2963_; 
v_reuseFailAlloc_2963_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2963_, 0, v_a_2957_);
v___x_2962_ = v_reuseFailAlloc_2963_;
goto v_reusejp_2961_;
}
v_reusejp_2961_:
{
return v___x_2962_;
}
}
}
}
}
v___jp_2904_:
{
size_t v___x_2906_; size_t v___x_2907_; 
v___x_2906_ = ((size_t)1ULL);
v___x_2907_ = lean_usize_add(v_i_2901_, v___x_2906_);
v_i_2901_ = v___x_2907_;
v_b_2902_ = v_a_2905_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__7___boxed(lean_object* v_sp_2966_, lean_object* v_as_2967_, lean_object* v_sz_2968_, lean_object* v_i_2969_, lean_object* v_b_2970_, lean_object* v___y_2971_){
_start:
{
size_t v_sz_boxed_2972_; size_t v_i_boxed_2973_; lean_object* v_res_2974_; 
v_sz_boxed_2972_ = lean_unbox_usize(v_sz_2968_);
lean_dec(v_sz_2968_);
v_i_boxed_2973_ = lean_unbox_usize(v_i_2969_);
lean_dec(v_i_2969_);
v_res_2974_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__7(v_sp_2966_, v_as_2967_, v_sz_boxed_2972_, v_i_boxed_2973_, v_b_2970_);
lean_dec_ref(v_as_2967_);
return v_res_2974_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__5(lean_object* v___y_2975_, lean_object* v_as_2976_, size_t v_sz_2977_, size_t v_i_2978_, lean_object* v_b_2979_){
_start:
{
uint8_t v___x_2981_; 
v___x_2981_ = lean_usize_dec_lt(v_i_2978_, v_sz_2977_);
if (v___x_2981_ == 0)
{
lean_object* v___x_2982_; 
lean_dec_ref(v___y_2975_);
v___x_2982_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2982_, 0, v_b_2979_);
return v___x_2982_;
}
else
{
lean_object* v_a_2983_; lean_object* v_message_2984_; lean_object* v_toBaseMessage_2985_; lean_object* v_kind_2986_; lean_object* v___x_2988_; uint8_t v_isShared_2989_; uint8_t v_isSharedCheck_3015_; 
v_a_2983_ = lean_array_uget_borrowed(v_as_2976_, v_i_2978_);
v_message_2984_ = lean_ctor_get(v_a_2983_, 1);
lean_inc_ref(v_message_2984_);
v_toBaseMessage_2985_ = lean_ctor_get(v_message_2984_, 0);
v_kind_2986_ = lean_ctor_get(v_message_2984_, 1);
v_isSharedCheck_3015_ = !lean_is_exclusive(v_message_2984_);
if (v_isSharedCheck_3015_ == 0)
{
v___x_2988_ = v_message_2984_;
v_isShared_2989_ = v_isSharedCheck_3015_;
goto v_resetjp_2987_;
}
else
{
lean_inc(v_kind_2986_);
lean_inc(v_toBaseMessage_2985_);
lean_dec(v_message_2984_);
v___x_2988_ = lean_box(0);
v_isShared_2989_ = v_isSharedCheck_3015_;
goto v_resetjp_2987_;
}
v_resetjp_2987_:
{
lean_object* v_pos_2990_; lean_object* v_endPos_2991_; uint8_t v_keepFullRange_2992_; uint8_t v_severity_2993_; uint8_t v_isSilent_2994_; lean_object* v_caption_2995_; lean_object* v_data_2996_; lean_object* v___x_2998_; uint8_t v_isShared_2999_; uint8_t v_isSharedCheck_3013_; 
v_pos_2990_ = lean_ctor_get(v_toBaseMessage_2985_, 1);
v_endPos_2991_ = lean_ctor_get(v_toBaseMessage_2985_, 2);
v_keepFullRange_2992_ = lean_ctor_get_uint8(v_toBaseMessage_2985_, sizeof(void*)*5);
v_severity_2993_ = lean_ctor_get_uint8(v_toBaseMessage_2985_, sizeof(void*)*5 + 1);
v_isSilent_2994_ = lean_ctor_get_uint8(v_toBaseMessage_2985_, sizeof(void*)*5 + 2);
v_caption_2995_ = lean_ctor_get(v_toBaseMessage_2985_, 3);
v_data_2996_ = lean_ctor_get(v_toBaseMessage_2985_, 4);
v_isSharedCheck_3013_ = !lean_is_exclusive(v_toBaseMessage_2985_);
if (v_isSharedCheck_3013_ == 0)
{
lean_object* v_unused_3014_; 
v_unused_3014_ = lean_ctor_get(v_toBaseMessage_2985_, 0);
lean_dec(v_unused_3014_);
v___x_2998_ = v_toBaseMessage_2985_;
v_isShared_2999_ = v_isSharedCheck_3013_;
goto v_resetjp_2997_;
}
else
{
lean_inc(v_data_2996_);
lean_inc(v_caption_2995_);
lean_inc(v_endPos_2991_);
lean_inc(v_pos_2990_);
lean_dec(v_toBaseMessage_2985_);
v___x_2998_ = lean_box(0);
v_isShared_2999_ = v_isSharedCheck_3013_;
goto v_resetjp_2997_;
}
v_resetjp_2997_:
{
lean_object* v___x_3000_; lean_object* v___x_3002_; 
v___x_3000_ = lean_box(0);
lean_inc_ref(v___y_2975_);
if (v_isShared_2999_ == 0)
{
lean_ctor_set(v___x_2998_, 0, v___y_2975_);
v___x_3002_ = v___x_2998_;
goto v_reusejp_3001_;
}
else
{
lean_object* v_reuseFailAlloc_3012_; 
v_reuseFailAlloc_3012_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v_reuseFailAlloc_3012_, 0, v___y_2975_);
lean_ctor_set(v_reuseFailAlloc_3012_, 1, v_pos_2990_);
lean_ctor_set(v_reuseFailAlloc_3012_, 2, v_endPos_2991_);
lean_ctor_set(v_reuseFailAlloc_3012_, 3, v_caption_2995_);
lean_ctor_set(v_reuseFailAlloc_3012_, 4, v_data_2996_);
lean_ctor_set_uint8(v_reuseFailAlloc_3012_, sizeof(void*)*5, v_keepFullRange_2992_);
lean_ctor_set_uint8(v_reuseFailAlloc_3012_, sizeof(void*)*5 + 1, v_severity_2993_);
lean_ctor_set_uint8(v_reuseFailAlloc_3012_, sizeof(void*)*5 + 2, v_isSilent_2994_);
v___x_3002_ = v_reuseFailAlloc_3012_;
goto v_reusejp_3001_;
}
v_reusejp_3001_:
{
lean_object* v___x_3004_; 
if (v_isShared_2989_ == 0)
{
lean_ctor_set(v___x_2988_, 0, v___x_3002_);
v___x_3004_ = v___x_2988_;
goto v_reusejp_3003_;
}
else
{
lean_object* v_reuseFailAlloc_3011_; 
v_reuseFailAlloc_3011_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3011_, 0, v___x_3002_);
lean_ctor_set(v_reuseFailAlloc_3011_, 1, v_kind_2986_);
v___x_3004_ = v_reuseFailAlloc_3011_;
goto v_reusejp_3003_;
}
v_reusejp_3003_:
{
uint8_t v___x_3005_; lean_object* v___x_3006_; lean_object* v___x_3007_; 
v___x_3005_ = 0;
v___x_3006_ = l_Lean_SerialMessage_toString(v___x_3004_, v___x_3005_);
v___x_3007_ = l_IO_print___at___00IO_println___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__13_spec__23(v___x_3006_);
if (lean_ptr_tag(v___x_3007_) == 0)
{
size_t v___x_3008_; size_t v___x_3009_; 
lean_dec_ref_known(v___x_3007_, 1);
v___x_3008_ = ((size_t)1ULL);
v___x_3009_ = lean_usize_add(v_i_2978_, v___x_3008_);
v_i_2978_ = v___x_3009_;
v_b_2979_ = v___x_3000_;
goto _start;
}
else
{
lean_dec_ref(v___y_2975_);
return v___x_3007_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__5___boxed(lean_object* v___y_3016_, lean_object* v_as_3017_, lean_object* v_sz_3018_, lean_object* v_i_3019_, lean_object* v_b_3020_, lean_object* v___y_3021_){
_start:
{
size_t v_sz_boxed_3022_; size_t v_i_boxed_3023_; lean_object* v_res_3024_; 
v_sz_boxed_3022_ = lean_unbox_usize(v_sz_3018_);
lean_dec(v_sz_3018_);
v_i_boxed_3023_ = lean_unbox_usize(v_i_3019_);
lean_dec(v_i_3019_);
v_res_3024_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__5(v___y_3016_, v_as_3017_, v_sz_boxed_3022_, v_i_boxed_3023_, v_b_3020_);
lean_dec_ref(v_as_3017_);
return v_res_3024_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__6(lean_object* v_sp_3027_, lean_object* v_as_3028_, size_t v_sz_3029_, size_t v_i_3030_, lean_object* v_b_3031_){
_start:
{
uint8_t v___x_3033_; 
v___x_3033_ = lean_usize_dec_lt(v_i_3030_, v_sz_3029_);
if (v___x_3033_ == 0)
{
lean_object* v___x_3034_; 
lean_dec(v_sp_3027_);
v___x_3034_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3034_, 0, v_b_3031_);
return v___x_3034_;
}
else
{
lean_object* v_a_3035_; lean_object* v_fst_3036_; lean_object* v_snd_3037_; lean_object* v___x_3038_; lean_object* v___x_3039_; lean_object* v___x_3040_; lean_object* v___x_3041_; lean_object* v___x_3042_; lean_object* v___x_3043_; lean_object* v___x_3044_; 
v_a_3035_ = lean_array_uget_borrowed(v_as_3028_, v_i_3030_);
v_fst_3036_ = lean_ctor_get(v_a_3035_, 0);
v_snd_3037_ = lean_ctor_get(v_a_3035_, 1);
v___x_3038_ = lean_box(0);
v___x_3039_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__6___closed__0));
lean_inc(v_fst_3036_);
v___x_3040_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_fst_3036_, v___x_3033_);
v___x_3041_ = lean_string_append(v___x_3039_, v___x_3040_);
v___x_3042_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__6___closed__1));
v___x_3043_ = lean_string_append(v___x_3041_, v___x_3042_);
v___x_3044_ = l_IO_println___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__13(v___x_3043_);
if (lean_ptr_tag(v___x_3044_) == 0)
{
lean_object* v___x_3045_; lean_object* v___x_3046_; 
lean_dec_ref_known(v___x_3044_, 1);
v___x_3045_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__4));
lean_inc(v_fst_3036_);
lean_inc(v_sp_3027_);
v___x_3046_ = l_Lean_SearchPath_findWithExt(v_sp_3027_, v___x_3045_, v_fst_3036_);
if (lean_ptr_tag(v___x_3046_) == 0)
{
lean_object* v_a_3047_; lean_object* v___y_3049_; 
v_a_3047_ = lean_ctor_get(v___x_3046_, 0);
lean_inc(v_a_3047_);
lean_dec_ref_known(v___x_3046_, 1);
if (!lean_is_scalar(v_a_3047_))
{
lean_object* v_val_3056_; 
lean_dec_ref(v___x_3040_);
v_val_3056_ = lean_ctor_get(v_a_3047_, 0);
lean_inc(v_val_3056_);
lean_dec_ref_known(v_a_3047_, 1);
v___y_3049_ = v_val_3056_;
goto v___jp_3048_;
}
else
{
v___y_3049_ = v___x_3040_;
goto v___jp_3048_;
}
v___jp_3048_:
{
size_t v_sz_3050_; size_t v___x_3051_; lean_object* v___x_3052_; 
v_sz_3050_ = lean_array_size(v_snd_3037_);
v___x_3051_ = ((size_t)0ULL);
v___x_3052_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__5(v___y_3049_, v_snd_3037_, v_sz_3050_, v___x_3051_, v___x_3038_);
if (lean_ptr_tag(v___x_3052_) == 0)
{
size_t v___x_3053_; size_t v___x_3054_; 
lean_dec_ref_known(v___x_3052_, 1);
v___x_3053_ = ((size_t)1ULL);
v___x_3054_ = lean_usize_add(v_i_3030_, v___x_3053_);
v_i_3030_ = v___x_3054_;
v_b_3031_ = v___x_3038_;
goto _start;
}
else
{
lean_dec(v_sp_3027_);
return v___x_3052_;
}
}
}
else
{
lean_object* v_a_3057_; lean_object* v___x_3059_; uint8_t v_isShared_3060_; uint8_t v_isSharedCheck_3064_; 
lean_dec_ref(v___x_3040_);
lean_dec(v_sp_3027_);
v_a_3057_ = lean_ctor_get(v___x_3046_, 0);
v_isSharedCheck_3064_ = !lean_is_exclusive(v___x_3046_);
if (v_isSharedCheck_3064_ == 0)
{
v___x_3059_ = v___x_3046_;
v_isShared_3060_ = v_isSharedCheck_3064_;
goto v_resetjp_3058_;
}
else
{
lean_inc(v_a_3057_);
lean_dec(v___x_3046_);
v___x_3059_ = lean_box(0);
v_isShared_3060_ = v_isSharedCheck_3064_;
goto v_resetjp_3058_;
}
v_resetjp_3058_:
{
lean_object* v___x_3062_; 
if (v_isShared_3060_ == 0)
{
v___x_3062_ = v___x_3059_;
goto v_reusejp_3061_;
}
else
{
lean_object* v_reuseFailAlloc_3063_; 
v_reuseFailAlloc_3063_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3063_, 0, v_a_3057_);
v___x_3062_ = v_reuseFailAlloc_3063_;
goto v_reusejp_3061_;
}
v_reusejp_3061_:
{
return v___x_3062_;
}
}
}
}
else
{
lean_dec_ref(v___x_3040_);
lean_dec(v_sp_3027_);
return v___x_3044_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__6___boxed(lean_object* v_sp_3065_, lean_object* v_as_3066_, lean_object* v_sz_3067_, lean_object* v_i_3068_, lean_object* v_b_3069_, lean_object* v___y_3070_){
_start:
{
size_t v_sz_boxed_3071_; size_t v_i_boxed_3072_; lean_object* v_res_3073_; 
v_sz_boxed_3071_ = lean_unbox_usize(v_sz_3067_);
lean_dec(v_sz_3067_);
v_i_boxed_3072_ = lean_unbox_usize(v_i_3068_);
lean_dec(v_i_3068_);
v_res_3073_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__6(v_sp_3065_, v_as_3066_, v_sz_boxed_3071_, v_i_boxed_3072_, v_b_3069_);
lean_dec_ref(v_as_3066_);
return v_res_3073_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters(lean_object* v_args_3078_, lean_object* v_linterOpts_3079_, lean_object* v_sp_3080_, lean_object* v_env_3081_, lean_object* v_mod_3082_){
_start:
{
uint8_t v_lintOnly_3084_; uint8_t v_mode_3085_; lean_object* v___y_3087_; uint8_t v___y_3088_; lean_object* v___y_3156_; lean_object* v___x_3162_; lean_object* v_textGroups_3163_; 
v_lintOnly_3084_ = lean_ctor_get_uint8(v_args_3078_, sizeof(void*)*4);
v_mode_3085_ = lean_ctor_get_uint8(v_args_3078_, sizeof(void*)*4 + 1);
v___x_3162_ = l_Lean_Name_getRoot(v_mod_3082_);
v_textGroups_3163_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_collectTextLints(v_env_3081_, v___x_3162_);
lean_dec(v___x_3162_);
if (v_lintOnly_3084_ == 0)
{
v___y_3156_ = v_textGroups_3163_;
goto v___jp_3155_;
}
else
{
lean_object* v___x_3164_; lean_object* v___x_3165_; lean_object* v___x_3166_; 
v___x_3164_ = lean_unsigned_to_nat(0u);
v___x_3165_ = lean_array_get_size(v_textGroups_3163_);
v___x_3166_ = l_Array_filterMapM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__9(v_linterOpts_3079_, v_textGroups_3163_, v___x_3164_, v___x_3165_);
lean_dec_ref(v_textGroups_3163_);
v___y_3156_ = v___x_3166_;
goto v___jp_3155_;
}
v___jp_3086_:
{
switch(v_mode_3085_)
{
case 0:
{
lean_object* v___x_3089_; size_t v_sz_3090_; size_t v___x_3091_; lean_object* v___x_3092_; 
v___x_3089_ = lean_box(0);
v_sz_3090_ = lean_array_size(v___y_3087_);
v___x_3091_ = ((size_t)0ULL);
v___x_3092_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__6(v_sp_3080_, v___y_3087_, v_sz_3090_, v___x_3091_, v___x_3089_);
lean_dec_ref(v___y_3087_);
if (lean_ptr_tag(v___x_3092_) == 0)
{
lean_object* v___x_3094_; uint8_t v_isShared_3095_; uint8_t v_isSharedCheck_3100_; 
v_isSharedCheck_3100_ = !lean_is_exclusive(v___x_3092_);
if (v_isSharedCheck_3100_ == 0)
{
lean_object* v_unused_3101_; 
v_unused_3101_ = lean_ctor_get(v___x_3092_, 0);
lean_dec(v_unused_3101_);
v___x_3094_ = v___x_3092_;
v_isShared_3095_ = v_isSharedCheck_3100_;
goto v_resetjp_3093_;
}
else
{
lean_dec(v___x_3092_);
v___x_3094_ = lean_box(0);
v_isShared_3095_ = v_isSharedCheck_3100_;
goto v_resetjp_3093_;
}
v_resetjp_3093_:
{
lean_object* v___x_3096_; lean_object* v___x_3098_; 
v___x_3096_ = lean_alloc_ctor(0, 0, 1);
lean_ctor_set_uint8(v___x_3096_, 0, v___y_3088_);
if (v_isShared_3095_ == 0)
{
lean_ctor_set(v___x_3094_, 0, v___x_3096_);
v___x_3098_ = v___x_3094_;
goto v_reusejp_3097_;
}
else
{
lean_object* v_reuseFailAlloc_3099_; 
v_reuseFailAlloc_3099_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3099_, 0, v___x_3096_);
v___x_3098_ = v_reuseFailAlloc_3099_;
goto v_reusejp_3097_;
}
v_reusejp_3097_:
{
return v___x_3098_;
}
}
}
else
{
lean_object* v_a_3102_; lean_object* v___x_3104_; uint8_t v_isShared_3105_; uint8_t v_isSharedCheck_3109_; 
v_a_3102_ = lean_ctor_get(v___x_3092_, 0);
v_isSharedCheck_3109_ = !lean_is_exclusive(v___x_3092_);
if (v_isSharedCheck_3109_ == 0)
{
v___x_3104_ = v___x_3092_;
v_isShared_3105_ = v_isSharedCheck_3109_;
goto v_resetjp_3103_;
}
else
{
lean_inc(v_a_3102_);
lean_dec(v___x_3092_);
v___x_3104_ = lean_box(0);
v_isShared_3105_ = v_isSharedCheck_3109_;
goto v_resetjp_3103_;
}
v_resetjp_3103_:
{
lean_object* v___x_3107_; 
if (v_isShared_3105_ == 0)
{
v___x_3107_ = v___x_3104_;
goto v_reusejp_3106_;
}
else
{
lean_object* v_reuseFailAlloc_3108_; 
v_reuseFailAlloc_3108_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3108_, 0, v_a_3102_);
v___x_3107_ = v_reuseFailAlloc_3108_;
goto v_reusejp_3106_;
}
v_reusejp_3106_:
{
return v___x_3107_;
}
}
}
}
case 1:
{
lean_object* v___x_3110_; size_t v_sz_3111_; size_t v___x_3112_; lean_object* v___x_3113_; 
v___x_3110_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters___closed__0));
v_sz_3111_ = lean_array_size(v___y_3087_);
v___x_3112_ = ((size_t)0ULL);
v___x_3113_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__7(v_sp_3080_, v___y_3087_, v_sz_3111_, v___x_3112_, v___x_3110_);
lean_dec_ref(v___y_3087_);
if (lean_ptr_tag(v___x_3113_) == 0)
{
lean_object* v_a_3114_; lean_object* v___x_3116_; uint8_t v_isShared_3117_; uint8_t v_isSharedCheck_3125_; 
v_a_3114_ = lean_ctor_get(v___x_3113_, 0);
v_isSharedCheck_3125_ = !lean_is_exclusive(v___x_3113_);
if (v_isSharedCheck_3125_ == 0)
{
v___x_3116_ = v___x_3113_;
v_isShared_3117_ = v_isSharedCheck_3125_;
goto v_resetjp_3115_;
}
else
{
lean_inc(v_a_3114_);
lean_dec(v___x_3113_);
v___x_3116_ = lean_box(0);
v_isShared_3117_ = v_isSharedCheck_3125_;
goto v_resetjp_3115_;
}
v_resetjp_3115_:
{
lean_object* v_fst_3118_; lean_object* v_snd_3119_; lean_object* v___x_3120_; uint8_t v___x_3121_; lean_object* v___x_3123_; 
v_fst_3118_ = lean_ctor_get(v_a_3114_, 0);
lean_inc(v_fst_3118_);
v_snd_3119_ = lean_ctor_get(v_a_3114_, 1);
lean_inc(v_snd_3119_);
lean_dec(v_a_3114_);
v___x_3120_ = lean_alloc_ctor(1, 1, 1);
lean_ctor_set(v___x_3120_, 0, v_fst_3118_);
v___x_3121_ = lean_unbox(v_snd_3119_);
lean_dec(v_snd_3119_);
lean_ctor_set_uint8(v___x_3120_, sizeof(void*)*1, v___x_3121_);
if (v_isShared_3117_ == 0)
{
lean_ctor_set(v___x_3116_, 0, v___x_3120_);
v___x_3123_ = v___x_3116_;
goto v_reusejp_3122_;
}
else
{
lean_object* v_reuseFailAlloc_3124_; 
v_reuseFailAlloc_3124_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3124_, 0, v___x_3120_);
v___x_3123_ = v_reuseFailAlloc_3124_;
goto v_reusejp_3122_;
}
v_reusejp_3122_:
{
return v___x_3123_;
}
}
}
else
{
lean_object* v_a_3126_; lean_object* v___x_3128_; uint8_t v_isShared_3129_; uint8_t v_isSharedCheck_3133_; 
v_a_3126_ = lean_ctor_get(v___x_3113_, 0);
v_isSharedCheck_3133_ = !lean_is_exclusive(v___x_3113_);
if (v_isSharedCheck_3133_ == 0)
{
v___x_3128_ = v___x_3113_;
v_isShared_3129_ = v_isSharedCheck_3133_;
goto v_resetjp_3127_;
}
else
{
lean_inc(v_a_3126_);
lean_dec(v___x_3113_);
v___x_3128_ = lean_box(0);
v_isShared_3129_ = v_isSharedCheck_3133_;
goto v_resetjp_3127_;
}
v_resetjp_3127_:
{
lean_object* v___x_3131_; 
if (v_isShared_3129_ == 0)
{
v___x_3131_ = v___x_3128_;
goto v_reusejp_3130_;
}
else
{
lean_object* v_reuseFailAlloc_3132_; 
v_reuseFailAlloc_3132_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3132_, 0, v_a_3126_);
v___x_3131_ = v_reuseFailAlloc_3132_;
goto v_reusejp_3130_;
}
v_reusejp_3130_:
{
return v___x_3131_;
}
}
}
}
default: 
{
lean_object* v_codeQualityEntries_3134_; size_t v_sz_3135_; size_t v___x_3136_; lean_object* v___x_3137_; 
lean_dec(v_sp_3080_);
v_codeQualityEntries_3134_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_collectRecordedCodeQuality___closed__0));
v_sz_3135_ = lean_array_size(v___y_3087_);
v___x_3136_ = ((size_t)0ULL);
v___x_3137_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__8(v___y_3087_, v_sz_3135_, v___x_3136_, v_codeQualityEntries_3134_);
lean_dec_ref(v___y_3087_);
if (lean_ptr_tag(v___x_3137_) == 0)
{
lean_object* v_a_3138_; lean_object* v___x_3140_; uint8_t v_isShared_3141_; uint8_t v_isSharedCheck_3146_; 
v_a_3138_ = lean_ctor_get(v___x_3137_, 0);
v_isSharedCheck_3146_ = !lean_is_exclusive(v___x_3137_);
if (v_isSharedCheck_3146_ == 0)
{
v___x_3140_ = v___x_3137_;
v_isShared_3141_ = v_isSharedCheck_3146_;
goto v_resetjp_3139_;
}
else
{
lean_inc(v_a_3138_);
lean_dec(v___x_3137_);
v___x_3140_ = lean_box(0);
v_isShared_3141_ = v_isSharedCheck_3146_;
goto v_resetjp_3139_;
}
v_resetjp_3139_:
{
lean_object* v___x_3142_; lean_object* v___x_3144_; 
v___x_3142_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_3142_, 0, v_a_3138_);
if (v_isShared_3141_ == 0)
{
lean_ctor_set(v___x_3140_, 0, v___x_3142_);
v___x_3144_ = v___x_3140_;
goto v_reusejp_3143_;
}
else
{
lean_object* v_reuseFailAlloc_3145_; 
v_reuseFailAlloc_3145_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3145_, 0, v___x_3142_);
v___x_3144_ = v_reuseFailAlloc_3145_;
goto v_reusejp_3143_;
}
v_reusejp_3143_:
{
return v___x_3144_;
}
}
}
else
{
lean_object* v_a_3147_; lean_object* v___x_3149_; uint8_t v_isShared_3150_; uint8_t v_isSharedCheck_3154_; 
v_a_3147_ = lean_ctor_get(v___x_3137_, 0);
v_isSharedCheck_3154_ = !lean_is_exclusive(v___x_3137_);
if (v_isSharedCheck_3154_ == 0)
{
v___x_3149_ = v___x_3137_;
v_isShared_3150_ = v_isSharedCheck_3154_;
goto v_resetjp_3148_;
}
else
{
lean_inc(v_a_3147_);
lean_dec(v___x_3137_);
v___x_3149_ = lean_box(0);
v_isShared_3150_ = v_isSharedCheck_3154_;
goto v_resetjp_3148_;
}
v_resetjp_3148_:
{
lean_object* v___x_3152_; 
if (v_isShared_3150_ == 0)
{
v___x_3152_ = v___x_3149_;
goto v_reusejp_3151_;
}
else
{
lean_object* v_reuseFailAlloc_3153_; 
v_reuseFailAlloc_3153_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3153_, 0, v_a_3147_);
v___x_3152_ = v_reuseFailAlloc_3153_;
goto v_reusejp_3151_;
}
v_reusejp_3151_:
{
return v___x_3152_;
}
}
}
}
}
}
v___jp_3155_:
{
lean_object* v___x_3157_; lean_object* v___x_3158_; uint8_t v___x_3159_; 
v___x_3157_ = lean_array_get_size(v___y_3156_);
v___x_3158_ = lean_unsigned_to_nat(0u);
v___x_3159_ = lean_nat_dec_eq(v___x_3157_, v___x_3158_);
if (v___x_3159_ == 0)
{
uint8_t v___x_3160_; 
v___x_3160_ = 1;
v___y_3087_ = v___y_3156_;
v___y_3088_ = v___x_3160_;
goto v___jp_3086_;
}
else
{
uint8_t v___x_3161_; 
v___x_3161_ = 0;
v___y_3087_ = v___y_3156_;
v___y_3088_ = v___x_3161_;
goto v___jp_3086_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters___boxed(lean_object* v_args_3167_, lean_object* v_linterOpts_3168_, lean_object* v_sp_3169_, lean_object* v_env_3170_, lean_object* v_mod_3171_, lean_object* v_a_3172_){
_start:
{
lean_object* v_res_3173_; 
v_res_3173_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters(v_args_3167_, v_linterOpts_3168_, v_sp_3169_, v_env_3170_, v_mod_3171_);
lean_dec(v_mod_3171_);
lean_dec_ref(v_env_3170_);
lean_dec_ref(v_linterOpts_3168_);
lean_dec_ref(v_args_3167_);
return v_res_3173_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__0(lean_object* v_00_u03b4_3174_, lean_object* v_t_3175_, lean_object* v_k_3176_, lean_object* v_fallback_3177_){
_start:
{
lean_object* v___x_3178_; 
v___x_3178_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__0___redArg(v_t_3175_, v_k_3176_, v_fallback_3177_);
return v___x_3178_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__0___boxed(lean_object* v_00_u03b4_3179_, lean_object* v_t_3180_, lean_object* v_k_3181_, lean_object* v_fallback_3182_){
_start:
{
lean_object* v_res_3183_; 
v_res_3183_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters_spec__0(v_00_u03b4_3179_, v_t_3180_, v_k_3181_, v_fallback_3182_);
lean_dec(v_fallback_3182_);
lean_dec(v_k_3181_);
lean_dec(v_t_3180_);
return v_res_3183_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___lam__0(uint8_t v___y_3184_, lean_object* v_____r_3185_, lean_object* v___y_3186_, lean_object* v___y_3187_){
_start:
{
lean_object* v___x_3189_; lean_object* v___x_3190_; 
v___x_3189_ = lean_alloc_ctor(0, 0, 1);
lean_ctor_set_uint8(v___x_3189_, 0, v___y_3184_);
v___x_3190_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3190_, 0, v___x_3189_);
return v___x_3190_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___lam__0___boxed(lean_object* v___y_3191_, lean_object* v_____r_3192_, lean_object* v___y_3193_, lean_object* v___y_3194_, lean_object* v___y_3195_){
_start:
{
uint8_t v___y_14617__boxed_3196_; lean_object* v_res_3197_; 
v___y_14617__boxed_3196_ = lean_unbox(v___y_3191_);
v_res_3197_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___lam__0(v___y_14617__boxed_3196_, v_____r_3192_, v___y_3193_, v___y_3194_);
lean_dec(v___y_3194_);
lean_dec_ref(v___y_3193_);
return v_res_3197_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__0(void){
_start:
{
lean_object* v___x_3198_; lean_object* v___x_3199_; 
v___x_3198_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__15, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__15_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__15);
v___x_3199_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3199_, 0, v___x_3198_);
return v___x_3199_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__1(void){
_start:
{
lean_object* v___x_3200_; lean_object* v___x_3201_; lean_object* v___x_3202_; 
v___x_3200_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__0);
v___x_3201_ = lean_unsigned_to_nat(0u);
v___x_3202_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_3202_, 0, v___x_3201_);
lean_ctor_set(v___x_3202_, 1, v___x_3201_);
lean_ctor_set(v___x_3202_, 2, v___x_3201_);
lean_ctor_set(v___x_3202_, 3, v___x_3201_);
lean_ctor_set(v___x_3202_, 4, v___x_3200_);
lean_ctor_set(v___x_3202_, 5, v___x_3200_);
lean_ctor_set(v___x_3202_, 6, v___x_3200_);
lean_ctor_set(v___x_3202_, 7, v___x_3200_);
lean_ctor_set(v___x_3202_, 8, v___x_3200_);
lean_ctor_set(v___x_3202_, 9, v___x_3200_);
lean_ctor_set(v___x_3202_, 10, v___x_3200_);
return v___x_3202_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__2(void){
_start:
{
lean_object* v___x_3203_; lean_object* v___x_3204_; lean_object* v___x_3205_; 
v___x_3203_ = lean_unsigned_to_nat(32u);
v___x_3204_ = lean_mk_empty_array_with_capacity(v___x_3203_);
v___x_3205_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3205_, 0, v___x_3204_);
return v___x_3205_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__3(void){
_start:
{
size_t v___x_3206_; lean_object* v___x_3207_; lean_object* v___x_3208_; lean_object* v___x_3209_; lean_object* v___x_3210_; lean_object* v___x_3211_; 
v___x_3206_ = ((size_t)5ULL);
v___x_3207_ = lean_unsigned_to_nat(0u);
v___x_3208_ = lean_unsigned_to_nat(32u);
v___x_3209_ = lean_mk_empty_array_with_capacity(v___x_3208_);
v___x_3210_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__2);
v___x_3211_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_3211_, 0, v___x_3210_);
lean_ctor_set(v___x_3211_, 1, v___x_3209_);
lean_ctor_set(v___x_3211_, 2, v___x_3207_);
lean_ctor_set(v___x_3211_, 3, v___x_3207_);
lean_ctor_set_usize(v___x_3211_, 4, v___x_3206_);
return v___x_3211_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__4(void){
_start:
{
lean_object* v___x_3212_; lean_object* v___x_3213_; lean_object* v___x_3214_; lean_object* v___x_3215_; 
v___x_3212_ = lean_box(1);
v___x_3213_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__3);
v___x_3214_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__0);
v___x_3215_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3215_, 0, v___x_3214_);
lean_ctor_set(v___x_3215_, 1, v___x_3213_);
lean_ctor_set(v___x_3215_, 2, v___x_3212_);
return v___x_3215_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18(lean_object* v_msgData_3216_, lean_object* v___y_3217_, lean_object* v___y_3218_){
_start:
{
lean_object* v___x_3220_; lean_object* v_toCold_3221_; lean_object* v_env_3222_; lean_object* v_options_3223_; uint8_t v___x_3224_; lean_object* v_env_3225_; lean_object* v___x_3226_; lean_object* v___x_3227_; lean_object* v___x_3228_; lean_object* v___x_3229_; lean_object* v___x_3230_; 
v___x_3220_ = lean_st_ref_get(v___y_3218_);
v_toCold_3221_ = lean_ctor_get(v___y_3217_, 0);
v_env_3222_ = lean_ctor_get(v___x_3220_, 0);
lean_inc_ref(v_env_3222_);
lean_dec(v___x_3220_);
v_options_3223_ = lean_ctor_get(v_toCold_3221_, 2);
v___x_3224_ = 0;
v_env_3225_ = l_Lean_Environment_setRecordingDeps(v_env_3222_, v___x_3224_);
v___x_3226_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__1);
v___x_3227_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__4);
lean_inc_ref(v_options_3223_);
v___x_3228_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3228_, 0, v_env_3225_);
lean_ctor_set(v___x_3228_, 1, v___x_3226_);
lean_ctor_set(v___x_3228_, 2, v___x_3227_);
lean_ctor_set(v___x_3228_, 3, v_options_3223_);
v___x_3229_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_3229_, 0, v___x_3228_);
lean_ctor_set(v___x_3229_, 1, v_msgData_3216_);
v___x_3230_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3230_, 0, v___x_3229_);
return v___x_3230_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___boxed(lean_object* v_msgData_3231_, lean_object* v___y_3232_, lean_object* v___y_3233_, lean_object* v___y_3234_){
_start:
{
lean_object* v_res_3235_; 
v_res_3235_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18(v_msgData_3231_, v___y_3232_, v___y_3233_);
lean_dec(v___y_3233_);
lean_dec_ref(v___y_3232_);
return v_res_3235_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17___redArg(lean_object* v_msg_3236_, lean_object* v___y_3237_, lean_object* v___y_3238_){
_start:
{
lean_object* v_ref_3240_; lean_object* v___x_3241_; lean_object* v_a_3242_; lean_object* v___x_3244_; uint8_t v_isShared_3245_; uint8_t v_isSharedCheck_3250_; 
v_ref_3240_ = lean_ctor_get(v___y_3237_, 2);
v___x_3241_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18(v_msg_3236_, v___y_3237_, v___y_3238_);
v_a_3242_ = lean_ctor_get(v___x_3241_, 0);
v_isSharedCheck_3250_ = !lean_is_exclusive(v___x_3241_);
if (v_isSharedCheck_3250_ == 0)
{
v___x_3244_ = v___x_3241_;
v_isShared_3245_ = v_isSharedCheck_3250_;
goto v_resetjp_3243_;
}
else
{
lean_inc(v_a_3242_);
lean_dec(v___x_3241_);
v___x_3244_ = lean_box(0);
v_isShared_3245_ = v_isSharedCheck_3250_;
goto v_resetjp_3243_;
}
v_resetjp_3243_:
{
lean_object* v___x_3246_; lean_object* v___x_3248_; 
lean_inc(v_ref_3240_);
v___x_3246_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3246_, 0, v_ref_3240_);
lean_ctor_set(v___x_3246_, 1, v_a_3242_);
if (v_isShared_3245_ == 0)
{
lean_ctor_set_tag(v___x_3244_, 1);
lean_ctor_set(v___x_3244_, 0, v___x_3246_);
v___x_3248_ = v___x_3244_;
goto v_reusejp_3247_;
}
else
{
lean_object* v_reuseFailAlloc_3249_; 
v_reuseFailAlloc_3249_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3249_, 0, v___x_3246_);
v___x_3248_ = v_reuseFailAlloc_3249_;
goto v_reusejp_3247_;
}
v_reusejp_3247_:
{
return v___x_3248_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17___redArg___boxed(lean_object* v_msg_3251_, lean_object* v___y_3252_, lean_object* v___y_3253_, lean_object* v___y_3254_){
_start:
{
lean_object* v_res_3255_; 
v_res_3255_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17___redArg(v_msg_3251_, v___y_3252_, v___y_3253_);
lean_dec(v___y_3253_);
lean_dec_ref(v___y_3252_);
return v_res_3255_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15___redArg(lean_object* v_ref_3256_, lean_object* v_msg_3257_, lean_object* v___y_3258_, lean_object* v___y_3259_){
_start:
{
lean_object* v_toCold_3261_; lean_object* v_currRecDepth_3262_; lean_object* v_ref_3263_; uint16_t v_optionFlags_3264_; uint8_t v_suppressElabErrors_3265_; uint8_t v_checkDeprecated_3266_; uint8_t v_isRecordingDeps_3267_; lean_object* v_ref_3268_; lean_object* v___x_3269_; lean_object* v___x_3270_; 
v_toCold_3261_ = lean_ctor_get(v___y_3258_, 0);
v_currRecDepth_3262_ = lean_ctor_get(v___y_3258_, 1);
v_ref_3263_ = lean_ctor_get(v___y_3258_, 2);
v_optionFlags_3264_ = lean_ctor_get_uint16(v___y_3258_, sizeof(void*)*3);
v_suppressElabErrors_3265_ = lean_ctor_get_uint8(v___y_3258_, sizeof(void*)*3 + 2);
v_checkDeprecated_3266_ = lean_ctor_get_uint8(v___y_3258_, sizeof(void*)*3 + 3);
v_isRecordingDeps_3267_ = lean_ctor_get_uint8(v___y_3258_, sizeof(void*)*3 + 4);
v_ref_3268_ = l_Lean_replaceRef(v_ref_3256_, v_ref_3263_);
lean_inc(v_currRecDepth_3262_);
lean_inc_ref(v_toCold_3261_);
v___x_3269_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_3269_, 0, v_toCold_3261_);
lean_ctor_set(v___x_3269_, 1, v_currRecDepth_3262_);
lean_ctor_set(v___x_3269_, 2, v_ref_3268_);
lean_ctor_set_uint16(v___x_3269_, sizeof(void*)*3, v_optionFlags_3264_);
lean_ctor_set_uint8(v___x_3269_, sizeof(void*)*3 + 2, v_suppressElabErrors_3265_);
lean_ctor_set_uint8(v___x_3269_, sizeof(void*)*3 + 3, v_checkDeprecated_3266_);
lean_ctor_set_uint8(v___x_3269_, sizeof(void*)*3 + 4, v_isRecordingDeps_3267_);
v___x_3270_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17___redArg(v_msg_3257_, v___x_3269_, v___y_3259_);
lean_dec_ref_known(v___x_3269_, 3);
return v___x_3270_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15___redArg___boxed(lean_object* v_ref_3271_, lean_object* v_msg_3272_, lean_object* v___y_3273_, lean_object* v___y_3274_, lean_object* v___y_3275_){
_start:
{
lean_object* v_res_3276_; 
v_res_3276_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15___redArg(v_ref_3271_, v_msg_3272_, v___y_3273_, v___y_3274_);
lean_dec(v___y_3274_);
lean_dec_ref(v___y_3273_);
lean_dec(v_ref_3271_);
return v_res_3276_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__1(void){
_start:
{
lean_object* v___x_3278_; lean_object* v___x_3279_; 
v___x_3278_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__0));
v___x_3279_ = l_Lean_stringToMessageData(v___x_3278_);
return v___x_3279_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__3(void){
_start:
{
lean_object* v___x_3281_; lean_object* v___x_3282_; 
v___x_3281_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__2));
v___x_3282_ = l_Lean_stringToMessageData(v___x_3281_);
return v___x_3282_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__5(void){
_start:
{
lean_object* v___x_3284_; lean_object* v___x_3285_; 
v___x_3284_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__4));
v___x_3285_ = l_Lean_stringToMessageData(v___x_3284_);
return v___x_3285_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__7(void){
_start:
{
lean_object* v___x_3287_; lean_object* v___x_3288_; 
v___x_3287_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__6));
v___x_3288_ = l_Lean_stringToMessageData(v___x_3287_);
return v___x_3288_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__9(void){
_start:
{
lean_object* v___x_3290_; lean_object* v___x_3291_; 
v___x_3290_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__8));
v___x_3291_ = l_Lean_stringToMessageData(v___x_3290_);
return v___x_3291_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__11(void){
_start:
{
lean_object* v___x_3293_; lean_object* v___x_3294_; 
v___x_3293_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__10));
v___x_3294_ = l_Lean_stringToMessageData(v___x_3293_);
return v___x_3294_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__13(void){
_start:
{
lean_object* v___x_3296_; lean_object* v___x_3297_; 
v___x_3296_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__12));
v___x_3297_ = l_Lean_stringToMessageData(v___x_3296_);
return v___x_3297_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__15(void){
_start:
{
lean_object* v___x_3299_; lean_object* v___x_3300_; 
v___x_3299_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__14));
v___x_3300_ = l_Lean_stringToMessageData(v___x_3299_);
return v___x_3300_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__17(void){
_start:
{
lean_object* v___x_3302_; lean_object* v___x_3303_; 
v___x_3302_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__16));
v___x_3303_ = l_Lean_stringToMessageData(v___x_3302_);
return v___x_3303_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__19(void){
_start:
{
lean_object* v___x_3305_; lean_object* v___x_3306_; 
v___x_3305_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__18));
v___x_3306_ = l_Lean_stringToMessageData(v___x_3305_);
return v___x_3306_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__21(void){
_start:
{
lean_object* v___x_3308_; lean_object* v___x_3309_; 
v___x_3308_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__20));
v___x_3309_ = l_Lean_stringToMessageData(v___x_3308_);
return v___x_3309_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg(lean_object* v_msg_3310_, lean_object* v_declHint_3311_, lean_object* v___y_3312_){
_start:
{
lean_object* v___x_3314_; lean_object* v___x_3315_; lean_object* v_env_3316_; uint8_t v___x_3317_; 
v___x_3314_ = lean_box(0);
v___x_3315_ = lean_st_ref_get(v___y_3312_);
v_env_3316_ = lean_ctor_get(v___x_3315_, 0);
lean_inc_ref(v_env_3316_);
lean_dec(v___x_3315_);
v___x_3317_ = l_Lean_Name_isAnonymous(v_declHint_3311_);
if (v___x_3317_ == 0)
{
uint8_t v_isExporting_3318_; 
v_isExporting_3318_ = lean_ctor_get_uint8(v_env_3316_, sizeof(void*)*13);
if (v_isExporting_3318_ == 0)
{
lean_object* v___x_3319_; 
lean_dec_ref(v_env_3316_);
lean_dec(v_declHint_3311_);
v___x_3319_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3319_, 0, v_msg_3310_);
return v___x_3319_;
}
else
{
lean_object* v___x_3320_; uint8_t v___x_3321_; 
lean_inc_ref(v_env_3316_);
v___x_3320_ = l_Lean_Environment_setExporting(v_env_3316_, v___x_3317_);
v___x_3321_ = l_Lean_Environment_contains(v___x_3320_, v_declHint_3311_, v_isExporting_3318_);
if (v___x_3321_ == 0)
{
lean_object* v___x_3322_; 
lean_dec_ref(v___x_3320_);
lean_dec_ref(v_env_3316_);
lean_dec(v_declHint_3311_);
v___x_3322_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3322_, 0, v_msg_3310_);
return v___x_3322_;
}
else
{
lean_object* v___x_3323_; lean_object* v___x_3324_; lean_object* v___x_3325_; lean_object* v___x_3326_; lean_object* v___x_3327_; lean_object* v_c_3328_; lean_object* v___x_3329_; 
v___x_3323_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__1);
v___x_3324_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17_spec__18___closed__4);
v___x_3325_ = l_Lean_Options_empty;
lean_inc_ref(v___x_3320_);
v___x_3326_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3326_, 0, v___x_3320_);
lean_ctor_set(v___x_3326_, 1, v___x_3323_);
lean_ctor_set(v___x_3326_, 2, v___x_3324_);
lean_ctor_set(v___x_3326_, 3, v___x_3325_);
lean_inc(v_declHint_3311_);
v___x_3327_ = l_Lean_MessageData_ofConstName(v_declHint_3311_, v___x_3317_);
v_c_3328_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_c_3328_, 0, v___x_3326_);
lean_ctor_set(v_c_3328_, 1, v___x_3327_);
v___x_3329_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_3320_, v_declHint_3311_);
lean_dec_ref(v___x_3320_);
if (!lean_is_scalar(v___x_3329_))
{
lean_object* v_val_3337_; lean_object* v___x_3339_; uint8_t v_isShared_3340_; uint8_t v_isSharedCheck_3390_; 
v_val_3337_ = lean_ctor_get(v___x_3329_, 0);
v_isSharedCheck_3390_ = !lean_is_exclusive(v___x_3329_);
if (v_isSharedCheck_3390_ == 0)
{
v___x_3339_ = v___x_3329_;
v_isShared_3340_ = v_isSharedCheck_3390_;
goto v_resetjp_3338_;
}
else
{
lean_inc(v_val_3337_);
lean_dec(v___x_3329_);
v___x_3339_ = lean_box(0);
v_isShared_3340_ = v_isSharedCheck_3390_;
goto v_resetjp_3338_;
}
v_resetjp_3338_:
{
lean_object* v___x_3341_; lean_object* v_modules_3342_; lean_object* v_moduleNames_3343_; lean_object* v_mod_3344_; uint8_t v___x_3359_; 
v___x_3341_ = l_Lean_Environment_header(v_env_3316_);
lean_dec_ref(v_env_3316_);
v_modules_3342_ = lean_ctor_get(v___x_3341_, 3);
lean_inc_ref(v_modules_3342_);
v_moduleNames_3343_ = lean_ctor_get(v___x_3341_, 4);
lean_inc_ref(v_moduleNames_3343_);
lean_dec_ref(v___x_3341_);
v_mod_3344_ = lean_array_get(v___x_3314_, v_moduleNames_3343_, v_val_3337_);
lean_dec_ref(v_moduleNames_3343_);
v___x_3359_ = l_Lean_isPrivateName(v_declHint_3311_);
lean_dec(v_declHint_3311_);
if (v___x_3359_ == 0)
{
lean_object* v___x_3360_; uint8_t v___x_3361_; 
v___x_3360_ = lean_array_get_size(v_modules_3342_);
v___x_3361_ = lean_nat_dec_lt(v_val_3337_, v___x_3360_);
if (v___x_3361_ == 0)
{
lean_dec_ref(v_modules_3342_);
lean_dec(v_val_3337_);
goto v___jp_3345_;
}
else
{
lean_object* v___x_3362_; lean_object* v_toImport_3363_; uint8_t v_isExported_3364_; 
v___x_3362_ = lean_array_fget(v_modules_3342_, v_val_3337_);
lean_dec(v_val_3337_);
lean_dec_ref(v_modules_3342_);
v_toImport_3363_ = lean_ctor_get(v___x_3362_, 0);
lean_inc_ref(v_toImport_3363_);
lean_dec(v___x_3362_);
v_isExported_3364_ = lean_ctor_get_uint8(v_toImport_3363_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_3363_);
if (v_isExported_3364_ == 0)
{
goto v___jp_3345_;
}
else
{
lean_object* v___x_3365_; lean_object* v___x_3366_; lean_object* v___x_3367_; lean_object* v___x_3368_; lean_object* v___x_3369_; lean_object* v___x_3370_; lean_object* v___x_3371_; lean_object* v___x_3372_; lean_object* v___x_3373_; lean_object* v___x_3374_; lean_object* v___x_3375_; lean_object* v___x_3376_; lean_object* v___x_3377_; lean_object* v___x_3378_; 
lean_del_object(v___x_3339_);
v___x_3365_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__11, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__11_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__11);
v___x_3366_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3366_, 0, v___x_3365_);
lean_ctor_set(v___x_3366_, 1, v_c_3328_);
v___x_3367_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__13, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__13_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__13);
v___x_3368_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3368_, 0, v___x_3366_);
lean_ctor_set(v___x_3368_, 1, v___x_3367_);
v___x_3369_ = l_Lean_MessageData_ofName(v_mod_3344_);
lean_inc_ref(v___x_3369_);
v___x_3370_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3370_, 0, v___x_3368_);
lean_ctor_set(v___x_3370_, 1, v___x_3369_);
v___x_3371_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__15, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__15_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__15);
v___x_3372_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3372_, 0, v___x_3370_);
lean_ctor_set(v___x_3372_, 1, v___x_3371_);
v___x_3373_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3373_, 0, v___x_3372_);
lean_ctor_set(v___x_3373_, 1, v___x_3369_);
v___x_3374_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__17, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__17_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__17);
v___x_3375_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3375_, 0, v___x_3373_);
lean_ctor_set(v___x_3375_, 1, v___x_3374_);
v___x_3376_ = l_Lean_MessageData_note(v___x_3375_);
v___x_3377_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3377_, 0, v_msg_3310_);
lean_ctor_set(v___x_3377_, 1, v___x_3376_);
v___x_3378_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3378_, 0, v___x_3377_);
return v___x_3378_;
}
}
}
else
{
lean_object* v___x_3379_; lean_object* v___x_3380_; lean_object* v___x_3381_; lean_object* v___x_3382_; lean_object* v___x_3383_; lean_object* v___x_3384_; lean_object* v___x_3385_; lean_object* v___x_3386_; lean_object* v___x_3387_; lean_object* v___x_3388_; lean_object* v___x_3389_; 
lean_dec_ref(v_modules_3342_);
lean_del_object(v___x_3339_);
lean_dec(v_val_3337_);
v___x_3379_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__1);
v___x_3380_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3380_, 0, v___x_3379_);
lean_ctor_set(v___x_3380_, 1, v_c_3328_);
v___x_3381_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__19, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__19_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__19);
v___x_3382_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3382_, 0, v___x_3380_);
lean_ctor_set(v___x_3382_, 1, v___x_3381_);
v___x_3383_ = l_Lean_MessageData_ofName(v_mod_3344_);
v___x_3384_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3384_, 0, v___x_3382_);
lean_ctor_set(v___x_3384_, 1, v___x_3383_);
v___x_3385_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__21, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__21_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__21);
v___x_3386_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3386_, 0, v___x_3384_);
lean_ctor_set(v___x_3386_, 1, v___x_3385_);
v___x_3387_ = l_Lean_MessageData_note(v___x_3386_);
v___x_3388_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3388_, 0, v_msg_3310_);
lean_ctor_set(v___x_3388_, 1, v___x_3387_);
v___x_3389_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3389_, 0, v___x_3388_);
return v___x_3389_;
}
v___jp_3345_:
{
lean_object* v___x_3346_; lean_object* v___x_3347_; lean_object* v___x_3348_; lean_object* v___x_3349_; lean_object* v___x_3350_; lean_object* v___x_3351_; lean_object* v___x_3352_; lean_object* v___x_3353_; lean_object* v___x_3354_; lean_object* v___x_3355_; lean_object* v___x_3357_; 
v___x_3346_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__5, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__5_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__5);
v___x_3347_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3347_, 0, v___x_3346_);
lean_ctor_set(v___x_3347_, 1, v_c_3328_);
v___x_3348_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__7);
v___x_3349_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3349_, 0, v___x_3347_);
lean_ctor_set(v___x_3349_, 1, v___x_3348_);
v___x_3350_ = l_Lean_MessageData_ofName(v_mod_3344_);
v___x_3351_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3351_, 0, v___x_3349_);
lean_ctor_set(v___x_3351_, 1, v___x_3350_);
v___x_3352_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__9, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__9_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__9);
v___x_3353_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3353_, 0, v___x_3351_);
lean_ctor_set(v___x_3353_, 1, v___x_3352_);
v___x_3354_ = l_Lean_MessageData_note(v___x_3353_);
v___x_3355_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3355_, 0, v_msg_3310_);
lean_ctor_set(v___x_3355_, 1, v___x_3354_);
if (v_isShared_3340_ == 0)
{
lean_ctor_set_tag(v___x_3339_, 0);
lean_ctor_set(v___x_3339_, 0, v___x_3355_);
v___x_3357_ = v___x_3339_;
goto v_reusejp_3356_;
}
else
{
lean_object* v_reuseFailAlloc_3358_; 
v_reuseFailAlloc_3358_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3358_, 0, v___x_3355_);
v___x_3357_ = v_reuseFailAlloc_3358_;
goto v_reusejp_3356_;
}
v_reusejp_3356_:
{
return v___x_3357_;
}
}
}
}
else
{
lean_object* v___x_3330_; lean_object* v___x_3331_; lean_object* v___x_3332_; lean_object* v___x_3333_; lean_object* v___x_3334_; lean_object* v___x_3335_; lean_object* v___x_3336_; 
lean_dec_ref(v_env_3316_);
lean_dec(v_declHint_3311_);
v___x_3330_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__1);
v___x_3331_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3331_, 0, v___x_3330_);
lean_ctor_set(v___x_3331_, 1, v_c_3328_);
v___x_3332_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___closed__3);
v___x_3333_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3333_, 0, v___x_3331_);
lean_ctor_set(v___x_3333_, 1, v___x_3332_);
v___x_3334_ = l_Lean_MessageData_note(v___x_3333_);
v___x_3335_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3335_, 0, v_msg_3310_);
lean_ctor_set(v___x_3335_, 1, v___x_3334_);
v___x_3336_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3336_, 0, v___x_3335_);
return v___x_3336_;
}
}
}
}
else
{
lean_object* v___x_3391_; 
lean_dec_ref(v_env_3316_);
lean_dec(v_declHint_3311_);
v___x_3391_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3391_, 0, v_msg_3310_);
return v___x_3391_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg___boxed(lean_object* v_msg_3392_, lean_object* v_declHint_3393_, lean_object* v___y_3394_, lean_object* v___y_3395_){
_start:
{
lean_object* v_res_3396_; 
v_res_3396_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg(v_msg_3392_, v_declHint_3393_, v___y_3394_);
lean_dec(v___y_3394_);
return v_res_3396_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14(lean_object* v_msg_3397_, lean_object* v_declHint_3398_, lean_object* v___y_3399_, lean_object* v___y_3400_){
_start:
{
lean_object* v___x_3402_; lean_object* v_a_3403_; lean_object* v___x_3405_; uint8_t v_isShared_3406_; uint8_t v_isSharedCheck_3412_; 
v___x_3402_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg(v_msg_3397_, v_declHint_3398_, v___y_3400_);
v_a_3403_ = lean_ctor_get(v___x_3402_, 0);
v_isSharedCheck_3412_ = !lean_is_exclusive(v___x_3402_);
if (v_isSharedCheck_3412_ == 0)
{
v___x_3405_ = v___x_3402_;
v_isShared_3406_ = v_isSharedCheck_3412_;
goto v_resetjp_3404_;
}
else
{
lean_inc(v_a_3403_);
lean_dec(v___x_3402_);
v___x_3405_ = lean_box(0);
v_isShared_3406_ = v_isSharedCheck_3412_;
goto v_resetjp_3404_;
}
v_resetjp_3404_:
{
lean_object* v___x_3407_; lean_object* v___x_3408_; lean_object* v___x_3410_; 
v___x_3407_ = l_Lean_unknownIdentifierMessageTag;
v___x_3408_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3408_, 0, v___x_3407_);
lean_ctor_set(v___x_3408_, 1, v_a_3403_);
if (v_isShared_3406_ == 0)
{
lean_ctor_set(v___x_3405_, 0, v___x_3408_);
v___x_3410_ = v___x_3405_;
goto v_reusejp_3409_;
}
else
{
lean_object* v_reuseFailAlloc_3411_; 
v_reuseFailAlloc_3411_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3411_, 0, v___x_3408_);
v___x_3410_ = v_reuseFailAlloc_3411_;
goto v_reusejp_3409_;
}
v_reusejp_3409_:
{
return v___x_3410_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14___boxed(lean_object* v_msg_3413_, lean_object* v_declHint_3414_, lean_object* v___y_3415_, lean_object* v___y_3416_, lean_object* v___y_3417_){
_start:
{
lean_object* v_res_3418_; 
v_res_3418_ = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14(v_msg_3413_, v_declHint_3414_, v___y_3415_, v___y_3416_);
lean_dec(v___y_3416_);
lean_dec_ref(v___y_3415_);
return v_res_3418_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13___redArg(lean_object* v_ref_3419_, lean_object* v_msg_3420_, lean_object* v_declHint_3421_, lean_object* v___y_3422_, lean_object* v___y_3423_){
_start:
{
lean_object* v___x_3425_; lean_object* v_a_3426_; lean_object* v___x_3427_; 
v___x_3425_ = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14(v_msg_3420_, v_declHint_3421_, v___y_3422_, v___y_3423_);
v_a_3426_ = lean_ctor_get(v___x_3425_, 0);
lean_inc(v_a_3426_);
lean_dec_ref(v___x_3425_);
v___x_3427_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15___redArg(v_ref_3419_, v_a_3426_, v___y_3422_, v___y_3423_);
return v___x_3427_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13___redArg___boxed(lean_object* v_ref_3428_, lean_object* v_msg_3429_, lean_object* v_declHint_3430_, lean_object* v___y_3431_, lean_object* v___y_3432_, lean_object* v___y_3433_){
_start:
{
lean_object* v_res_3434_; 
v_res_3434_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13___redArg(v_ref_3428_, v_msg_3429_, v_declHint_3430_, v___y_3431_, v___y_3432_);
lean_dec(v___y_3432_);
lean_dec_ref(v___y_3431_);
lean_dec(v_ref_3428_);
return v_res_3434_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg___closed__1(void){
_start:
{
lean_object* v___x_3436_; lean_object* v___x_3437_; 
v___x_3436_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg___closed__0));
v___x_3437_ = l_Lean_stringToMessageData(v___x_3436_);
return v___x_3437_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg___closed__2(void){
_start:
{
lean_object* v___x_3438_; lean_object* v___x_3439_; 
v___x_3438_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_describeSite___closed__1));
v___x_3439_ = l_Lean_stringToMessageData(v___x_3438_);
return v___x_3439_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg(lean_object* v_ref_3440_, lean_object* v_constName_3441_, lean_object* v___y_3442_, lean_object* v___y_3443_){
_start:
{
lean_object* v___x_3445_; uint8_t v___x_3446_; lean_object* v___x_3447_; lean_object* v___x_3448_; lean_object* v___x_3449_; lean_object* v___x_3450_; lean_object* v___x_3451_; 
v___x_3445_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg___closed__1);
v___x_3446_ = 0;
lean_inc(v_constName_3441_);
v___x_3447_ = l_Lean_MessageData_ofConstName(v_constName_3441_, v___x_3446_);
v___x_3448_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3448_, 0, v___x_3445_);
lean_ctor_set(v___x_3448_, 1, v___x_3447_);
v___x_3449_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg___closed__2, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg___closed__2_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg___closed__2);
v___x_3450_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3450_, 0, v___x_3448_);
lean_ctor_set(v___x_3450_, 1, v___x_3449_);
v___x_3451_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13___redArg(v_ref_3440_, v___x_3450_, v_constName_3441_, v___y_3442_, v___y_3443_);
return v___x_3451_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg___boxed(lean_object* v_ref_3452_, lean_object* v_constName_3453_, lean_object* v___y_3454_, lean_object* v___y_3455_, lean_object* v___y_3456_){
_start:
{
lean_object* v_res_3457_; 
v_res_3457_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg(v_ref_3452_, v_constName_3453_, v___y_3454_, v___y_3455_);
lean_dec(v___y_3455_);
lean_dec_ref(v___y_3454_);
lean_dec(v_ref_3452_);
return v_res_3457_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1___redArg(lean_object* v_constName_3458_, lean_object* v___y_3459_, lean_object* v___y_3460_){
_start:
{
lean_object* v_ref_3462_; lean_object* v___x_3463_; 
v_ref_3462_ = lean_ctor_get(v___y_3459_, 2);
v___x_3463_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg(v_ref_3462_, v_constName_3458_, v___y_3459_, v___y_3460_);
return v___x_3463_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_constName_3464_, lean_object* v___y_3465_, lean_object* v___y_3466_, lean_object* v___y_3467_){
_start:
{
lean_object* v_res_3468_; 
v_res_3468_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1___redArg(v_constName_3464_, v___y_3465_, v___y_3466_);
lean_dec(v___y_3466_);
lean_dec_ref(v___y_3465_);
return v_res_3468_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0(lean_object* v_constName_3469_, lean_object* v___y_3470_, lean_object* v___y_3471_){
_start:
{
lean_object* v___x_3473_; lean_object* v_env_3474_; uint8_t v___x_3475_; lean_object* v___x_3476_; 
v___x_3473_ = lean_st_ref_get(v___y_3471_);
v_env_3474_ = lean_ctor_get(v___x_3473_, 0);
lean_inc_ref(v_env_3474_);
lean_dec(v___x_3473_);
v___x_3475_ = 0;
v___x_3476_ = l_Lean_Environment_find_x3f(v_env_3474_, v_constName_3469_, v___x_3475_);
lean_dec_ref(v_env_3474_);
if (!lean_is_scalar(v___x_3476_))
{
lean_object* v_val_3478_; lean_object* v___x_3480_; uint8_t v_isShared_3481_; uint8_t v_isSharedCheck_3485_; 
lean_dec(v_constName_3469_);
v_val_3478_ = lean_ctor_get(v___x_3476_, 0);
v_isSharedCheck_3485_ = !lean_is_exclusive(v___x_3476_);
if (v_isSharedCheck_3485_ == 0)
{
v___x_3480_ = v___x_3476_;
v_isShared_3481_ = v_isSharedCheck_3485_;
goto v_resetjp_3479_;
}
else
{
lean_inc(v_val_3478_);
lean_dec(v___x_3476_);
v___x_3480_ = lean_box(0);
v_isShared_3481_ = v_isSharedCheck_3485_;
goto v_resetjp_3479_;
}
v_resetjp_3479_:
{
lean_object* v___x_3483_; 
if (v_isShared_3481_ == 0)
{
lean_ctor_set_tag(v___x_3480_, 0);
v___x_3483_ = v___x_3480_;
goto v_reusejp_3482_;
}
else
{
lean_object* v_reuseFailAlloc_3484_; 
v_reuseFailAlloc_3484_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3484_, 0, v_val_3478_);
v___x_3483_ = v_reuseFailAlloc_3484_;
goto v_reusejp_3482_;
}
v_reusejp_3482_:
{
return v___x_3483_;
}
}
}
else
{
lean_object* v___x_3477_; 
v___x_3477_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1___redArg(v_constName_3469_, v___y_3470_, v___y_3471_);
return v___x_3477_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0___boxed(lean_object* v_constName_3486_, lean_object* v___y_3487_, lean_object* v___y_3488_, lean_object* v___y_3489_){
_start:
{
lean_object* v_res_3490_; 
v_res_3490_ = l_Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0(v_constName_3486_, v___y_3487_, v___y_3488_);
lean_dec(v___y_3488_);
lean_dec_ref(v___y_3487_);
return v_res_3490_;
}
}
LEAN_EXPORT lean_object* l_Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0(lean_object* v_declName_3491_, lean_object* v___y_3492_, lean_object* v___y_3493_){
_start:
{
lean_object* v___x_3495_; lean_object* v___x_3496_; 
v___x_3495_ = lean_box(0);
lean_inc(v_declName_3491_);
v___x_3496_ = l_Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0(v_declName_3491_, v___y_3492_, v___y_3493_);
if (lean_ptr_tag(v___x_3496_) == 0)
{
lean_object* v___x_3498_; uint8_t v_isShared_3499_; uint8_t v_isSharedCheck_3522_; 
v_isSharedCheck_3522_ = !lean_is_exclusive(v___x_3496_);
if (v_isSharedCheck_3522_ == 0)
{
lean_object* v_unused_3523_; 
v_unused_3523_ = lean_ctor_get(v___x_3496_, 0);
lean_dec(v_unused_3523_);
v___x_3498_ = v___x_3496_;
v_isShared_3499_ = v_isSharedCheck_3522_;
goto v_resetjp_3497_;
}
else
{
lean_dec(v___x_3496_);
v___x_3498_ = lean_box(0);
v_isShared_3499_ = v_isSharedCheck_3522_;
goto v_resetjp_3497_;
}
v_resetjp_3497_:
{
lean_object* v___x_3500_; lean_object* v_env_3501_; lean_object* v___x_3502_; 
v___x_3500_ = lean_st_ref_get(v___y_3493_);
v_env_3501_ = lean_ctor_get(v___x_3500_, 0);
lean_inc_ref(v_env_3501_);
lean_dec(v___x_3500_);
v___x_3502_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_3501_, v_declName_3491_);
lean_dec(v_declName_3491_);
lean_dec_ref(v_env_3501_);
if (!lean_is_scalar(v___x_3502_))
{
lean_object* v_val_3507_; lean_object* v___x_3509_; uint8_t v_isShared_3510_; uint8_t v_isSharedCheck_3521_; 
v_val_3507_ = lean_ctor_get(v___x_3502_, 0);
v_isSharedCheck_3521_ = !lean_is_exclusive(v___x_3502_);
if (v_isSharedCheck_3521_ == 0)
{
v___x_3509_ = v___x_3502_;
v_isShared_3510_ = v_isSharedCheck_3521_;
goto v_resetjp_3508_;
}
else
{
lean_inc(v_val_3507_);
lean_dec(v___x_3502_);
v___x_3509_ = lean_box(0);
v_isShared_3510_ = v_isSharedCheck_3521_;
goto v_resetjp_3508_;
}
v_resetjp_3508_:
{
lean_object* v___x_3511_; lean_object* v_env_3512_; lean_object* v___x_3513_; lean_object* v___x_3514_; lean_object* v___x_3516_; 
v___x_3511_ = lean_st_ref_get(v___y_3493_);
v_env_3512_ = lean_ctor_get(v___x_3511_, 0);
lean_inc_ref(v_env_3512_);
lean_dec(v___x_3511_);
v___x_3513_ = l_Lean_Environment_allImportedModuleNames(v_env_3512_);
lean_dec_ref(v_env_3512_);
v___x_3514_ = lean_array_get(v___x_3495_, v___x_3513_, v_val_3507_);
lean_dec(v_val_3507_);
lean_dec_ref(v___x_3513_);
if (v_isShared_3510_ == 0)
{
lean_ctor_set(v___x_3509_, 0, v___x_3514_);
v___x_3516_ = v___x_3509_;
goto v_reusejp_3515_;
}
else
{
lean_object* v_reuseFailAlloc_3520_; 
v_reuseFailAlloc_3520_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3520_, 0, v___x_3514_);
v___x_3516_ = v_reuseFailAlloc_3520_;
goto v_reusejp_3515_;
}
v_reusejp_3515_:
{
lean_object* v___x_3518_; 
if (v_isShared_3499_ == 0)
{
lean_ctor_set(v___x_3498_, 0, v___x_3516_);
v___x_3518_ = v___x_3498_;
goto v_reusejp_3517_;
}
else
{
lean_object* v_reuseFailAlloc_3519_; 
v_reuseFailAlloc_3519_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3519_, 0, v___x_3516_);
v___x_3518_ = v_reuseFailAlloc_3519_;
goto v_reusejp_3517_;
}
v_reusejp_3517_:
{
return v___x_3518_;
}
}
}
}
else
{
lean_object* v___x_3503_; lean_object* v___x_3505_; 
v___x_3503_ = lean_box(0);
if (v_isShared_3499_ == 0)
{
lean_ctor_set(v___x_3498_, 0, v___x_3503_);
v___x_3505_ = v___x_3498_;
goto v_reusejp_3504_;
}
else
{
lean_object* v_reuseFailAlloc_3506_; 
v_reuseFailAlloc_3506_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3506_, 0, v___x_3503_);
v___x_3505_ = v_reuseFailAlloc_3506_;
goto v_reusejp_3504_;
}
v_reusejp_3504_:
{
return v___x_3505_;
}
}
}
}
else
{
lean_object* v_a_3524_; lean_object* v___x_3526_; uint8_t v_isShared_3527_; uint8_t v_isSharedCheck_3531_; 
lean_dec(v_declName_3491_);
v_a_3524_ = lean_ctor_get(v___x_3496_, 0);
v_isSharedCheck_3531_ = !lean_is_exclusive(v___x_3496_);
if (v_isSharedCheck_3531_ == 0)
{
v___x_3526_ = v___x_3496_;
v_isShared_3527_ = v_isSharedCheck_3531_;
goto v_resetjp_3525_;
}
else
{
lean_inc(v_a_3524_);
lean_dec(v___x_3496_);
v___x_3526_ = lean_box(0);
v_isShared_3527_ = v_isSharedCheck_3531_;
goto v_resetjp_3525_;
}
v_resetjp_3525_:
{
lean_object* v___x_3529_; 
if (v_isShared_3527_ == 0)
{
v___x_3529_ = v___x_3526_;
goto v_reusejp_3528_;
}
else
{
lean_object* v_reuseFailAlloc_3530_; 
v_reuseFailAlloc_3530_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3530_, 0, v_a_3524_);
v___x_3529_ = v_reuseFailAlloc_3530_;
goto v_reusejp_3528_;
}
v_reusejp_3528_:
{
return v___x_3529_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0___boxed(lean_object* v_declName_3532_, lean_object* v___y_3533_, lean_object* v___y_3534_, lean_object* v___y_3535_){
_start:
{
lean_object* v_res_3536_; 
v_res_3536_ = l_Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0(v_declName_3532_, v___y_3533_, v___y_3534_);
lean_dec(v___y_3534_);
lean_dec_ref(v___y_3533_);
return v_res_3536_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__1(lean_object* v_fst_3538_, lean_object* v_sp_3539_, lean_object* v___x_3540_, lean_object* v_as_3541_, size_t v_sz_3542_, size_t v_i_3543_, lean_object* v_b_3544_, lean_object* v___y_3545_, lean_object* v___y_3546_){
_start:
{
lean_object* v_a_3549_; uint8_t v___x_3553_; 
v___x_3553_ = lean_usize_dec_lt(v_i_3543_, v_sz_3542_);
if (v___x_3553_ == 0)
{
lean_object* v___x_3554_; 
lean_dec(v___x_3540_);
lean_dec(v_sp_3539_);
lean_dec_ref(v_fst_3538_);
v___x_3554_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3554_, 0, v_b_3544_);
return v___x_3554_;
}
else
{
lean_object* v_a_3555_; lean_object* v_fst_3556_; lean_object* v___x_3558_; uint8_t v_isShared_3559_; uint8_t v_isSharedCheck_3684_; 
v_a_3555_ = lean_array_uget(v_as_3541_, v_i_3543_);
v_fst_3556_ = lean_ctor_get(v_a_3555_, 0);
v_isSharedCheck_3684_ = !lean_is_exclusive(v_a_3555_);
if (v_isSharedCheck_3684_ == 0)
{
lean_object* v_unused_3685_; 
v_unused_3685_ = lean_ctor_get(v_a_3555_, 1);
lean_dec(v_unused_3685_);
v___x_3558_ = v_a_3555_;
v_isShared_3559_ = v_isSharedCheck_3684_;
goto v_resetjp_3557_;
}
else
{
lean_inc(v_fst_3556_);
lean_dec(v_a_3555_);
v___x_3558_ = lean_box(0);
v_isShared_3559_ = v_isSharedCheck_3684_;
goto v_resetjp_3557_;
}
v_resetjp_3557_:
{
lean_object* v_fst_3560_; lean_object* v_snd_3561_; lean_object* v___x_3563_; uint8_t v_isShared_3564_; uint8_t v_isSharedCheck_3683_; 
v_fst_3560_ = lean_ctor_get(v_b_3544_, 0);
v_snd_3561_ = lean_ctor_get(v_b_3544_, 1);
v_isSharedCheck_3683_ = !lean_is_exclusive(v_b_3544_);
if (v_isSharedCheck_3683_ == 0)
{
v___x_3563_ = v_b_3544_;
v_isShared_3564_ = v_isSharedCheck_3683_;
goto v_resetjp_3562_;
}
else
{
lean_inc(v_snd_3561_);
lean_inc(v_fst_3560_);
lean_dec(v_b_3544_);
v___x_3563_ = lean_box(0);
v_isShared_3564_ = v_isSharedCheck_3683_;
goto v_resetjp_3562_;
}
v_resetjp_3562_:
{
lean_object* v___x_3565_; 
lean_inc(v_fst_3556_);
v___x_3565_ = l_Lean_findDeclarationRanges_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_deferredSitePos_x3f_spec__0(v_fst_3556_, v___y_3545_, v___y_3546_);
if (lean_ptr_tag(v___x_3565_) == 0)
{
lean_object* v_a_3566_; 
v_a_3566_ = lean_ctor_get(v___x_3565_, 0);
lean_inc(v_a_3566_);
lean_dec_ref_known(v___x_3565_, 1);
if (!lean_is_scalar(v_a_3566_))
{
lean_object* v_val_3597_; lean_object* v___x_3599_; uint8_t v_isShared_3600_; uint8_t v_isSharedCheck_3674_; 
v_val_3597_ = lean_ctor_get(v_a_3566_, 0);
v_isSharedCheck_3674_ = !lean_is_exclusive(v_a_3566_);
if (v_isSharedCheck_3674_ == 0)
{
v___x_3599_ = v_a_3566_;
v_isShared_3600_ = v_isSharedCheck_3674_;
goto v_resetjp_3598_;
}
else
{
lean_inc(v_val_3597_);
lean_dec(v_a_3566_);
v___x_3599_ = lean_box(0);
v_isShared_3600_ = v_isSharedCheck_3674_;
goto v_resetjp_3598_;
}
v_resetjp_3598_:
{
lean_object* v___x_3601_; 
v___x_3601_ = l_Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0(v_fst_3556_, v___y_3545_, v___y_3546_);
if (lean_ptr_tag(v___x_3601_) == 0)
{
lean_object* v_a_3602_; lean_object* v___y_3604_; 
v_a_3602_ = lean_ctor_get(v___x_3601_, 0);
lean_inc(v_a_3602_);
lean_dec_ref_known(v___x_3601_, 1);
if (!lean_is_scalar(v_a_3602_))
{
lean_object* v_val_3665_; 
v_val_3665_ = lean_ctor_get(v_a_3602_, 0);
lean_inc(v_val_3665_);
lean_dec_ref_known(v_a_3602_, 1);
v___y_3604_ = v_val_3665_;
goto v___jp_3603_;
}
else
{
lean_inc(v___x_3540_);
v___y_3604_ = v___x_3540_;
goto v___jp_3603_;
}
v___jp_3603_:
{
lean_object* v_ref_3605_; lean_object* v___x_3606_; lean_object* v___x_3607_; 
v_ref_3605_ = lean_ctor_get(v___y_3545_, 2);
v___x_3606_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__4));
lean_inc(v___y_3604_);
lean_inc(v_sp_3539_);
v___x_3607_ = l_Lean_SearchPath_findWithExt(v_sp_3539_, v___x_3606_, v___y_3604_);
if (lean_ptr_tag(v___x_3607_) == 0)
{
lean_object* v_a_3608_; 
v_a_3608_ = lean_ctor_get(v___x_3607_, 0);
lean_inc(v_a_3608_);
lean_dec_ref_known(v___x_3607_, 1);
if (!lean_is_scalar(v_a_3608_))
{
lean_object* v_range_3640_; lean_object* v_val_3641_; lean_object* v_pos_3642_; lean_object* v_optName_3643_; lean_object* v___x_3644_; lean_object* v___x_3645_; lean_object* v___x_3647_; 
lean_dec(v___y_3604_);
lean_del_object(v___x_3599_);
lean_del_object(v___x_3558_);
v_range_3640_ = lean_ctor_get(v_val_3597_, 0);
lean_inc_ref(v_range_3640_);
lean_dec(v_val_3597_);
v_val_3641_ = lean_ctor_get(v_a_3608_, 0);
lean_inc(v_val_3641_);
lean_dec_ref_known(v_a_3608_, 1);
v_pos_3642_ = lean_ctor_get(v_range_3640_, 0);
lean_inc_ref(v_pos_3642_);
lean_dec_ref(v_range_3640_);
v_optName_3643_ = lean_ctor_get(v_fst_3538_, 1);
lean_inc(v_optName_3643_);
v___x_3644_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3644_, 0, v_val_3641_);
lean_ctor_set(v___x_3644_, 1, v_pos_3642_);
lean_ctor_set(v___x_3644_, 2, v_optName_3643_);
v___x_3645_ = lean_array_push(v_fst_3560_, v___x_3644_);
if (v_isShared_3564_ == 0)
{
lean_ctor_set(v___x_3563_, 0, v___x_3645_);
v___x_3647_ = v___x_3563_;
goto v_reusejp_3646_;
}
else
{
lean_object* v_reuseFailAlloc_3648_; 
v_reuseFailAlloc_3648_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3648_, 0, v___x_3645_);
lean_ctor_set(v_reuseFailAlloc_3648_, 1, v_snd_3561_);
v___x_3647_ = v_reuseFailAlloc_3648_;
goto v_reusejp_3646_;
}
v_reusejp_3646_:
{
v_a_3549_ = v___x_3647_;
goto v___jp_3548_;
}
}
else
{
lean_object* v_optName_3609_; lean_object* v___x_3610_; lean_object* v___x_3611_; lean_object* v___x_3612_; lean_object* v___x_3613_; lean_object* v___x_3614_; lean_object* v___x_3615_; lean_object* v___x_3616_; lean_object* v___x_3617_; lean_object* v___x_3618_; lean_object* v___x_3619_; 
lean_dec(v_val_3597_);
lean_dec(v_snd_3561_);
v_optName_3609_ = lean_ctor_get(v_fst_3538_, 1);
v___x_3610_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__5));
v___x_3611_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___y_3604_, v___x_3553_);
v___x_3612_ = lean_string_append(v___x_3610_, v___x_3611_);
lean_dec_ref(v___x_3611_);
v___x_3613_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__6));
v___x_3614_ = lean_string_append(v___x_3612_, v___x_3613_);
lean_inc(v_optName_3609_);
v___x_3615_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_optName_3609_, v___x_3553_);
v___x_3616_ = lean_string_append(v___x_3614_, v___x_3615_);
lean_dec_ref(v___x_3615_);
v___x_3617_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__3));
v___x_3618_ = lean_string_append(v___x_3616_, v___x_3617_);
v___x_3619_ = l_IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17(v___x_3618_);
if (lean_ptr_tag(v___x_3619_) == 0)
{
lean_object* v___x_3620_; lean_object* v___x_3622_; 
lean_dec_ref_known(v___x_3619_, 1);
lean_del_object(v___x_3599_);
lean_del_object(v___x_3558_);
v___x_3620_ = lean_box(v___x_3553_);
if (v_isShared_3564_ == 0)
{
lean_ctor_set(v___x_3563_, 1, v___x_3620_);
v___x_3622_ = v___x_3563_;
goto v_reusejp_3621_;
}
else
{
lean_object* v_reuseFailAlloc_3623_; 
v_reuseFailAlloc_3623_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3623_, 0, v_fst_3560_);
lean_ctor_set(v_reuseFailAlloc_3623_, 1, v___x_3620_);
v___x_3622_ = v_reuseFailAlloc_3623_;
goto v_reusejp_3621_;
}
v_reusejp_3621_:
{
v_a_3549_ = v___x_3622_;
goto v___jp_3548_;
}
}
else
{
lean_object* v_a_3624_; lean_object* v___x_3626_; uint8_t v_isShared_3627_; uint8_t v_isSharedCheck_3639_; 
lean_del_object(v___x_3563_);
lean_dec(v_fst_3560_);
lean_dec(v___x_3540_);
lean_dec(v_sp_3539_);
lean_dec_ref(v_fst_3538_);
v_a_3624_ = lean_ctor_get(v___x_3619_, 0);
v_isSharedCheck_3639_ = !lean_is_exclusive(v___x_3619_);
if (v_isSharedCheck_3639_ == 0)
{
v___x_3626_ = v___x_3619_;
v_isShared_3627_ = v_isSharedCheck_3639_;
goto v_resetjp_3625_;
}
else
{
lean_inc(v_a_3624_);
lean_dec(v___x_3619_);
v___x_3626_ = lean_box(0);
v_isShared_3627_ = v_isSharedCheck_3639_;
goto v_resetjp_3625_;
}
v_resetjp_3625_:
{
lean_object* v___x_3628_; lean_object* v___x_3630_; 
v___x_3628_ = lean_io_error_to_string(v_a_3624_);
if (v_isShared_3600_ == 0)
{
lean_ctor_set_tag(v___x_3599_, 3);
lean_ctor_set(v___x_3599_, 0, v___x_3628_);
v___x_3630_ = v___x_3599_;
goto v_reusejp_3629_;
}
else
{
lean_object* v_reuseFailAlloc_3638_; 
v_reuseFailAlloc_3638_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3638_, 0, v___x_3628_);
v___x_3630_ = v_reuseFailAlloc_3638_;
goto v_reusejp_3629_;
}
v_reusejp_3629_:
{
lean_object* v___x_3631_; lean_object* v___x_3633_; 
v___x_3631_ = l_Lean_MessageData_ofFormat(v___x_3630_);
lean_inc(v_ref_3605_);
if (v_isShared_3559_ == 0)
{
lean_ctor_set(v___x_3558_, 1, v___x_3631_);
lean_ctor_set(v___x_3558_, 0, v_ref_3605_);
v___x_3633_ = v___x_3558_;
goto v_reusejp_3632_;
}
else
{
lean_object* v_reuseFailAlloc_3637_; 
v_reuseFailAlloc_3637_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3637_, 0, v_ref_3605_);
lean_ctor_set(v_reuseFailAlloc_3637_, 1, v___x_3631_);
v___x_3633_ = v_reuseFailAlloc_3637_;
goto v_reusejp_3632_;
}
v_reusejp_3632_:
{
lean_object* v___x_3635_; 
if (v_isShared_3627_ == 0)
{
lean_ctor_set(v___x_3626_, 0, v___x_3633_);
v___x_3635_ = v___x_3626_;
goto v_reusejp_3634_;
}
else
{
lean_object* v_reuseFailAlloc_3636_; 
v_reuseFailAlloc_3636_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3636_, 0, v___x_3633_);
v___x_3635_ = v_reuseFailAlloc_3636_;
goto v_reusejp_3634_;
}
v_reusejp_3634_:
{
return v___x_3635_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_3649_; lean_object* v___x_3651_; uint8_t v_isShared_3652_; uint8_t v_isSharedCheck_3664_; 
lean_dec(v___y_3604_);
lean_dec(v_val_3597_);
lean_del_object(v___x_3563_);
lean_dec(v_snd_3561_);
lean_dec(v_fst_3560_);
lean_dec(v___x_3540_);
lean_dec(v_sp_3539_);
lean_dec_ref(v_fst_3538_);
v_a_3649_ = lean_ctor_get(v___x_3607_, 0);
v_isSharedCheck_3664_ = !lean_is_exclusive(v___x_3607_);
if (v_isSharedCheck_3664_ == 0)
{
v___x_3651_ = v___x_3607_;
v_isShared_3652_ = v_isSharedCheck_3664_;
goto v_resetjp_3650_;
}
else
{
lean_inc(v_a_3649_);
lean_dec(v___x_3607_);
v___x_3651_ = lean_box(0);
v_isShared_3652_ = v_isSharedCheck_3664_;
goto v_resetjp_3650_;
}
v_resetjp_3650_:
{
lean_object* v___x_3653_; lean_object* v___x_3655_; 
v___x_3653_ = lean_io_error_to_string(v_a_3649_);
if (v_isShared_3600_ == 0)
{
lean_ctor_set_tag(v___x_3599_, 3);
lean_ctor_set(v___x_3599_, 0, v___x_3653_);
v___x_3655_ = v___x_3599_;
goto v_reusejp_3654_;
}
else
{
lean_object* v_reuseFailAlloc_3663_; 
v_reuseFailAlloc_3663_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3663_, 0, v___x_3653_);
v___x_3655_ = v_reuseFailAlloc_3663_;
goto v_reusejp_3654_;
}
v_reusejp_3654_:
{
lean_object* v___x_3656_; lean_object* v___x_3658_; 
v___x_3656_ = l_Lean_MessageData_ofFormat(v___x_3655_);
lean_inc(v_ref_3605_);
if (v_isShared_3559_ == 0)
{
lean_ctor_set(v___x_3558_, 1, v___x_3656_);
lean_ctor_set(v___x_3558_, 0, v_ref_3605_);
v___x_3658_ = v___x_3558_;
goto v_reusejp_3657_;
}
else
{
lean_object* v_reuseFailAlloc_3662_; 
v_reuseFailAlloc_3662_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3662_, 0, v_ref_3605_);
lean_ctor_set(v_reuseFailAlloc_3662_, 1, v___x_3656_);
v___x_3658_ = v_reuseFailAlloc_3662_;
goto v_reusejp_3657_;
}
v_reusejp_3657_:
{
lean_object* v___x_3660_; 
if (v_isShared_3652_ == 0)
{
lean_ctor_set(v___x_3651_, 0, v___x_3658_);
v___x_3660_ = v___x_3651_;
goto v_reusejp_3659_;
}
else
{
lean_object* v_reuseFailAlloc_3661_; 
v_reuseFailAlloc_3661_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3661_, 0, v___x_3658_);
v___x_3660_ = v_reuseFailAlloc_3661_;
goto v_reusejp_3659_;
}
v_reusejp_3659_:
{
return v___x_3660_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_3666_; lean_object* v___x_3668_; uint8_t v_isShared_3669_; uint8_t v_isSharedCheck_3673_; 
lean_del_object(v___x_3599_);
lean_dec(v_val_3597_);
lean_del_object(v___x_3563_);
lean_dec(v_snd_3561_);
lean_dec(v_fst_3560_);
lean_del_object(v___x_3558_);
lean_dec(v___x_3540_);
lean_dec(v_sp_3539_);
lean_dec_ref(v_fst_3538_);
v_a_3666_ = lean_ctor_get(v___x_3601_, 0);
v_isSharedCheck_3673_ = !lean_is_exclusive(v___x_3601_);
if (v_isSharedCheck_3673_ == 0)
{
v___x_3668_ = v___x_3601_;
v_isShared_3669_ = v_isSharedCheck_3673_;
goto v_resetjp_3667_;
}
else
{
lean_inc(v_a_3666_);
lean_dec(v___x_3601_);
v___x_3668_ = lean_box(0);
v_isShared_3669_ = v_isSharedCheck_3673_;
goto v_resetjp_3667_;
}
v_resetjp_3667_:
{
lean_object* v___x_3671_; 
if (v_isShared_3669_ == 0)
{
v___x_3671_ = v___x_3668_;
goto v_reusejp_3670_;
}
else
{
lean_object* v_reuseFailAlloc_3672_; 
v_reuseFailAlloc_3672_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3672_, 0, v_a_3666_);
v___x_3671_ = v_reuseFailAlloc_3672_;
goto v_reusejp_3670_;
}
v_reusejp_3670_:
{
return v___x_3671_;
}
}
}
}
}
else
{
lean_object* v_optName_3567_; lean_object* v_ref_3568_; lean_object* v___x_3569_; lean_object* v___x_3570_; lean_object* v___x_3571_; lean_object* v___x_3572_; lean_object* v___x_3573_; lean_object* v___x_3574_; lean_object* v___x_3575_; lean_object* v___x_3576_; lean_object* v___x_3577_; lean_object* v___x_3578_; 
lean_dec(v_snd_3561_);
v_optName_3567_ = lean_ctor_get(v_fst_3538_, 1);
v_ref_3568_ = lean_ctor_get(v___y_3545_, 2);
v___x_3569_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_fst_3556_, v___x_3553_);
v___x_3570_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__1___closed__0));
v___x_3571_ = lean_string_append(v___x_3570_, v___x_3569_);
lean_dec_ref(v___x_3569_);
v___x_3572_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__2));
v___x_3573_ = lean_string_append(v___x_3571_, v___x_3572_);
lean_inc(v_optName_3567_);
v___x_3574_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_optName_3567_, v___x_3553_);
v___x_3575_ = lean_string_append(v___x_3573_, v___x_3574_);
lean_dec_ref(v___x_3574_);
v___x_3576_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__4___closed__3));
v___x_3577_ = lean_string_append(v___x_3575_, v___x_3576_);
v___x_3578_ = l_IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17(v___x_3577_);
if (lean_ptr_tag(v___x_3578_) == 0)
{
lean_object* v___x_3579_; lean_object* v___x_3581_; 
lean_dec_ref_known(v___x_3578_, 1);
lean_del_object(v___x_3558_);
v___x_3579_ = lean_box(v___x_3553_);
if (v_isShared_3564_ == 0)
{
lean_ctor_set(v___x_3563_, 1, v___x_3579_);
v___x_3581_ = v___x_3563_;
goto v_reusejp_3580_;
}
else
{
lean_object* v_reuseFailAlloc_3582_; 
v_reuseFailAlloc_3582_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3582_, 0, v_fst_3560_);
lean_ctor_set(v_reuseFailAlloc_3582_, 1, v___x_3579_);
v___x_3581_ = v_reuseFailAlloc_3582_;
goto v_reusejp_3580_;
}
v_reusejp_3580_:
{
v_a_3549_ = v___x_3581_;
goto v___jp_3548_;
}
}
else
{
lean_object* v_a_3583_; lean_object* v___x_3585_; uint8_t v_isShared_3586_; uint8_t v_isSharedCheck_3596_; 
lean_del_object(v___x_3563_);
lean_dec(v_fst_3560_);
lean_dec(v___x_3540_);
lean_dec(v_sp_3539_);
lean_dec_ref(v_fst_3538_);
v_a_3583_ = lean_ctor_get(v___x_3578_, 0);
v_isSharedCheck_3596_ = !lean_is_exclusive(v___x_3578_);
if (v_isSharedCheck_3596_ == 0)
{
v___x_3585_ = v___x_3578_;
v_isShared_3586_ = v_isSharedCheck_3596_;
goto v_resetjp_3584_;
}
else
{
lean_inc(v_a_3583_);
lean_dec(v___x_3578_);
v___x_3585_ = lean_box(0);
v_isShared_3586_ = v_isSharedCheck_3596_;
goto v_resetjp_3584_;
}
v_resetjp_3584_:
{
lean_object* v___x_3587_; lean_object* v___x_3588_; lean_object* v___x_3589_; lean_object* v___x_3591_; 
v___x_3587_ = lean_io_error_to_string(v_a_3583_);
v___x_3588_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3588_, 0, v___x_3587_);
v___x_3589_ = l_Lean_MessageData_ofFormat(v___x_3588_);
lean_inc(v_ref_3568_);
if (v_isShared_3559_ == 0)
{
lean_ctor_set(v___x_3558_, 1, v___x_3589_);
lean_ctor_set(v___x_3558_, 0, v_ref_3568_);
v___x_3591_ = v___x_3558_;
goto v_reusejp_3590_;
}
else
{
lean_object* v_reuseFailAlloc_3595_; 
v_reuseFailAlloc_3595_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3595_, 0, v_ref_3568_);
lean_ctor_set(v_reuseFailAlloc_3595_, 1, v___x_3589_);
v___x_3591_ = v_reuseFailAlloc_3595_;
goto v_reusejp_3590_;
}
v_reusejp_3590_:
{
lean_object* v___x_3593_; 
if (v_isShared_3586_ == 0)
{
lean_ctor_set(v___x_3585_, 0, v___x_3591_);
v___x_3593_ = v___x_3585_;
goto v_reusejp_3592_;
}
else
{
lean_object* v_reuseFailAlloc_3594_; 
v_reuseFailAlloc_3594_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3594_, 0, v___x_3591_);
v___x_3593_ = v_reuseFailAlloc_3594_;
goto v_reusejp_3592_;
}
v_reusejp_3592_:
{
return v___x_3593_;
}
}
}
}
}
}
else
{
lean_object* v_a_3675_; lean_object* v___x_3677_; uint8_t v_isShared_3678_; uint8_t v_isSharedCheck_3682_; 
lean_del_object(v___x_3563_);
lean_dec(v_snd_3561_);
lean_dec(v_fst_3560_);
lean_del_object(v___x_3558_);
lean_dec(v_fst_3556_);
lean_dec(v___x_3540_);
lean_dec(v_sp_3539_);
lean_dec_ref(v_fst_3538_);
v_a_3675_ = lean_ctor_get(v___x_3565_, 0);
v_isSharedCheck_3682_ = !lean_is_exclusive(v___x_3565_);
if (v_isSharedCheck_3682_ == 0)
{
v___x_3677_ = v___x_3565_;
v_isShared_3678_ = v_isSharedCheck_3682_;
goto v_resetjp_3676_;
}
else
{
lean_inc(v_a_3675_);
lean_dec(v___x_3565_);
v___x_3677_ = lean_box(0);
v_isShared_3678_ = v_isSharedCheck_3682_;
goto v_resetjp_3676_;
}
v_resetjp_3676_:
{
lean_object* v___x_3680_; 
if (v_isShared_3678_ == 0)
{
v___x_3680_ = v___x_3677_;
goto v_reusejp_3679_;
}
else
{
lean_object* v_reuseFailAlloc_3681_; 
v_reuseFailAlloc_3681_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3681_, 0, v_a_3675_);
v___x_3680_ = v_reuseFailAlloc_3681_;
goto v_reusejp_3679_;
}
v_reusejp_3679_:
{
return v___x_3680_;
}
}
}
}
}
}
v___jp_3548_:
{
size_t v___x_3550_; size_t v___x_3551_; 
v___x_3550_ = ((size_t)1ULL);
v___x_3551_ = lean_usize_add(v_i_3543_, v___x_3550_);
v_i_3543_ = v___x_3551_;
v_b_3544_ = v_a_3549_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__1___boxed(lean_object* v_fst_3686_, lean_object* v_sp_3687_, lean_object* v___x_3688_, lean_object* v_as_3689_, lean_object* v_sz_3690_, lean_object* v_i_3691_, lean_object* v_b_3692_, lean_object* v___y_3693_, lean_object* v___y_3694_, lean_object* v___y_3695_){
_start:
{
size_t v_sz_boxed_3696_; size_t v_i_boxed_3697_; lean_object* v_res_3698_; 
v_sz_boxed_3696_ = lean_unbox_usize(v_sz_3690_);
lean_dec(v_sz_3690_);
v_i_boxed_3697_ = lean_unbox_usize(v_i_3691_);
lean_dec(v_i_3691_);
v_res_3698_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__1(v_fst_3686_, v_sp_3687_, v___x_3688_, v_as_3689_, v_sz_boxed_3696_, v_i_boxed_3697_, v_b_3692_, v___y_3693_, v___y_3694_);
lean_dec(v___y_3694_);
lean_dec_ref(v___y_3693_);
lean_dec_ref(v_as_3689_);
return v_res_3698_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__2(lean_object* v_x_3699_, lean_object* v_x_3700_){
_start:
{
if (!lean_is_scalar(v_x_3700_))
{
lean_object* v_key_3701_; lean_object* v_value_3702_; lean_object* v_tail_3703_; lean_object* v___x_3704_; lean_object* v___x_3705_; 
v_key_3701_ = lean_ctor_get(v_x_3700_, 0);
v_value_3702_ = lean_ctor_get(v_x_3700_, 1);
v_tail_3703_ = lean_ctor_get(v_x_3700_, 2);
lean_inc(v_value_3702_);
lean_inc(v_key_3701_);
v___x_3704_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3704_, 0, v_key_3701_);
lean_ctor_set(v___x_3704_, 1, v_value_3702_);
v___x_3705_ = lean_array_push(v_x_3699_, v___x_3704_);
v_x_3699_ = v___x_3705_;
v_x_3700_ = v_tail_3703_;
goto _start;
}
else
{
return v_x_3699_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__2___boxed(lean_object* v_x_3707_, lean_object* v_x_3708_){
_start:
{
lean_object* v_res_3709_; 
v_res_3709_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__2(v_x_3707_, v_x_3708_);
lean_dec(v_x_3708_);
return v_res_3709_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__3(lean_object* v_as_3710_, size_t v_i_3711_, size_t v_stop_3712_, lean_object* v_b_3713_){
_start:
{
uint8_t v___x_3714_; 
v___x_3714_ = lean_usize_dec_eq(v_i_3711_, v_stop_3712_);
if (v___x_3714_ == 0)
{
lean_object* v___x_3715_; lean_object* v___x_3716_; size_t v___x_3717_; size_t v___x_3718_; 
v___x_3715_ = lean_array_uget_borrowed(v_as_3710_, v_i_3711_);
v___x_3716_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__2(v_b_3713_, v___x_3715_);
v___x_3717_ = ((size_t)1ULL);
v___x_3718_ = lean_usize_add(v_i_3711_, v___x_3717_);
v_i_3711_ = v___x_3718_;
v_b_3713_ = v___x_3716_;
goto _start;
}
else
{
return v_b_3713_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__3___boxed(lean_object* v_as_3720_, lean_object* v_i_3721_, lean_object* v_stop_3722_, lean_object* v_b_3723_){
_start:
{
size_t v_i_boxed_3724_; size_t v_stop_boxed_3725_; lean_object* v_res_3726_; 
v_i_boxed_3724_ = lean_unbox_usize(v_i_3721_);
lean_dec(v_i_3721_);
v_stop_boxed_3725_ = lean_unbox_usize(v_stop_3722_);
lean_dec(v_stop_3722_);
v_res_3726_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__3(v_as_3720_, v_i_boxed_3724_, v_stop_boxed_3725_, v_b_3723_);
lean_dec_ref(v_as_3720_);
return v_res_3726_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__4(lean_object* v_sp_3727_, lean_object* v___x_3728_, lean_object* v_as_3729_, size_t v_sz_3730_, size_t v_i_3731_, lean_object* v_b_3732_, lean_object* v___y_3733_, lean_object* v___y_3734_){
_start:
{
uint8_t v___x_3736_; 
v___x_3736_ = lean_usize_dec_lt(v_i_3731_, v_sz_3730_);
if (v___x_3736_ == 0)
{
lean_object* v___x_3737_; 
lean_dec(v___x_3728_);
lean_dec(v_sp_3727_);
v___x_3737_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3737_, 0, v_b_3732_);
return v___x_3737_;
}
else
{
lean_object* v_a_3738_; lean_object* v_fst_3739_; lean_object* v_snd_3740_; lean_object* v_fst_3741_; lean_object* v_snd_3742_; lean_object* v___x_3744_; uint8_t v_isShared_3745_; uint8_t v_isSharedCheck_3776_; 
v_a_3738_ = lean_array_uget_borrowed(v_as_3729_, v_i_3731_);
v_fst_3739_ = lean_ctor_get(v_a_3738_, 0);
v_snd_3740_ = lean_ctor_get(v_a_3738_, 1);
v_fst_3741_ = lean_ctor_get(v_b_3732_, 0);
v_snd_3742_ = lean_ctor_get(v_b_3732_, 1);
v_isSharedCheck_3776_ = !lean_is_exclusive(v_b_3732_);
if (v_isSharedCheck_3776_ == 0)
{
v___x_3744_ = v_b_3732_;
v_isShared_3745_ = v_isSharedCheck_3776_;
goto v_resetjp_3743_;
}
else
{
lean_inc(v_snd_3742_);
lean_inc(v_fst_3741_);
lean_dec(v_b_3732_);
v___x_3744_ = lean_box(0);
v_isShared_3745_ = v_isSharedCheck_3776_;
goto v_resetjp_3743_;
}
v_resetjp_3743_:
{
lean_object* v___y_3747_; lean_object* v_size_3767_; lean_object* v_buckets_3768_; lean_object* v___x_3769_; lean_object* v___x_3770_; lean_object* v___x_3771_; uint8_t v___x_3772_; 
v_size_3767_ = lean_ctor_get(v_snd_3740_, 0);
v_buckets_3768_ = lean_ctor_get(v_snd_3740_, 1);
v___x_3769_ = lean_mk_empty_array_with_capacity(v_size_3767_);
v___x_3770_ = lean_unsigned_to_nat(0u);
v___x_3771_ = lean_array_get_size(v_buckets_3768_);
v___x_3772_ = lean_nat_dec_lt(v___x_3770_, v___x_3771_);
if (v___x_3772_ == 0)
{
v___y_3747_ = v___x_3769_;
goto v___jp_3746_;
}
else
{
size_t v___x_3773_; size_t v___x_3774_; lean_object* v___x_3775_; 
v___x_3773_ = ((size_t)0ULL);
v___x_3774_ = lean_usize_of_nat(v___x_3771_);
v___x_3775_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__3(v_buckets_3768_, v___x_3773_, v___x_3774_, v___x_3769_);
v___y_3747_ = v___x_3775_;
goto v___jp_3746_;
}
v___jp_3746_:
{
lean_object* v___x_3749_; 
if (v_isShared_3745_ == 0)
{
v___x_3749_ = v___x_3744_;
goto v_reusejp_3748_;
}
else
{
lean_object* v_reuseFailAlloc_3766_; 
v_reuseFailAlloc_3766_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3766_, 0, v_fst_3741_);
lean_ctor_set(v_reuseFailAlloc_3766_, 1, v_snd_3742_);
v___x_3749_ = v_reuseFailAlloc_3766_;
goto v_reusejp_3748_;
}
v_reusejp_3748_:
{
size_t v_sz_3750_; size_t v___x_3751_; lean_object* v___x_3752_; 
v_sz_3750_ = lean_array_size(v___y_3747_);
v___x_3751_ = ((size_t)0ULL);
lean_inc(v___x_3728_);
lean_inc(v_sp_3727_);
lean_inc(v_fst_3739_);
v___x_3752_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__1(v_fst_3739_, v_sp_3727_, v___x_3728_, v___y_3747_, v_sz_3750_, v___x_3751_, v___x_3749_, v___y_3733_, v___y_3734_);
lean_dec_ref(v___y_3747_);
if (lean_ptr_tag(v___x_3752_) == 0)
{
lean_object* v_a_3753_; lean_object* v_fst_3754_; lean_object* v_snd_3755_; lean_object* v___x_3757_; uint8_t v_isShared_3758_; uint8_t v_isSharedCheck_3765_; 
v_a_3753_ = lean_ctor_get(v___x_3752_, 0);
lean_inc(v_a_3753_);
lean_dec_ref_known(v___x_3752_, 1);
v_fst_3754_ = lean_ctor_get(v_a_3753_, 0);
v_snd_3755_ = lean_ctor_get(v_a_3753_, 1);
v_isSharedCheck_3765_ = !lean_is_exclusive(v_a_3753_);
if (v_isSharedCheck_3765_ == 0)
{
v___x_3757_ = v_a_3753_;
v_isShared_3758_ = v_isSharedCheck_3765_;
goto v_resetjp_3756_;
}
else
{
lean_inc(v_snd_3755_);
lean_inc(v_fst_3754_);
lean_dec(v_a_3753_);
v___x_3757_ = lean_box(0);
v_isShared_3758_ = v_isSharedCheck_3765_;
goto v_resetjp_3756_;
}
v_resetjp_3756_:
{
lean_object* v___x_3760_; 
if (v_isShared_3758_ == 0)
{
v___x_3760_ = v___x_3757_;
goto v_reusejp_3759_;
}
else
{
lean_object* v_reuseFailAlloc_3764_; 
v_reuseFailAlloc_3764_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3764_, 0, v_fst_3754_);
lean_ctor_set(v_reuseFailAlloc_3764_, 1, v_snd_3755_);
v___x_3760_ = v_reuseFailAlloc_3764_;
goto v_reusejp_3759_;
}
v_reusejp_3759_:
{
size_t v___x_3761_; size_t v___x_3762_; 
v___x_3761_ = ((size_t)1ULL);
v___x_3762_ = lean_usize_add(v_i_3731_, v___x_3761_);
v_i_3731_ = v___x_3762_;
v_b_3732_ = v___x_3760_;
goto _start;
}
}
}
else
{
lean_dec(v___x_3728_);
lean_dec(v_sp_3727_);
return v___x_3752_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__4___boxed(lean_object* v_sp_3777_, lean_object* v___x_3778_, lean_object* v_as_3779_, lean_object* v_sz_3780_, lean_object* v_i_3781_, lean_object* v_b_3782_, lean_object* v___y_3783_, lean_object* v___y_3784_, lean_object* v___y_3785_){
_start:
{
size_t v_sz_boxed_3786_; size_t v_i_boxed_3787_; lean_object* v_res_3788_; 
v_sz_boxed_3786_ = lean_unbox_usize(v_sz_3780_);
lean_dec(v_sz_3780_);
v_i_boxed_3787_ = lean_unbox_usize(v_i_3781_);
lean_dec(v_i_3781_);
v_res_3788_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__4(v_sp_3777_, v___x_3778_, v_as_3779_, v_sz_boxed_3786_, v_i_boxed_3787_, v_b_3782_, v___y_3783_, v___y_3784_);
lean_dec(v___y_3784_);
lean_dec_ref(v___y_3783_);
lean_dec_ref(v_as_3779_);
return v_res_3788_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__10(uint8_t v___y_3789_, lean_object* v_as_3790_, size_t v_i_3791_, size_t v_stop_3792_){
_start:
{
uint8_t v___x_3793_; 
v___x_3793_ = lean_usize_dec_eq(v_i_3791_, v_stop_3792_);
if (v___x_3793_ == 0)
{
lean_object* v___x_3794_; lean_object* v_snd_3795_; lean_object* v_size_3796_; uint8_t v___x_3797_; lean_object* v___x_3798_; uint8_t v___x_3799_; 
v___x_3794_ = lean_array_uget_borrowed(v_as_3790_, v_i_3791_);
v_snd_3795_ = lean_ctor_get(v___x_3794_, 1);
v_size_3796_ = lean_ctor_get(v_snd_3795_, 0);
v___x_3797_ = 1;
v___x_3798_ = lean_unsigned_to_nat(0u);
v___x_3799_ = lean_nat_dec_eq(v_size_3796_, v___x_3798_);
if (v___x_3799_ == 0)
{
return v___x_3797_;
}
else
{
if (v___y_3789_ == 0)
{
size_t v___x_3800_; size_t v___x_3801_; 
v___x_3800_ = ((size_t)1ULL);
v___x_3801_ = lean_usize_add(v_i_3791_, v___x_3800_);
v_i_3791_ = v___x_3801_;
goto _start;
}
else
{
return v___x_3797_;
}
}
}
else
{
uint8_t v___x_3803_; 
v___x_3803_ = 0;
return v___x_3803_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__10___boxed(lean_object* v___y_3804_, lean_object* v_as_3805_, lean_object* v_i_3806_, lean_object* v_stop_3807_){
_start:
{
uint8_t v___y_15656__boxed_3808_; size_t v_i_boxed_3809_; size_t v_stop_boxed_3810_; uint8_t v_res_3811_; lean_object* v_r_3812_; 
v___y_15656__boxed_3808_ = lean_unbox(v___y_3804_);
v_i_boxed_3809_ = lean_unbox_usize(v_i_3806_);
lean_dec(v_i_3806_);
v_stop_boxed_3810_ = lean_unbox_usize(v_stop_3807_);
lean_dec(v_stop_3807_);
v_res_3811_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__10(v___y_15656__boxed_3808_, v_as_3805_, v_i_boxed_3809_, v_stop_boxed_3810_);
lean_dec_ref(v_as_3805_);
v_r_3812_ = lean_box(v_res_3811_);
return v_r_3812_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__6___redArg(lean_object* v_k_3813_, lean_object* v_v_3814_, lean_object* v_t_3815_){
_start:
{
lean_object* v___y_3817_; lean_object* v___y_3818_; lean_object* v___y_3819_; lean_object* v___y_3820_; lean_object* v___y_3821_; lean_object* v___y_3822_; lean_object* v___y_3823_; lean_object* v___y_3824_; lean_object* v___y_3825_; lean_object* v___y_3826_; 
if (!lean_is_scalar(v_t_3815_))
{
lean_object* v_size_3830_; lean_object* v_k_3831_; lean_object* v_v_3832_; lean_object* v_l_3833_; lean_object* v_r_3834_; lean_object* v___x_3836_; uint8_t v_isShared_3837_; uint8_t v_isSharedCheck_4094_; 
v_size_3830_ = lean_ctor_get(v_t_3815_, 0);
v_k_3831_ = lean_ctor_get(v_t_3815_, 1);
v_v_3832_ = lean_ctor_get(v_t_3815_, 2);
v_l_3833_ = lean_ctor_get(v_t_3815_, 3);
v_r_3834_ = lean_ctor_get(v_t_3815_, 4);
v_isSharedCheck_4094_ = !lean_is_exclusive(v_t_3815_);
if (v_isSharedCheck_4094_ == 0)
{
v___x_3836_ = v_t_3815_;
v_isShared_3837_ = v_isSharedCheck_4094_;
goto v_resetjp_3835_;
}
else
{
lean_inc(v_r_3834_);
lean_inc(v_l_3833_);
lean_inc(v_v_3832_);
lean_inc(v_k_3831_);
lean_inc(v_size_3830_);
lean_dec(v_t_3815_);
v___x_3836_ = lean_box(0);
v_isShared_3837_ = v_isSharedCheck_4094_;
goto v_resetjp_3835_;
}
v_resetjp_3835_:
{
lean_object* v___y_3839_; lean_object* v___y_3840_; lean_object* v___y_3841_; lean_object* v___y_3842_; lean_object* v___y_3843_; lean_object* v___y_3844_; lean_object* v___y_3845_; lean_object* v___y_3852_; lean_object* v___y_3853_; lean_object* v___y_3854_; lean_object* v___y_3855_; lean_object* v___y_3856_; lean_object* v___y_3857_; lean_object* v___y_3858_; lean_object* v___y_3859_; lean_object* v___y_3860_; lean_object* v___y_3861_; lean_object* v___y_3862_; lean_object* v___y_3863_; lean_object* v___y_3870_; lean_object* v___y_3871_; lean_object* v___y_3872_; lean_object* v___y_3873_; lean_object* v___y_3874_; lean_object* v___y_3875_; lean_object* v___y_3876_; lean_object* v___y_3877_; lean_object* v___y_3878_; lean_object* v___y_3879_; lean_object* v___y_3880_; lean_object* v___y_3881_; uint8_t v___y_3888_; lean_object* v_fst_4088_; lean_object* v_snd_4089_; lean_object* v_fst_4090_; lean_object* v_snd_4091_; uint8_t v___x_4092_; 
v_fst_4088_ = lean_ctor_get(v_k_3813_, 0);
v_snd_4089_ = lean_ctor_get(v_k_3813_, 1);
v_fst_4090_ = lean_ctor_get(v_k_3831_, 0);
v_snd_4091_ = lean_ctor_get(v_k_3831_, 1);
v___x_4092_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_fst_4088_, v_fst_4090_);
if (v___x_4092_ == 1)
{
uint8_t v___x_4093_; 
v___x_4093_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_snd_4089_, v_snd_4091_);
v___y_3888_ = v___x_4093_;
goto v___jp_3887_;
}
else
{
v___y_3888_ = v___x_4092_;
goto v___jp_3887_;
}
v___jp_3838_:
{
lean_object* v___x_3846_; lean_object* v___x_3848_; 
v___x_3846_ = lean_nat_add(v___y_3839_, v___y_3845_);
lean_dec(v___y_3845_);
lean_dec(v___y_3839_);
if (v_isShared_3837_ == 0)
{
lean_ctor_set(v___x_3836_, 3, v___y_3842_);
lean_ctor_set(v___x_3836_, 0, v___x_3846_);
v___x_3848_ = v___x_3836_;
goto v_reusejp_3847_;
}
else
{
lean_object* v_reuseFailAlloc_3850_; 
v_reuseFailAlloc_3850_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3850_, 0, v___x_3846_);
lean_ctor_set(v_reuseFailAlloc_3850_, 1, v_k_3831_);
lean_ctor_set(v_reuseFailAlloc_3850_, 2, v_v_3832_);
lean_ctor_set(v_reuseFailAlloc_3850_, 3, v___y_3842_);
lean_ctor_set(v_reuseFailAlloc_3850_, 4, v_r_3834_);
v___x_3848_ = v_reuseFailAlloc_3850_;
goto v_reusejp_3847_;
}
v_reusejp_3847_:
{
lean_object* v___x_3849_; 
v___x_3849_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3849_, 0, v___y_3840_);
lean_ctor_set(v___x_3849_, 1, v___y_3844_);
lean_ctor_set(v___x_3849_, 2, v___y_3841_);
lean_ctor_set(v___x_3849_, 3, v___y_3843_);
lean_ctor_set(v___x_3849_, 4, v___x_3848_);
return v___x_3849_;
}
}
v___jp_3851_:
{
lean_object* v___x_3864_; lean_object* v___x_3865_; lean_object* v___x_3866_; 
v___x_3864_ = lean_nat_add(v___y_3861_, v___y_3863_);
lean_dec(v___y_3863_);
lean_dec(v___y_3861_);
v___x_3865_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3865_, 0, v___x_3864_);
lean_ctor_set(v___x_3865_, 1, v___y_3852_);
lean_ctor_set(v___x_3865_, 2, v___y_3859_);
lean_ctor_set(v___x_3865_, 3, v___y_3857_);
lean_ctor_set(v___x_3865_, 4, v___y_3858_);
v___x_3866_ = lean_nat_add(v___y_3853_, v___y_3854_);
lean_dec(v___y_3854_);
if (!lean_is_scalar(v___y_3860_))
{
lean_object* v_size_3867_; 
v_size_3867_ = lean_ctor_get(v___y_3860_, 0);
lean_inc(v_size_3867_);
v___y_3839_ = v___x_3866_;
v___y_3840_ = v___y_3855_;
v___y_3841_ = v___y_3856_;
v___y_3842_ = v___y_3860_;
v___y_3843_ = v___x_3865_;
v___y_3844_ = v___y_3862_;
v___y_3845_ = v_size_3867_;
goto v___jp_3838_;
}
else
{
lean_object* v___x_3868_; 
v___x_3868_ = lean_unsigned_to_nat(0u);
v___y_3839_ = v___x_3866_;
v___y_3840_ = v___y_3855_;
v___y_3841_ = v___y_3856_;
v___y_3842_ = v___y_3860_;
v___y_3843_ = v___x_3865_;
v___y_3844_ = v___y_3862_;
v___y_3845_ = v___x_3868_;
goto v___jp_3838_;
}
}
v___jp_3869_:
{
lean_object* v___x_3882_; lean_object* v___x_3883_; lean_object* v___x_3884_; 
v___x_3882_ = lean_nat_add(v___y_3877_, v___y_3881_);
lean_dec(v___y_3881_);
lean_dec(v___y_3877_);
v___x_3883_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3883_, 0, v___x_3882_);
lean_ctor_set(v___x_3883_, 1, v_k_3831_);
lean_ctor_set(v___x_3883_, 2, v_v_3832_);
lean_ctor_set(v___x_3883_, 3, v_l_3833_);
lean_ctor_set(v___x_3883_, 4, v___y_3874_);
v___x_3884_ = lean_nat_add(v___y_3880_, v___y_3878_);
lean_dec(v___y_3878_);
if (!lean_is_scalar(v___y_3873_))
{
lean_object* v_size_3885_; 
v_size_3885_ = lean_ctor_get(v___y_3873_, 0);
lean_inc(v_size_3885_);
v___y_3817_ = v___x_3883_;
v___y_3818_ = v___y_3872_;
v___y_3819_ = v___y_3871_;
v___y_3820_ = v___y_3870_;
v___y_3821_ = v___y_3873_;
v___y_3822_ = v___x_3884_;
v___y_3823_ = v___y_3876_;
v___y_3824_ = v___y_3875_;
v___y_3825_ = v___y_3879_;
v___y_3826_ = v_size_3885_;
goto v___jp_3816_;
}
else
{
lean_object* v___x_3886_; 
v___x_3886_ = lean_unsigned_to_nat(0u);
v___y_3817_ = v___x_3883_;
v___y_3818_ = v___y_3872_;
v___y_3819_ = v___y_3871_;
v___y_3820_ = v___y_3870_;
v___y_3821_ = v___y_3873_;
v___y_3822_ = v___x_3884_;
v___y_3823_ = v___y_3876_;
v___y_3824_ = v___y_3875_;
v___y_3825_ = v___y_3879_;
v___y_3826_ = v___x_3886_;
goto v___jp_3816_;
}
}
v___jp_3887_:
{
switch(v___y_3888_)
{
case 0:
{
lean_object* v_impl_3889_; lean_object* v___x_3890_; 
lean_dec(v_size_3830_);
v_impl_3889_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__6___redArg(v_k_3813_, v_v_3814_, v_l_3833_);
v___x_3890_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_3834_))
{
lean_object* v_size_3891_; lean_object* v_size_3892_; lean_object* v_k_3893_; lean_object* v_v_3894_; lean_object* v_l_3895_; lean_object* v_r_3896_; lean_object* v___x_3897_; lean_object* v___x_3898_; uint8_t v___x_3899_; 
v_size_3891_ = lean_ctor_get(v_r_3834_, 0);
v_size_3892_ = lean_ctor_get(v_impl_3889_, 0);
v_k_3893_ = lean_ctor_get(v_impl_3889_, 1);
v_v_3894_ = lean_ctor_get(v_impl_3889_, 2);
v_l_3895_ = lean_ctor_get(v_impl_3889_, 3);
v_r_3896_ = lean_ctor_get(v_impl_3889_, 4);
v___x_3897_ = lean_unsigned_to_nat(3u);
v___x_3898_ = lean_nat_mul(v___x_3897_, v_size_3891_);
v___x_3899_ = lean_nat_dec_lt(v___x_3898_, v_size_3892_);
lean_dec(v___x_3898_);
if (v___x_3899_ == 0)
{
lean_object* v___x_3900_; lean_object* v___x_3901_; lean_object* v___x_3902_; 
lean_del_object(v___x_3836_);
v___x_3900_ = lean_nat_add(v___x_3890_, v_size_3892_);
v___x_3901_ = lean_nat_add(v___x_3900_, v_size_3891_);
lean_dec(v___x_3900_);
v___x_3902_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3902_, 0, v___x_3901_);
lean_ctor_set(v___x_3902_, 1, v_k_3831_);
lean_ctor_set(v___x_3902_, 2, v_v_3832_);
lean_ctor_set(v___x_3902_, 3, v_impl_3889_);
lean_ctor_set(v___x_3902_, 4, v_r_3834_);
return v___x_3902_;
}
else
{
lean_object* v___x_3904_; uint8_t v_isShared_3905_; uint8_t v_isSharedCheck_3939_; 
lean_inc(v_r_3896_);
lean_inc(v_l_3895_);
lean_inc(v_v_3894_);
lean_inc(v_k_3893_);
lean_inc(v_size_3892_);
v_isSharedCheck_3939_ = !lean_is_exclusive(v_impl_3889_);
if (v_isSharedCheck_3939_ == 0)
{
lean_object* v_unused_3940_; lean_object* v_unused_3941_; lean_object* v_unused_3942_; lean_object* v_unused_3943_; lean_object* v_unused_3944_; 
v_unused_3940_ = lean_ctor_get(v_impl_3889_, 4);
lean_dec(v_unused_3940_);
v_unused_3941_ = lean_ctor_get(v_impl_3889_, 3);
lean_dec(v_unused_3941_);
v_unused_3942_ = lean_ctor_get(v_impl_3889_, 2);
lean_dec(v_unused_3942_);
v_unused_3943_ = lean_ctor_get(v_impl_3889_, 1);
lean_dec(v_unused_3943_);
v_unused_3944_ = lean_ctor_get(v_impl_3889_, 0);
lean_dec(v_unused_3944_);
v___x_3904_ = v_impl_3889_;
v_isShared_3905_ = v_isSharedCheck_3939_;
goto v_resetjp_3903_;
}
else
{
lean_dec(v_impl_3889_);
v___x_3904_ = lean_box(0);
v_isShared_3905_ = v_isSharedCheck_3939_;
goto v_resetjp_3903_;
}
v_resetjp_3903_:
{
lean_object* v_size_3906_; lean_object* v_size_3907_; lean_object* v_k_3908_; lean_object* v_v_3909_; lean_object* v_l_3910_; lean_object* v_r_3911_; lean_object* v___x_3912_; lean_object* v___x_3913_; uint8_t v___x_3914_; 
v_size_3906_ = lean_ctor_get(v_l_3895_, 0);
v_size_3907_ = lean_ctor_get(v_r_3896_, 0);
v_k_3908_ = lean_ctor_get(v_r_3896_, 1);
v_v_3909_ = lean_ctor_get(v_r_3896_, 2);
v_l_3910_ = lean_ctor_get(v_r_3896_, 3);
v_r_3911_ = lean_ctor_get(v_r_3896_, 4);
v___x_3912_ = lean_unsigned_to_nat(2u);
v___x_3913_ = lean_nat_mul(v___x_3912_, v_size_3906_);
v___x_3914_ = lean_nat_dec_lt(v_size_3907_, v___x_3913_);
lean_dec(v___x_3913_);
if (v___x_3914_ == 0)
{
lean_object* v___x_3915_; lean_object* v___x_3916_; lean_object* v___x_3917_; 
lean_inc(v_r_3911_);
lean_inc(v_l_3910_);
lean_inc(v_v_3909_);
lean_inc(v_k_3908_);
lean_del_object(v___x_3904_);
lean_dec(v_r_3896_);
v___x_3915_ = lean_nat_add(v___x_3890_, v_size_3892_);
lean_dec(v_size_3892_);
v___x_3916_ = lean_nat_add(v___x_3915_, v_size_3891_);
lean_dec(v___x_3915_);
v___x_3917_ = lean_nat_add(v___x_3890_, v_size_3906_);
if (!lean_is_scalar(v_l_3910_))
{
lean_object* v_size_3918_; 
v_size_3918_ = lean_ctor_get(v_l_3910_, 0);
lean_inc(v_size_3918_);
lean_inc(v_size_3891_);
v___y_3852_ = v_k_3893_;
v___y_3853_ = v___x_3890_;
v___y_3854_ = v_size_3891_;
v___y_3855_ = v___x_3916_;
v___y_3856_ = v_v_3909_;
v___y_3857_ = v_l_3895_;
v___y_3858_ = v_l_3910_;
v___y_3859_ = v_v_3894_;
v___y_3860_ = v_r_3911_;
v___y_3861_ = v___x_3917_;
v___y_3862_ = v_k_3908_;
v___y_3863_ = v_size_3918_;
goto v___jp_3851_;
}
else
{
lean_object* v___x_3919_; 
v___x_3919_ = lean_unsigned_to_nat(0u);
lean_inc(v_size_3891_);
v___y_3852_ = v_k_3893_;
v___y_3853_ = v___x_3890_;
v___y_3854_ = v_size_3891_;
v___y_3855_ = v___x_3916_;
v___y_3856_ = v_v_3909_;
v___y_3857_ = v_l_3895_;
v___y_3858_ = v_l_3910_;
v___y_3859_ = v_v_3894_;
v___y_3860_ = v_r_3911_;
v___y_3861_ = v___x_3917_;
v___y_3862_ = v_k_3908_;
v___y_3863_ = v___x_3919_;
goto v___jp_3851_;
}
}
else
{
lean_object* v___x_3920_; lean_object* v___x_3921_; lean_object* v___x_3922_; lean_object* v___x_3923_; lean_object* v___x_3925_; 
lean_del_object(v___x_3836_);
v___x_3920_ = lean_nat_add(v___x_3890_, v_size_3892_);
lean_dec(v_size_3892_);
v___x_3921_ = lean_nat_add(v___x_3920_, v_size_3891_);
lean_dec(v___x_3920_);
v___x_3922_ = lean_nat_add(v___x_3890_, v_size_3891_);
v___x_3923_ = lean_nat_add(v___x_3922_, v_size_3907_);
lean_dec(v___x_3922_);
lean_inc_ref(v_r_3834_);
if (v_isShared_3905_ == 0)
{
lean_ctor_set(v___x_3904_, 4, v_r_3834_);
lean_ctor_set(v___x_3904_, 3, v_r_3896_);
lean_ctor_set(v___x_3904_, 2, v_v_3832_);
lean_ctor_set(v___x_3904_, 1, v_k_3831_);
lean_ctor_set(v___x_3904_, 0, v___x_3923_);
v___x_3925_ = v___x_3904_;
goto v_reusejp_3924_;
}
else
{
lean_object* v_reuseFailAlloc_3938_; 
v_reuseFailAlloc_3938_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3938_, 0, v___x_3923_);
lean_ctor_set(v_reuseFailAlloc_3938_, 1, v_k_3831_);
lean_ctor_set(v_reuseFailAlloc_3938_, 2, v_v_3832_);
lean_ctor_set(v_reuseFailAlloc_3938_, 3, v_r_3896_);
lean_ctor_set(v_reuseFailAlloc_3938_, 4, v_r_3834_);
v___x_3925_ = v_reuseFailAlloc_3938_;
goto v_reusejp_3924_;
}
v_reusejp_3924_:
{
lean_object* v___x_3927_; uint8_t v_isShared_3928_; uint8_t v_isSharedCheck_3932_; 
v_isSharedCheck_3932_ = !lean_is_exclusive(v_r_3834_);
if (v_isSharedCheck_3932_ == 0)
{
lean_object* v_unused_3933_; lean_object* v_unused_3934_; lean_object* v_unused_3935_; lean_object* v_unused_3936_; lean_object* v_unused_3937_; 
v_unused_3933_ = lean_ctor_get(v_r_3834_, 4);
lean_dec(v_unused_3933_);
v_unused_3934_ = lean_ctor_get(v_r_3834_, 3);
lean_dec(v_unused_3934_);
v_unused_3935_ = lean_ctor_get(v_r_3834_, 2);
lean_dec(v_unused_3935_);
v_unused_3936_ = lean_ctor_get(v_r_3834_, 1);
lean_dec(v_unused_3936_);
v_unused_3937_ = lean_ctor_get(v_r_3834_, 0);
lean_dec(v_unused_3937_);
v___x_3927_ = v_r_3834_;
v_isShared_3928_ = v_isSharedCheck_3932_;
goto v_resetjp_3926_;
}
else
{
lean_dec(v_r_3834_);
v___x_3927_ = lean_box(0);
v_isShared_3928_ = v_isSharedCheck_3932_;
goto v_resetjp_3926_;
}
v_resetjp_3926_:
{
lean_object* v___x_3930_; 
if (v_isShared_3928_ == 0)
{
lean_ctor_set(v___x_3927_, 4, v___x_3925_);
lean_ctor_set(v___x_3927_, 3, v_l_3895_);
lean_ctor_set(v___x_3927_, 2, v_v_3894_);
lean_ctor_set(v___x_3927_, 1, v_k_3893_);
lean_ctor_set(v___x_3927_, 0, v___x_3921_);
v___x_3930_ = v___x_3927_;
goto v_reusejp_3929_;
}
else
{
lean_object* v_reuseFailAlloc_3931_; 
v_reuseFailAlloc_3931_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3931_, 0, v___x_3921_);
lean_ctor_set(v_reuseFailAlloc_3931_, 1, v_k_3893_);
lean_ctor_set(v_reuseFailAlloc_3931_, 2, v_v_3894_);
lean_ctor_set(v_reuseFailAlloc_3931_, 3, v_l_3895_);
lean_ctor_set(v_reuseFailAlloc_3931_, 4, v___x_3925_);
v___x_3930_ = v_reuseFailAlloc_3931_;
goto v_reusejp_3929_;
}
v_reusejp_3929_:
{
return v___x_3930_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_3945_; 
lean_del_object(v___x_3836_);
v_l_3945_ = lean_ctor_get(v_impl_3889_, 3);
if (!lean_is_scalar(v_l_3945_))
{
lean_object* v_r_3946_; lean_object* v_k_3947_; lean_object* v_v_3948_; lean_object* v___x_3950_; uint8_t v_isShared_3951_; uint8_t v_isSharedCheck_3957_; 
lean_inc_ref(v_l_3945_);
v_r_3946_ = lean_ctor_get(v_impl_3889_, 4);
v_k_3947_ = lean_ctor_get(v_impl_3889_, 1);
v_v_3948_ = lean_ctor_get(v_impl_3889_, 2);
v_isSharedCheck_3957_ = !lean_is_exclusive(v_impl_3889_);
if (v_isSharedCheck_3957_ == 0)
{
lean_object* v_unused_3958_; lean_object* v_unused_3959_; 
v_unused_3958_ = lean_ctor_get(v_impl_3889_, 3);
lean_dec(v_unused_3958_);
v_unused_3959_ = lean_ctor_get(v_impl_3889_, 0);
lean_dec(v_unused_3959_);
v___x_3950_ = v_impl_3889_;
v_isShared_3951_ = v_isSharedCheck_3957_;
goto v_resetjp_3949_;
}
else
{
lean_inc(v_r_3946_);
lean_inc(v_v_3948_);
lean_inc(v_k_3947_);
lean_dec(v_impl_3889_);
v___x_3950_ = lean_box(0);
v_isShared_3951_ = v_isSharedCheck_3957_;
goto v_resetjp_3949_;
}
v_resetjp_3949_:
{
lean_object* v___x_3952_; lean_object* v___x_3954_; 
v___x_3952_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_3946_);
if (v_isShared_3951_ == 0)
{
lean_ctor_set(v___x_3950_, 3, v_r_3946_);
lean_ctor_set(v___x_3950_, 2, v_v_3832_);
lean_ctor_set(v___x_3950_, 1, v_k_3831_);
lean_ctor_set(v___x_3950_, 0, v___x_3890_);
v___x_3954_ = v___x_3950_;
goto v_reusejp_3953_;
}
else
{
lean_object* v_reuseFailAlloc_3956_; 
v_reuseFailAlloc_3956_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3956_, 0, v___x_3890_);
lean_ctor_set(v_reuseFailAlloc_3956_, 1, v_k_3831_);
lean_ctor_set(v_reuseFailAlloc_3956_, 2, v_v_3832_);
lean_ctor_set(v_reuseFailAlloc_3956_, 3, v_r_3946_);
lean_ctor_set(v_reuseFailAlloc_3956_, 4, v_r_3946_);
v___x_3954_ = v_reuseFailAlloc_3956_;
goto v_reusejp_3953_;
}
v_reusejp_3953_:
{
lean_object* v___x_3955_; 
v___x_3955_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3955_, 0, v___x_3952_);
lean_ctor_set(v___x_3955_, 1, v_k_3947_);
lean_ctor_set(v___x_3955_, 2, v_v_3948_);
lean_ctor_set(v___x_3955_, 3, v_l_3945_);
lean_ctor_set(v___x_3955_, 4, v___x_3954_);
return v___x_3955_;
}
}
}
else
{
lean_object* v_r_3960_; 
v_r_3960_ = lean_ctor_get(v_impl_3889_, 4);
lean_inc(v_r_3960_);
if (!lean_is_scalar(v_r_3960_))
{
lean_object* v_k_3961_; lean_object* v_v_3962_; lean_object* v___x_3964_; uint8_t v_isShared_3965_; uint8_t v_isSharedCheck_3983_; 
lean_inc(v_l_3945_);
v_k_3961_ = lean_ctor_get(v_impl_3889_, 1);
v_v_3962_ = lean_ctor_get(v_impl_3889_, 2);
v_isSharedCheck_3983_ = !lean_is_exclusive(v_impl_3889_);
if (v_isSharedCheck_3983_ == 0)
{
lean_object* v_unused_3984_; lean_object* v_unused_3985_; lean_object* v_unused_3986_; 
v_unused_3984_ = lean_ctor_get(v_impl_3889_, 4);
lean_dec(v_unused_3984_);
v_unused_3985_ = lean_ctor_get(v_impl_3889_, 3);
lean_dec(v_unused_3985_);
v_unused_3986_ = lean_ctor_get(v_impl_3889_, 0);
lean_dec(v_unused_3986_);
v___x_3964_ = v_impl_3889_;
v_isShared_3965_ = v_isSharedCheck_3983_;
goto v_resetjp_3963_;
}
else
{
lean_inc(v_v_3962_);
lean_inc(v_k_3961_);
lean_dec(v_impl_3889_);
v___x_3964_ = lean_box(0);
v_isShared_3965_ = v_isSharedCheck_3983_;
goto v_resetjp_3963_;
}
v_resetjp_3963_:
{
lean_object* v_k_3966_; lean_object* v_v_3967_; lean_object* v___x_3969_; uint8_t v_isShared_3970_; uint8_t v_isSharedCheck_3979_; 
v_k_3966_ = lean_ctor_get(v_r_3960_, 1);
v_v_3967_ = lean_ctor_get(v_r_3960_, 2);
v_isSharedCheck_3979_ = !lean_is_exclusive(v_r_3960_);
if (v_isSharedCheck_3979_ == 0)
{
lean_object* v_unused_3980_; lean_object* v_unused_3981_; lean_object* v_unused_3982_; 
v_unused_3980_ = lean_ctor_get(v_r_3960_, 4);
lean_dec(v_unused_3980_);
v_unused_3981_ = lean_ctor_get(v_r_3960_, 3);
lean_dec(v_unused_3981_);
v_unused_3982_ = lean_ctor_get(v_r_3960_, 0);
lean_dec(v_unused_3982_);
v___x_3969_ = v_r_3960_;
v_isShared_3970_ = v_isSharedCheck_3979_;
goto v_resetjp_3968_;
}
else
{
lean_inc(v_v_3967_);
lean_inc(v_k_3966_);
lean_dec(v_r_3960_);
v___x_3969_ = lean_box(0);
v_isShared_3970_ = v_isSharedCheck_3979_;
goto v_resetjp_3968_;
}
v_resetjp_3968_:
{
lean_object* v___x_3971_; lean_object* v___x_3973_; 
v___x_3971_ = lean_unsigned_to_nat(3u);
if (v_isShared_3970_ == 0)
{
lean_ctor_set(v___x_3969_, 4, v_l_3945_);
lean_ctor_set(v___x_3969_, 3, v_l_3945_);
lean_ctor_set(v___x_3969_, 2, v_v_3962_);
lean_ctor_set(v___x_3969_, 1, v_k_3961_);
lean_ctor_set(v___x_3969_, 0, v___x_3890_);
v___x_3973_ = v___x_3969_;
goto v_reusejp_3972_;
}
else
{
lean_object* v_reuseFailAlloc_3978_; 
v_reuseFailAlloc_3978_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3978_, 0, v___x_3890_);
lean_ctor_set(v_reuseFailAlloc_3978_, 1, v_k_3961_);
lean_ctor_set(v_reuseFailAlloc_3978_, 2, v_v_3962_);
lean_ctor_set(v_reuseFailAlloc_3978_, 3, v_l_3945_);
lean_ctor_set(v_reuseFailAlloc_3978_, 4, v_l_3945_);
v___x_3973_ = v_reuseFailAlloc_3978_;
goto v_reusejp_3972_;
}
v_reusejp_3972_:
{
lean_object* v___x_3975_; 
if (v_isShared_3965_ == 0)
{
lean_ctor_set(v___x_3964_, 4, v_l_3945_);
lean_ctor_set(v___x_3964_, 2, v_v_3832_);
lean_ctor_set(v___x_3964_, 1, v_k_3831_);
lean_ctor_set(v___x_3964_, 0, v___x_3890_);
v___x_3975_ = v___x_3964_;
goto v_reusejp_3974_;
}
else
{
lean_object* v_reuseFailAlloc_3977_; 
v_reuseFailAlloc_3977_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3977_, 0, v___x_3890_);
lean_ctor_set(v_reuseFailAlloc_3977_, 1, v_k_3831_);
lean_ctor_set(v_reuseFailAlloc_3977_, 2, v_v_3832_);
lean_ctor_set(v_reuseFailAlloc_3977_, 3, v_l_3945_);
lean_ctor_set(v_reuseFailAlloc_3977_, 4, v_l_3945_);
v___x_3975_ = v_reuseFailAlloc_3977_;
goto v_reusejp_3974_;
}
v_reusejp_3974_:
{
lean_object* v___x_3976_; 
v___x_3976_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3976_, 0, v___x_3971_);
lean_ctor_set(v___x_3976_, 1, v_k_3966_);
lean_ctor_set(v___x_3976_, 2, v_v_3967_);
lean_ctor_set(v___x_3976_, 3, v___x_3973_);
lean_ctor_set(v___x_3976_, 4, v___x_3975_);
return v___x_3976_;
}
}
}
}
}
else
{
lean_object* v___x_3987_; lean_object* v___x_3988_; 
v___x_3987_ = lean_unsigned_to_nat(2u);
v___x_3988_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3988_, 0, v___x_3987_);
lean_ctor_set(v___x_3988_, 1, v_k_3831_);
lean_ctor_set(v___x_3988_, 2, v_v_3832_);
lean_ctor_set(v___x_3988_, 3, v_impl_3889_);
lean_ctor_set(v___x_3988_, 4, v_r_3960_);
return v___x_3988_;
}
}
}
}
case 1:
{
lean_object* v___x_3989_; 
lean_del_object(v___x_3836_);
lean_dec(v_v_3832_);
lean_dec(v_k_3831_);
v___x_3989_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3989_, 0, v_size_3830_);
lean_ctor_set(v___x_3989_, 1, v_k_3813_);
lean_ctor_set(v___x_3989_, 2, v_v_3814_);
lean_ctor_set(v___x_3989_, 3, v_l_3833_);
lean_ctor_set(v___x_3989_, 4, v_r_3834_);
return v___x_3989_;
}
default: 
{
lean_object* v_impl_3990_; lean_object* v___x_3991_; 
lean_del_object(v___x_3836_);
lean_dec(v_size_3830_);
v_impl_3990_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__6___redArg(v_k_3813_, v_v_3814_, v_r_3834_);
v___x_3991_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_3833_))
{
lean_object* v_size_3992_; lean_object* v_size_3993_; lean_object* v_k_3994_; lean_object* v_v_3995_; lean_object* v_l_3996_; lean_object* v_r_3997_; lean_object* v___x_3998_; lean_object* v___x_3999_; uint8_t v___x_4000_; 
v_size_3992_ = lean_ctor_get(v_l_3833_, 0);
v_size_3993_ = lean_ctor_get(v_impl_3990_, 0);
v_k_3994_ = lean_ctor_get(v_impl_3990_, 1);
v_v_3995_ = lean_ctor_get(v_impl_3990_, 2);
v_l_3996_ = lean_ctor_get(v_impl_3990_, 3);
v_r_3997_ = lean_ctor_get(v_impl_3990_, 4);
v___x_3998_ = lean_unsigned_to_nat(3u);
v___x_3999_ = lean_nat_mul(v___x_3998_, v_size_3992_);
v___x_4000_ = lean_nat_dec_lt(v___x_3999_, v_size_3993_);
lean_dec(v___x_3999_);
if (v___x_4000_ == 0)
{
lean_object* v___x_4001_; lean_object* v___x_4002_; lean_object* v___x_4003_; 
v___x_4001_ = lean_nat_add(v___x_3991_, v_size_3992_);
v___x_4002_ = lean_nat_add(v___x_4001_, v_size_3993_);
lean_dec(v___x_4001_);
v___x_4003_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4003_, 0, v___x_4002_);
lean_ctor_set(v___x_4003_, 1, v_k_3831_);
lean_ctor_set(v___x_4003_, 2, v_v_3832_);
lean_ctor_set(v___x_4003_, 3, v_l_3833_);
lean_ctor_set(v___x_4003_, 4, v_impl_3990_);
return v___x_4003_;
}
else
{
lean_object* v___x_4005_; uint8_t v_isShared_4006_; uint8_t v_isSharedCheck_4038_; 
lean_inc(v_r_3997_);
lean_inc(v_l_3996_);
lean_inc(v_v_3995_);
lean_inc(v_k_3994_);
lean_inc(v_size_3993_);
v_isSharedCheck_4038_ = !lean_is_exclusive(v_impl_3990_);
if (v_isSharedCheck_4038_ == 0)
{
lean_object* v_unused_4039_; lean_object* v_unused_4040_; lean_object* v_unused_4041_; lean_object* v_unused_4042_; lean_object* v_unused_4043_; 
v_unused_4039_ = lean_ctor_get(v_impl_3990_, 4);
lean_dec(v_unused_4039_);
v_unused_4040_ = lean_ctor_get(v_impl_3990_, 3);
lean_dec(v_unused_4040_);
v_unused_4041_ = lean_ctor_get(v_impl_3990_, 2);
lean_dec(v_unused_4041_);
v_unused_4042_ = lean_ctor_get(v_impl_3990_, 1);
lean_dec(v_unused_4042_);
v_unused_4043_ = lean_ctor_get(v_impl_3990_, 0);
lean_dec(v_unused_4043_);
v___x_4005_ = v_impl_3990_;
v_isShared_4006_ = v_isSharedCheck_4038_;
goto v_resetjp_4004_;
}
else
{
lean_dec(v_impl_3990_);
v___x_4005_ = lean_box(0);
v_isShared_4006_ = v_isSharedCheck_4038_;
goto v_resetjp_4004_;
}
v_resetjp_4004_:
{
lean_object* v_size_4007_; lean_object* v_k_4008_; lean_object* v_v_4009_; lean_object* v_l_4010_; lean_object* v_r_4011_; lean_object* v_size_4012_; lean_object* v___x_4013_; lean_object* v___x_4014_; uint8_t v___x_4015_; 
v_size_4007_ = lean_ctor_get(v_l_3996_, 0);
v_k_4008_ = lean_ctor_get(v_l_3996_, 1);
v_v_4009_ = lean_ctor_get(v_l_3996_, 2);
v_l_4010_ = lean_ctor_get(v_l_3996_, 3);
v_r_4011_ = lean_ctor_get(v_l_3996_, 4);
v_size_4012_ = lean_ctor_get(v_r_3997_, 0);
v___x_4013_ = lean_unsigned_to_nat(2u);
v___x_4014_ = lean_nat_mul(v___x_4013_, v_size_4012_);
v___x_4015_ = lean_nat_dec_lt(v_size_4007_, v___x_4014_);
lean_dec(v___x_4014_);
if (v___x_4015_ == 0)
{
lean_object* v___x_4016_; lean_object* v___x_4017_; 
lean_inc(v_size_4012_);
lean_inc(v_r_4011_);
lean_inc(v_l_4010_);
lean_inc(v_v_4009_);
lean_inc(v_k_4008_);
lean_del_object(v___x_4005_);
lean_dec(v_l_3996_);
v___x_4016_ = lean_nat_add(v___x_3991_, v_size_3992_);
v___x_4017_ = lean_nat_add(v___x_4016_, v_size_3993_);
lean_dec(v_size_3993_);
if (!lean_is_scalar(v_l_4010_))
{
lean_object* v_size_4018_; 
v_size_4018_ = lean_ctor_get(v_l_4010_, 0);
lean_inc(v_size_4018_);
v___y_3870_ = v_v_3995_;
v___y_3871_ = v___x_4017_;
v___y_3872_ = v_k_4008_;
v___y_3873_ = v_r_4011_;
v___y_3874_ = v_l_4010_;
v___y_3875_ = v_r_3997_;
v___y_3876_ = v_v_4009_;
v___y_3877_ = v___x_4016_;
v___y_3878_ = v_size_4012_;
v___y_3879_ = v_k_3994_;
v___y_3880_ = v___x_3991_;
v___y_3881_ = v_size_4018_;
goto v___jp_3869_;
}
else
{
lean_object* v___x_4019_; 
v___x_4019_ = lean_unsigned_to_nat(0u);
v___y_3870_ = v_v_3995_;
v___y_3871_ = v___x_4017_;
v___y_3872_ = v_k_4008_;
v___y_3873_ = v_r_4011_;
v___y_3874_ = v_l_4010_;
v___y_3875_ = v_r_3997_;
v___y_3876_ = v_v_4009_;
v___y_3877_ = v___x_4016_;
v___y_3878_ = v_size_4012_;
v___y_3879_ = v_k_3994_;
v___y_3880_ = v___x_3991_;
v___y_3881_ = v___x_4019_;
goto v___jp_3869_;
}
}
else
{
lean_object* v___x_4020_; lean_object* v___x_4021_; lean_object* v___x_4022_; lean_object* v___x_4024_; 
v___x_4020_ = lean_nat_add(v___x_3991_, v_size_3992_);
v___x_4021_ = lean_nat_add(v___x_4020_, v_size_3993_);
lean_dec(v_size_3993_);
v___x_4022_ = lean_nat_add(v___x_4020_, v_size_4007_);
lean_dec(v___x_4020_);
lean_inc_ref(v_l_3833_);
if (v_isShared_4006_ == 0)
{
lean_ctor_set(v___x_4005_, 4, v_l_3996_);
lean_ctor_set(v___x_4005_, 3, v_l_3833_);
lean_ctor_set(v___x_4005_, 2, v_v_3832_);
lean_ctor_set(v___x_4005_, 1, v_k_3831_);
lean_ctor_set(v___x_4005_, 0, v___x_4022_);
v___x_4024_ = v___x_4005_;
goto v_reusejp_4023_;
}
else
{
lean_object* v_reuseFailAlloc_4037_; 
v_reuseFailAlloc_4037_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4037_, 0, v___x_4022_);
lean_ctor_set(v_reuseFailAlloc_4037_, 1, v_k_3831_);
lean_ctor_set(v_reuseFailAlloc_4037_, 2, v_v_3832_);
lean_ctor_set(v_reuseFailAlloc_4037_, 3, v_l_3833_);
lean_ctor_set(v_reuseFailAlloc_4037_, 4, v_l_3996_);
v___x_4024_ = v_reuseFailAlloc_4037_;
goto v_reusejp_4023_;
}
v_reusejp_4023_:
{
lean_object* v___x_4026_; uint8_t v_isShared_4027_; uint8_t v_isSharedCheck_4031_; 
v_isSharedCheck_4031_ = !lean_is_exclusive(v_l_3833_);
if (v_isSharedCheck_4031_ == 0)
{
lean_object* v_unused_4032_; lean_object* v_unused_4033_; lean_object* v_unused_4034_; lean_object* v_unused_4035_; lean_object* v_unused_4036_; 
v_unused_4032_ = lean_ctor_get(v_l_3833_, 4);
lean_dec(v_unused_4032_);
v_unused_4033_ = lean_ctor_get(v_l_3833_, 3);
lean_dec(v_unused_4033_);
v_unused_4034_ = lean_ctor_get(v_l_3833_, 2);
lean_dec(v_unused_4034_);
v_unused_4035_ = lean_ctor_get(v_l_3833_, 1);
lean_dec(v_unused_4035_);
v_unused_4036_ = lean_ctor_get(v_l_3833_, 0);
lean_dec(v_unused_4036_);
v___x_4026_ = v_l_3833_;
v_isShared_4027_ = v_isSharedCheck_4031_;
goto v_resetjp_4025_;
}
else
{
lean_dec(v_l_3833_);
v___x_4026_ = lean_box(0);
v_isShared_4027_ = v_isSharedCheck_4031_;
goto v_resetjp_4025_;
}
v_resetjp_4025_:
{
lean_object* v___x_4029_; 
if (v_isShared_4027_ == 0)
{
lean_ctor_set(v___x_4026_, 4, v_r_3997_);
lean_ctor_set(v___x_4026_, 3, v___x_4024_);
lean_ctor_set(v___x_4026_, 2, v_v_3995_);
lean_ctor_set(v___x_4026_, 1, v_k_3994_);
lean_ctor_set(v___x_4026_, 0, v___x_4021_);
v___x_4029_ = v___x_4026_;
goto v_reusejp_4028_;
}
else
{
lean_object* v_reuseFailAlloc_4030_; 
v_reuseFailAlloc_4030_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4030_, 0, v___x_4021_);
lean_ctor_set(v_reuseFailAlloc_4030_, 1, v_k_3994_);
lean_ctor_set(v_reuseFailAlloc_4030_, 2, v_v_3995_);
lean_ctor_set(v_reuseFailAlloc_4030_, 3, v___x_4024_);
lean_ctor_set(v_reuseFailAlloc_4030_, 4, v_r_3997_);
v___x_4029_ = v_reuseFailAlloc_4030_;
goto v_reusejp_4028_;
}
v_reusejp_4028_:
{
return v___x_4029_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_4044_; 
v_l_4044_ = lean_ctor_get(v_impl_3990_, 3);
lean_inc(v_l_4044_);
if (!lean_is_scalar(v_l_4044_))
{
lean_object* v_r_4045_; lean_object* v_k_4046_; lean_object* v_v_4047_; lean_object* v___x_4049_; uint8_t v_isShared_4050_; uint8_t v_isSharedCheck_4068_; 
v_r_4045_ = lean_ctor_get(v_impl_3990_, 4);
v_k_4046_ = lean_ctor_get(v_impl_3990_, 1);
v_v_4047_ = lean_ctor_get(v_impl_3990_, 2);
v_isSharedCheck_4068_ = !lean_is_exclusive(v_impl_3990_);
if (v_isSharedCheck_4068_ == 0)
{
lean_object* v_unused_4069_; lean_object* v_unused_4070_; 
v_unused_4069_ = lean_ctor_get(v_impl_3990_, 3);
lean_dec(v_unused_4069_);
v_unused_4070_ = lean_ctor_get(v_impl_3990_, 0);
lean_dec(v_unused_4070_);
v___x_4049_ = v_impl_3990_;
v_isShared_4050_ = v_isSharedCheck_4068_;
goto v_resetjp_4048_;
}
else
{
lean_inc(v_r_4045_);
lean_inc(v_v_4047_);
lean_inc(v_k_4046_);
lean_dec(v_impl_3990_);
v___x_4049_ = lean_box(0);
v_isShared_4050_ = v_isSharedCheck_4068_;
goto v_resetjp_4048_;
}
v_resetjp_4048_:
{
lean_object* v_k_4051_; lean_object* v_v_4052_; lean_object* v___x_4054_; uint8_t v_isShared_4055_; uint8_t v_isSharedCheck_4064_; 
v_k_4051_ = lean_ctor_get(v_l_4044_, 1);
v_v_4052_ = lean_ctor_get(v_l_4044_, 2);
v_isSharedCheck_4064_ = !lean_is_exclusive(v_l_4044_);
if (v_isSharedCheck_4064_ == 0)
{
lean_object* v_unused_4065_; lean_object* v_unused_4066_; lean_object* v_unused_4067_; 
v_unused_4065_ = lean_ctor_get(v_l_4044_, 4);
lean_dec(v_unused_4065_);
v_unused_4066_ = lean_ctor_get(v_l_4044_, 3);
lean_dec(v_unused_4066_);
v_unused_4067_ = lean_ctor_get(v_l_4044_, 0);
lean_dec(v_unused_4067_);
v___x_4054_ = v_l_4044_;
v_isShared_4055_ = v_isSharedCheck_4064_;
goto v_resetjp_4053_;
}
else
{
lean_inc(v_v_4052_);
lean_inc(v_k_4051_);
lean_dec(v_l_4044_);
v___x_4054_ = lean_box(0);
v_isShared_4055_ = v_isSharedCheck_4064_;
goto v_resetjp_4053_;
}
v_resetjp_4053_:
{
lean_object* v___x_4056_; lean_object* v___x_4058_; 
v___x_4056_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_4045_, 2);
if (v_isShared_4055_ == 0)
{
lean_ctor_set(v___x_4054_, 4, v_r_4045_);
lean_ctor_set(v___x_4054_, 3, v_r_4045_);
lean_ctor_set(v___x_4054_, 2, v_v_3832_);
lean_ctor_set(v___x_4054_, 1, v_k_3831_);
lean_ctor_set(v___x_4054_, 0, v___x_3991_);
v___x_4058_ = v___x_4054_;
goto v_reusejp_4057_;
}
else
{
lean_object* v_reuseFailAlloc_4063_; 
v_reuseFailAlloc_4063_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4063_, 0, v___x_3991_);
lean_ctor_set(v_reuseFailAlloc_4063_, 1, v_k_3831_);
lean_ctor_set(v_reuseFailAlloc_4063_, 2, v_v_3832_);
lean_ctor_set(v_reuseFailAlloc_4063_, 3, v_r_4045_);
lean_ctor_set(v_reuseFailAlloc_4063_, 4, v_r_4045_);
v___x_4058_ = v_reuseFailAlloc_4063_;
goto v_reusejp_4057_;
}
v_reusejp_4057_:
{
lean_object* v___x_4060_; 
lean_inc(v_r_4045_);
if (v_isShared_4050_ == 0)
{
lean_ctor_set(v___x_4049_, 3, v_r_4045_);
lean_ctor_set(v___x_4049_, 0, v___x_3991_);
v___x_4060_ = v___x_4049_;
goto v_reusejp_4059_;
}
else
{
lean_object* v_reuseFailAlloc_4062_; 
v_reuseFailAlloc_4062_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4062_, 0, v___x_3991_);
lean_ctor_set(v_reuseFailAlloc_4062_, 1, v_k_4046_);
lean_ctor_set(v_reuseFailAlloc_4062_, 2, v_v_4047_);
lean_ctor_set(v_reuseFailAlloc_4062_, 3, v_r_4045_);
lean_ctor_set(v_reuseFailAlloc_4062_, 4, v_r_4045_);
v___x_4060_ = v_reuseFailAlloc_4062_;
goto v_reusejp_4059_;
}
v_reusejp_4059_:
{
lean_object* v___x_4061_; 
v___x_4061_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4061_, 0, v___x_4056_);
lean_ctor_set(v___x_4061_, 1, v_k_4051_);
lean_ctor_set(v___x_4061_, 2, v_v_4052_);
lean_ctor_set(v___x_4061_, 3, v___x_4058_);
lean_ctor_set(v___x_4061_, 4, v___x_4060_);
return v___x_4061_;
}
}
}
}
}
else
{
lean_object* v_r_4071_; 
v_r_4071_ = lean_ctor_get(v_impl_3990_, 4);
lean_inc(v_r_4071_);
if (!lean_is_scalar(v_r_4071_))
{
lean_object* v_k_4072_; lean_object* v_v_4073_; lean_object* v___x_4075_; uint8_t v_isShared_4076_; uint8_t v_isSharedCheck_4082_; 
v_k_4072_ = lean_ctor_get(v_impl_3990_, 1);
v_v_4073_ = lean_ctor_get(v_impl_3990_, 2);
v_isSharedCheck_4082_ = !lean_is_exclusive(v_impl_3990_);
if (v_isSharedCheck_4082_ == 0)
{
lean_object* v_unused_4083_; lean_object* v_unused_4084_; lean_object* v_unused_4085_; 
v_unused_4083_ = lean_ctor_get(v_impl_3990_, 4);
lean_dec(v_unused_4083_);
v_unused_4084_ = lean_ctor_get(v_impl_3990_, 3);
lean_dec(v_unused_4084_);
v_unused_4085_ = lean_ctor_get(v_impl_3990_, 0);
lean_dec(v_unused_4085_);
v___x_4075_ = v_impl_3990_;
v_isShared_4076_ = v_isSharedCheck_4082_;
goto v_resetjp_4074_;
}
else
{
lean_inc(v_v_4073_);
lean_inc(v_k_4072_);
lean_dec(v_impl_3990_);
v___x_4075_ = lean_box(0);
v_isShared_4076_ = v_isSharedCheck_4082_;
goto v_resetjp_4074_;
}
v_resetjp_4074_:
{
lean_object* v___x_4077_; lean_object* v___x_4079_; 
v___x_4077_ = lean_unsigned_to_nat(3u);
if (v_isShared_4076_ == 0)
{
lean_ctor_set(v___x_4075_, 4, v_l_4044_);
lean_ctor_set(v___x_4075_, 2, v_v_3832_);
lean_ctor_set(v___x_4075_, 1, v_k_3831_);
lean_ctor_set(v___x_4075_, 0, v___x_3991_);
v___x_4079_ = v___x_4075_;
goto v_reusejp_4078_;
}
else
{
lean_object* v_reuseFailAlloc_4081_; 
v_reuseFailAlloc_4081_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4081_, 0, v___x_3991_);
lean_ctor_set(v_reuseFailAlloc_4081_, 1, v_k_3831_);
lean_ctor_set(v_reuseFailAlloc_4081_, 2, v_v_3832_);
lean_ctor_set(v_reuseFailAlloc_4081_, 3, v_l_4044_);
lean_ctor_set(v_reuseFailAlloc_4081_, 4, v_l_4044_);
v___x_4079_ = v_reuseFailAlloc_4081_;
goto v_reusejp_4078_;
}
v_reusejp_4078_:
{
lean_object* v___x_4080_; 
v___x_4080_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4080_, 0, v___x_4077_);
lean_ctor_set(v___x_4080_, 1, v_k_4072_);
lean_ctor_set(v___x_4080_, 2, v_v_4073_);
lean_ctor_set(v___x_4080_, 3, v___x_4079_);
lean_ctor_set(v___x_4080_, 4, v_r_4071_);
return v___x_4080_;
}
}
}
else
{
lean_object* v___x_4086_; lean_object* v___x_4087_; 
v___x_4086_ = lean_unsigned_to_nat(2u);
v___x_4087_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4087_, 0, v___x_4086_);
lean_ctor_set(v___x_4087_, 1, v_k_3831_);
lean_ctor_set(v___x_4087_, 2, v_v_3832_);
lean_ctor_set(v___x_4087_, 3, v_r_4071_);
lean_ctor_set(v___x_4087_, 4, v_impl_3990_);
return v___x_4087_;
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
lean_object* v___x_4095_; lean_object* v___x_4096_; 
v___x_4095_ = lean_unsigned_to_nat(1u);
v___x_4096_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4096_, 0, v___x_4095_);
lean_ctor_set(v___x_4096_, 1, v_k_3813_);
lean_ctor_set(v___x_4096_, 2, v_v_3814_);
lean_ctor_set(v___x_4096_, 3, v_t_3815_);
lean_ctor_set(v___x_4096_, 4, v_t_3815_);
return v___x_4096_;
}
v___jp_3816_:
{
lean_object* v___x_3827_; lean_object* v___x_3828_; lean_object* v___x_3829_; 
v___x_3827_ = lean_nat_add(v___y_3822_, v___y_3826_);
lean_dec(v___y_3826_);
lean_dec(v___y_3822_);
v___x_3828_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3828_, 0, v___x_3827_);
lean_ctor_set(v___x_3828_, 1, v___y_3825_);
lean_ctor_set(v___x_3828_, 2, v___y_3820_);
lean_ctor_set(v___x_3828_, 3, v___y_3821_);
lean_ctor_set(v___x_3828_, 4, v___y_3824_);
v___x_3829_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3829_, 0, v___y_3819_);
lean_ctor_set(v___x_3829_, 1, v___y_3818_);
lean_ctor_set(v___x_3829_, 2, v___y_3823_);
lean_ctor_set(v___x_3829_, 3, v___y_3817_);
lean_ctor_set(v___x_3829_, 4, v___x_3828_);
return v___x_3829_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__5___redArg(lean_object* v_t_4097_, lean_object* v_k_4098_, lean_object* v_fallback_4099_){
_start:
{
if (!lean_is_scalar(v_t_4097_))
{
lean_object* v_k_4100_; lean_object* v_v_4101_; lean_object* v_l_4102_; lean_object* v_r_4103_; uint8_t v___y_4105_; lean_object* v_fst_4108_; lean_object* v_snd_4109_; lean_object* v_fst_4110_; lean_object* v_snd_4111_; uint8_t v___x_4112_; 
v_k_4100_ = lean_ctor_get(v_t_4097_, 1);
v_v_4101_ = lean_ctor_get(v_t_4097_, 2);
v_l_4102_ = lean_ctor_get(v_t_4097_, 3);
v_r_4103_ = lean_ctor_get(v_t_4097_, 4);
v_fst_4108_ = lean_ctor_get(v_k_4098_, 0);
v_snd_4109_ = lean_ctor_get(v_k_4098_, 1);
v_fst_4110_ = lean_ctor_get(v_k_4100_, 0);
v_snd_4111_ = lean_ctor_get(v_k_4100_, 1);
v___x_4112_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_fst_4108_, v_fst_4110_);
if (v___x_4112_ == 1)
{
uint8_t v___x_4113_; 
v___x_4113_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_snd_4109_, v_snd_4111_);
v___y_4105_ = v___x_4113_;
goto v___jp_4104_;
}
else
{
v___y_4105_ = v___x_4112_;
goto v___jp_4104_;
}
v___jp_4104_:
{
switch(v___y_4105_)
{
case 0:
{
v_t_4097_ = v_l_4102_;
goto _start;
}
case 1:
{
lean_inc(v_v_4101_);
return v_v_4101_;
}
default: 
{
v_t_4097_ = v_r_4103_;
goto _start;
}
}
}
}
else
{
lean_inc(v_fallback_4099_);
return v_fallback_4099_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__5___redArg___boxed(lean_object* v_t_4114_, lean_object* v_k_4115_, lean_object* v_fallback_4116_){
_start:
{
lean_object* v_res_4117_; 
v_res_4117_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__5___redArg(v_t_4114_, v_k_4115_, v_fallback_4116_);
lean_dec(v_fallback_4116_);
lean_dec_ref(v_k_4115_);
lean_dec(v_t_4114_);
return v_res_4117_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__7(lean_object* v___x_4118_, lean_object* v_as_4119_, size_t v_sz_4120_, size_t v_i_4121_, lean_object* v_b_4122_, lean_object* v___y_4123_, lean_object* v___y_4124_){
_start:
{
uint8_t v___x_4126_; 
v___x_4126_ = lean_usize_dec_lt(v_i_4121_, v_sz_4120_);
if (v___x_4126_ == 0)
{
lean_object* v___x_4127_; 
lean_dec(v___x_4118_);
v___x_4127_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4127_, 0, v_b_4122_);
return v___x_4127_;
}
else
{
lean_object* v_a_4128_; lean_object* v_fst_4129_; lean_object* v___x_4131_; uint8_t v_isShared_4132_; uint8_t v_isSharedCheck_4157_; 
v_a_4128_ = lean_array_uget(v_as_4119_, v_i_4121_);
v_fst_4129_ = lean_ctor_get(v_a_4128_, 0);
v_isSharedCheck_4157_ = !lean_is_exclusive(v_a_4128_);
if (v_isSharedCheck_4157_ == 0)
{
lean_object* v_unused_4158_; 
v_unused_4158_ = lean_ctor_get(v_a_4128_, 1);
lean_dec(v_unused_4158_);
v___x_4131_ = v_a_4128_;
v_isShared_4132_ = v_isSharedCheck_4157_;
goto v_resetjp_4130_;
}
else
{
lean_inc(v_fst_4129_);
lean_dec(v_a_4128_);
v___x_4131_ = lean_box(0);
v_isShared_4132_ = v_isSharedCheck_4157_;
goto v_resetjp_4130_;
}
v_resetjp_4130_:
{
lean_object* v___x_4133_; lean_object* v___x_4134_; 
v___x_4133_ = lean_unsigned_to_nat(0u);
lean_inc(v_fst_4129_);
v___x_4134_ = l_Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0(v_fst_4129_, v___y_4123_, v___y_4124_);
if (lean_ptr_tag(v___x_4134_) == 0)
{
lean_object* v_a_4135_; lean_object* v___y_4137_; 
v_a_4135_ = lean_ctor_get(v___x_4134_, 0);
lean_inc(v_a_4135_);
lean_dec_ref_known(v___x_4134_, 1);
if (!lean_is_scalar(v_a_4135_))
{
lean_object* v_val_4148_; 
v_val_4148_ = lean_ctor_get(v_a_4135_, 0);
lean_inc(v_val_4148_);
lean_dec_ref_known(v_a_4135_, 1);
v___y_4137_ = v_val_4148_;
goto v___jp_4136_;
}
else
{
lean_inc(v___x_4118_);
v___y_4137_ = v___x_4118_;
goto v___jp_4136_;
}
v___jp_4136_:
{
lean_object* v___x_4139_; 
if (v_isShared_4132_ == 0)
{
lean_ctor_set(v___x_4131_, 1, v_fst_4129_);
lean_ctor_set(v___x_4131_, 0, v___y_4137_);
v___x_4139_ = v___x_4131_;
goto v_reusejp_4138_;
}
else
{
lean_object* v_reuseFailAlloc_4147_; 
v_reuseFailAlloc_4147_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4147_, 0, v___y_4137_);
lean_ctor_set(v_reuseFailAlloc_4147_, 1, v_fst_4129_);
v___x_4139_ = v_reuseFailAlloc_4147_;
goto v_reusejp_4138_;
}
v_reusejp_4138_:
{
lean_object* v___x_4140_; lean_object* v___x_4141_; lean_object* v___x_4142_; lean_object* v___x_4143_; size_t v___x_4144_; size_t v___x_4145_; 
v___x_4140_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__5___redArg(v_b_4122_, v___x_4139_, v___x_4133_);
v___x_4141_ = lean_unsigned_to_nat(1u);
v___x_4142_ = lean_nat_add(v___x_4140_, v___x_4141_);
lean_dec(v___x_4140_);
v___x_4143_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__6___redArg(v___x_4139_, v___x_4142_, v_b_4122_);
v___x_4144_ = ((size_t)1ULL);
v___x_4145_ = lean_usize_add(v_i_4121_, v___x_4144_);
v_i_4121_ = v___x_4145_;
v_b_4122_ = v___x_4143_;
goto _start;
}
}
}
else
{
lean_object* v_a_4149_; lean_object* v___x_4151_; uint8_t v_isShared_4152_; uint8_t v_isSharedCheck_4156_; 
lean_del_object(v___x_4131_);
lean_dec(v_fst_4129_);
lean_dec(v_b_4122_);
lean_dec(v___x_4118_);
v_a_4149_ = lean_ctor_get(v___x_4134_, 0);
v_isSharedCheck_4156_ = !lean_is_exclusive(v___x_4134_);
if (v_isSharedCheck_4156_ == 0)
{
v___x_4151_ = v___x_4134_;
v_isShared_4152_ = v_isSharedCheck_4156_;
goto v_resetjp_4150_;
}
else
{
lean_inc(v_a_4149_);
lean_dec(v___x_4134_);
v___x_4151_ = lean_box(0);
v_isShared_4152_ = v_isSharedCheck_4156_;
goto v_resetjp_4150_;
}
v_resetjp_4150_:
{
lean_object* v___x_4154_; 
if (v_isShared_4152_ == 0)
{
v___x_4154_ = v___x_4151_;
goto v_reusejp_4153_;
}
else
{
lean_object* v_reuseFailAlloc_4155_; 
v_reuseFailAlloc_4155_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4155_, 0, v_a_4149_);
v___x_4154_ = v_reuseFailAlloc_4155_;
goto v_reusejp_4153_;
}
v_reusejp_4153_:
{
return v___x_4154_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__7___boxed(lean_object* v___x_4159_, lean_object* v_as_4160_, lean_object* v_sz_4161_, lean_object* v_i_4162_, lean_object* v_b_4163_, lean_object* v___y_4164_, lean_object* v___y_4165_, lean_object* v___y_4166_){
_start:
{
size_t v_sz_boxed_4167_; size_t v_i_boxed_4168_; lean_object* v_res_4169_; 
v_sz_boxed_4167_ = lean_unbox_usize(v_sz_4161_);
lean_dec(v_sz_4161_);
v_i_boxed_4168_ = lean_unbox_usize(v_i_4162_);
lean_dec(v_i_4162_);
v_res_4169_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__7(v___x_4159_, v_as_4160_, v_sz_boxed_4167_, v_i_boxed_4168_, v_b_4163_, v___y_4164_, v___y_4165_);
lean_dec(v___y_4165_);
lean_dec_ref(v___y_4164_);
lean_dec_ref(v_as_4160_);
return v_res_4169_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__8___redArg(lean_object* v_fst_4170_, lean_object* v_init_4171_, lean_object* v_x_4172_){
_start:
{
if (!lean_is_scalar(v_x_4172_))
{
lean_object* v_k_4174_; lean_object* v_v_4175_; lean_object* v_l_4176_; lean_object* v_r_4177_; uint8_t v___x_4178_; lean_object* v___x_4179_; lean_object* v_a_4180_; lean_object* v_a_4181_; lean_object* v_fst_4182_; lean_object* v_snd_4183_; lean_object* v___x_4185_; uint8_t v_isShared_4186_; uint8_t v_isSharedCheck_4197_; 
v_k_4174_ = lean_ctor_get(v_x_4172_, 1);
lean_inc(v_k_4174_);
v_v_4175_ = lean_ctor_get(v_x_4172_, 2);
lean_inc(v_v_4175_);
v_l_4176_ = lean_ctor_get(v_x_4172_, 3);
lean_inc(v_l_4176_);
v_r_4177_ = lean_ctor_get(v_x_4172_, 4);
lean_inc(v_r_4177_);
lean_dec_ref_known(v_x_4172_, 5);
v___x_4178_ = 1;
lean_inc_ref(v_fst_4170_);
v___x_4179_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__8___redArg(v_fst_4170_, v_init_4171_, v_l_4176_);
v_a_4180_ = lean_ctor_get(v___x_4179_, 0);
lean_inc(v_a_4180_);
lean_dec_ref(v___x_4179_);
v_a_4181_ = lean_ctor_get(v_a_4180_, 0);
lean_inc(v_a_4181_);
lean_dec(v_a_4180_);
v_fst_4182_ = lean_ctor_get(v_k_4174_, 0);
v_snd_4183_ = lean_ctor_get(v_k_4174_, 1);
v_isSharedCheck_4197_ = !lean_is_exclusive(v_k_4174_);
if (v_isSharedCheck_4197_ == 0)
{
v___x_4185_ = v_k_4174_;
v_isShared_4186_ = v_isSharedCheck_4197_;
goto v_resetjp_4184_;
}
else
{
lean_inc(v_snd_4183_);
lean_inc(v_fst_4182_);
lean_dec(v_k_4174_);
v___x_4185_ = lean_box(0);
v_isShared_4186_ = v_isSharedCheck_4197_;
goto v_resetjp_4184_;
}
v_resetjp_4184_:
{
lean_object* v_optName_4187_; lean_object* v___x_4188_; lean_object* v___x_4190_; 
v_optName_4187_ = lean_ctor_get(v_fst_4170_, 1);
lean_inc(v_optName_4187_);
v___x_4188_ = l_Lean_Name_toString(v_optName_4187_, v___x_4178_);
if (v_isShared_4186_ == 0)
{
lean_ctor_set_tag(v___x_4185_, 1);
v___x_4190_ = v___x_4185_;
goto v_reusejp_4189_;
}
else
{
lean_object* v_reuseFailAlloc_4196_; 
v_reuseFailAlloc_4196_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4196_, 0, v_fst_4182_);
lean_ctor_set(v_reuseFailAlloc_4196_, 1, v_snd_4183_);
v___x_4190_ = v_reuseFailAlloc_4196_;
goto v_reusejp_4189_;
}
v_reusejp_4189_:
{
double v___x_4191_; lean_object* v___x_4192_; lean_object* v___x_4193_; lean_object* v___x_4194_; 
v___x_4191_ = lean_float_of_nat(v_v_4175_);
lean_dec(v_v_4175_);
v___x_4192_ = lean_alloc_ctor(0, 0, 8);
lean_ctor_set_float(v___x_4192_, 0, v___x_4191_);
v___x_4193_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4193_, 0, v___x_4188_);
lean_ctor_set(v___x_4193_, 1, v___x_4190_);
lean_ctor_set(v___x_4193_, 2, v___x_4192_);
v___x_4194_ = lean_array_push(v_a_4181_, v___x_4193_);
v_init_4171_ = v___x_4194_;
v_x_4172_ = v_r_4177_;
goto _start;
}
}
}
else
{
lean_object* v___x_4198_; lean_object* v___x_4199_; 
lean_dec_ref(v_fst_4170_);
v___x_4198_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4198_, 0, v_init_4171_);
v___x_4199_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4199_, 0, v___x_4198_);
return v___x_4199_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__8___redArg___boxed(lean_object* v_fst_4200_, lean_object* v_init_4201_, lean_object* v_x_4202_, lean_object* v___y_4203_){
_start:
{
lean_object* v_res_4204_; 
v_res_4204_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__8___redArg(v_fst_4200_, v_init_4201_, v_x_4202_);
return v_res_4204_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__9(lean_object* v___x_4205_, lean_object* v_as_4206_, size_t v_sz_4207_, size_t v_i_4208_, lean_object* v_b_4209_, lean_object* v___y_4210_, lean_object* v___y_4211_){
_start:
{
lean_object* v_a_4214_; uint8_t v___x_4218_; 
v___x_4218_ = lean_usize_dec_lt(v_i_4208_, v_sz_4207_);
if (v___x_4218_ == 0)
{
lean_object* v___x_4219_; 
lean_dec(v___x_4205_);
v___x_4219_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4219_, 0, v_b_4209_);
return v___x_4219_;
}
else
{
lean_object* v_a_4220_; lean_object* v_snd_4221_; lean_object* v_fst_4222_; lean_object* v_size_4223_; lean_object* v_buckets_4224_; lean_object* v___x_4225_; lean_object* v___y_4227_; lean_object* v___x_4251_; lean_object* v___x_4252_; lean_object* v___x_4253_; uint8_t v___x_4254_; 
v_a_4220_ = lean_array_uget_borrowed(v_as_4206_, v_i_4208_);
v_snd_4221_ = lean_ctor_get(v_a_4220_, 1);
v_fst_4222_ = lean_ctor_get(v_a_4220_, 0);
v_size_4223_ = lean_ctor_get(v_snd_4221_, 0);
v_buckets_4224_ = lean_ctor_get(v_snd_4221_, 1);
v___x_4225_ = lean_box(1);
v___x_4251_ = lean_mk_empty_array_with_capacity(v_size_4223_);
v___x_4252_ = lean_unsigned_to_nat(0u);
v___x_4253_ = lean_array_get_size(v_buckets_4224_);
v___x_4254_ = lean_nat_dec_lt(v___x_4252_, v___x_4253_);
if (v___x_4254_ == 0)
{
v___y_4227_ = v___x_4251_;
goto v___jp_4226_;
}
else
{
size_t v___x_4255_; size_t v___x_4256_; lean_object* v___x_4257_; 
v___x_4255_ = ((size_t)0ULL);
v___x_4256_ = lean_usize_of_nat(v___x_4253_);
v___x_4257_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__3(v_buckets_4224_, v___x_4255_, v___x_4256_, v___x_4251_);
v___y_4227_ = v___x_4257_;
goto v___jp_4226_;
}
v___jp_4226_:
{
size_t v_sz_4228_; size_t v___x_4229_; lean_object* v___x_4230_; 
v_sz_4228_ = lean_array_size(v___y_4227_);
v___x_4229_ = ((size_t)0ULL);
lean_inc(v___x_4205_);
v___x_4230_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__7(v___x_4205_, v___y_4227_, v_sz_4228_, v___x_4229_, v___x_4225_, v___y_4210_, v___y_4211_);
lean_dec_ref(v___y_4227_);
if (lean_ptr_tag(v___x_4230_) == 0)
{
lean_object* v_a_4231_; lean_object* v___x_4232_; 
v_a_4231_ = lean_ctor_get(v___x_4230_, 0);
lean_inc(v_a_4231_);
lean_dec_ref_known(v___x_4230_, 1);
lean_inc(v_fst_4222_);
v___x_4232_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__8___redArg(v_fst_4222_, v_b_4209_, v_a_4231_);
if (lean_ptr_tag(v___x_4232_) == 0)
{
lean_object* v_a_4233_; lean_object* v_a_4234_; 
v_a_4233_ = lean_ctor_get(v___x_4232_, 0);
lean_inc(v_a_4233_);
lean_dec_ref_known(v___x_4232_, 1);
v_a_4234_ = lean_ctor_get(v_a_4233_, 0);
lean_inc(v_a_4234_);
lean_dec(v_a_4233_);
v_a_4214_ = v_a_4234_;
goto v___jp_4213_;
}
else
{
lean_object* v_a_4235_; lean_object* v___x_4237_; uint8_t v_isShared_4238_; uint8_t v_isSharedCheck_4242_; 
lean_dec(v___x_4205_);
v_a_4235_ = lean_ctor_get(v___x_4232_, 0);
v_isSharedCheck_4242_ = !lean_is_exclusive(v___x_4232_);
if (v_isSharedCheck_4242_ == 0)
{
v___x_4237_ = v___x_4232_;
v_isShared_4238_ = v_isSharedCheck_4242_;
goto v_resetjp_4236_;
}
else
{
lean_inc(v_a_4235_);
lean_dec(v___x_4232_);
v___x_4237_ = lean_box(0);
v_isShared_4238_ = v_isSharedCheck_4242_;
goto v_resetjp_4236_;
}
v_resetjp_4236_:
{
lean_object* v___x_4240_; 
if (v_isShared_4238_ == 0)
{
v___x_4240_ = v___x_4237_;
goto v_reusejp_4239_;
}
else
{
lean_object* v_reuseFailAlloc_4241_; 
v_reuseFailAlloc_4241_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4241_, 0, v_a_4235_);
v___x_4240_ = v_reuseFailAlloc_4241_;
goto v_reusejp_4239_;
}
v_reusejp_4239_:
{
return v___x_4240_;
}
}
}
}
else
{
lean_object* v_a_4243_; lean_object* v___x_4245_; uint8_t v_isShared_4246_; uint8_t v_isSharedCheck_4250_; 
lean_dec_ref(v_b_4209_);
lean_dec(v___x_4205_);
v_a_4243_ = lean_ctor_get(v___x_4230_, 0);
v_isSharedCheck_4250_ = !lean_is_exclusive(v___x_4230_);
if (v_isSharedCheck_4250_ == 0)
{
v___x_4245_ = v___x_4230_;
v_isShared_4246_ = v_isSharedCheck_4250_;
goto v_resetjp_4244_;
}
else
{
lean_inc(v_a_4243_);
lean_dec(v___x_4230_);
v___x_4245_ = lean_box(0);
v_isShared_4246_ = v_isSharedCheck_4250_;
goto v_resetjp_4244_;
}
v_resetjp_4244_:
{
lean_object* v___x_4248_; 
if (v_isShared_4246_ == 0)
{
v___x_4248_ = v___x_4245_;
goto v_reusejp_4247_;
}
else
{
lean_object* v_reuseFailAlloc_4249_; 
v_reuseFailAlloc_4249_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4249_, 0, v_a_4243_);
v___x_4248_ = v_reuseFailAlloc_4249_;
goto v_reusejp_4247_;
}
v_reusejp_4247_:
{
return v___x_4248_;
}
}
}
}
}
v___jp_4213_:
{
size_t v___x_4215_; size_t v___x_4216_; 
v___x_4215_ = ((size_t)1ULL);
v___x_4216_ = lean_usize_add(v_i_4208_, v___x_4215_);
v_i_4208_ = v___x_4216_;
v_b_4209_ = v_a_4214_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__9___boxed(lean_object* v___x_4258_, lean_object* v_as_4259_, lean_object* v_sz_4260_, lean_object* v_i_4261_, lean_object* v_b_4262_, lean_object* v___y_4263_, lean_object* v___y_4264_, lean_object* v___y_4265_){
_start:
{
size_t v_sz_boxed_4266_; size_t v_i_boxed_4267_; lean_object* v_res_4268_; 
v_sz_boxed_4266_ = lean_unbox_usize(v_sz_4260_);
lean_dec(v_sz_4260_);
v_i_boxed_4267_ = lean_unbox_usize(v_i_4261_);
lean_dec(v_i_4261_);
v_res_4268_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__9(v___x_4258_, v_as_4259_, v_sz_boxed_4266_, v_i_boxed_4267_, v_b_4262_, v___y_4263_, v___y_4264_);
lean_dec(v___y_4264_);
lean_dec_ref(v___y_4263_);
lean_dec_ref(v_as_4259_);
return v_res_4268_;
}
}
static lean_object* _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___closed__5(void){
_start:
{
lean_object* v___x_4275_; lean_object* v___x_4276_; lean_object* v___x_4277_; 
v___x_4275_ = l_Lean_maxRecDepth;
v___x_4276_ = l_Lean_Options_empty;
v___x_4277_ = l_Lean_Option_get___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__2(v___x_4276_, v___x_4275_);
return v___x_4277_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters(lean_object* v_args_4278_, lean_object* v_linterOpts_4279_, lean_object* v_sp_4280_, lean_object* v_env_4281_, lean_object* v_mod_4282_){
_start:
{
lean_object* v_a_4285_; lean_object* v_msg_4289_; lean_object* v_a_4294_; lean_object* v___x_4308_; lean_object* v___x_4309_; lean_object* v___x_4310_; lean_object* v___x_4311_; lean_object* v___x_4312_; lean_object* v___x_4313_; lean_object* v___x_4314_; lean_object* v___x_4315_; lean_object* v___x_4316_; lean_object* v___x_4317_; lean_object* v___x_4318_; uint16_t v___x_4319_; uint8_t v___x_4320_; uint8_t v___x_4321_; lean_object* v___x_4322_; lean_object* v___x_4323_; lean_object* v___x_4324_; lean_object* v___x_4325_; lean_object* v___x_4326_; lean_object* v___x_4327_; lean_object* v___x_4328_; lean_object* v___x_4329_; uint8_t v___x_4330_; lean_object* v___x_4331_; lean_object* v___x_4332_; lean_object* v___x_4333_; lean_object* v___x_4334_; lean_object* v_a_4336_; lean_object* v___y_4340_; lean_object* v___y_4343_; lean_object* v___y_4344_; lean_object* v___y_4345_; uint8_t v___y_4346_; lean_object* v___y_4347_; uint8_t v___y_4348_; lean_object* v___y_4349_; uint8_t v___y_4350_; lean_object* v___y_4420_; lean_object* v___y_4421_; lean_object* v___y_4422_; uint8_t v___y_4423_; lean_object* v___y_4424_; uint8_t v___y_4425_; lean_object* v___y_4435_; lean_object* v___y_4436_; uint8_t v___y_4437_; lean_object* v___y_4438_; lean_object* v___y_4439_; lean_object* v_fileName_4465_; lean_object* v_fileMap_4466_; lean_object* v_currNamespace_4467_; lean_object* v_openDecls_4468_; lean_object* v_initHeartbeats_4469_; lean_object* v_maxHeartbeats_4470_; lean_object* v_quotContext_4471_; lean_object* v_currMacroScope_4472_; lean_object* v_cancelTk_x3f_4473_; lean_object* v_inheritedTraceOptions_4474_; lean_object* v_currRecDepth_4475_; lean_object* v_ref_4476_; uint8_t v_suppressElabErrors_4477_; uint8_t v_checkDeprecated_4478_; uint8_t v_isRecordingDeps_4479_; lean_object* v___x_4497_; lean_object* v___x_4498_; lean_object* v___x_4499_; uint8_t v___y_4501_; lean_object* v_env_4522_; uint8_t v___x_4523_; uint8_t v___x_4524_; 
v___x_4308_ = l_Lean_Name_getRoot(v_mod_4282_);
v___x_4309_ = ((lean_object*)(l_Lake_BuiltinLint_instInhabitedExceptionRecord_default___closed__0));
v___x_4310_ = l_Lean_instInhabitedFileMap_default;
v___x_4311_ = l_Lean_Options_empty;
v___x_4312_ = lean_box(0);
v___x_4313_ = lean_box(0);
v___x_4314_ = lean_unsigned_to_nat(0u);
v___x_4315_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__5, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__5_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__5);
v___x_4316_ = l_Lean_firstFrontendMacroScope;
v___x_4317_ = lean_box(0);
v___x_4318_ = lean_box(0);
v___x_4319_ = lean_uint16_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__6, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__6_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__6);
v___x_4320_ = 0;
v___x_4321_ = 0;
v___x_4322_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__7, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__7_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__7);
v___x_4323_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__10));
v___x_4324_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__11));
v___x_4325_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__14, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__14_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__14);
v___x_4326_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__17, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__17_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__17);
v___x_4327_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__6___closed__0));
v___x_4328_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__18, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__18_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__18);
v___x_4329_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__19, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__19_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__19);
v___x_4330_ = 1;
v___x_4331_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__20, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__20_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__20);
v___x_4332_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_4332_, 0, v_env_4281_);
lean_ctor_set(v___x_4332_, 1, v___x_4322_);
lean_ctor_set(v___x_4332_, 2, v___x_4323_);
lean_ctor_set(v___x_4332_, 3, v___x_4324_);
lean_ctor_set(v___x_4332_, 4, v___x_4325_);
lean_ctor_set(v___x_4332_, 5, v___x_4326_);
lean_ctor_set(v___x_4332_, 6, v___x_4328_);
lean_ctor_set(v___x_4332_, 7, v___x_4329_);
lean_ctor_set(v___x_4332_, 8, v___x_4331_);
lean_ctor_set(v___x_4332_, 9, v___x_4327_);
v___x_4333_ = lean_io_get_num_heartbeats();
v___x_4334_ = lean_st_mk_ref(v___x_4332_);
v___x_4497_ = l_Lean_inheritedTraceOptions;
v___x_4498_ = lean_st_ref_get(v___x_4497_);
v___x_4499_ = lean_st_ref_get(v___x_4334_);
v_env_4522_ = lean_ctor_get(v___x_4499_, 0);
lean_inc_ref(v_env_4522_);
lean_dec(v___x_4499_);
v___x_4523_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_4522_);
lean_dec_ref(v_env_4522_);
v___x_4524_ = lean_uint8_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__22, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__22_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__22);
if (v___x_4524_ == 0)
{
if (v___x_4523_ == 0)
{
v___y_4501_ = v___x_4330_;
goto v___jp_4500_;
}
else
{
v_fileName_4465_ = v___x_4309_;
v_fileMap_4466_ = v___x_4310_;
v_currNamespace_4467_ = v___x_4312_;
v_openDecls_4468_ = v___x_4313_;
v_initHeartbeats_4469_ = v___x_4333_;
v_maxHeartbeats_4470_ = v___x_4315_;
v_quotContext_4471_ = v___x_4312_;
v_currMacroScope_4472_ = v___x_4316_;
v_cancelTk_x3f_4473_ = v___x_4317_;
v_inheritedTraceOptions_4474_ = v___x_4498_;
v_currRecDepth_4475_ = v___x_4314_;
v_ref_4476_ = v___x_4318_;
v_suppressElabErrors_4477_ = v___x_4320_;
v_checkDeprecated_4478_ = v___x_4321_;
v_isRecordingDeps_4479_ = v___x_4320_;
goto v___jp_4464_;
}
}
else
{
if (v___x_4523_ == 0)
{
v_fileName_4465_ = v___x_4309_;
v_fileMap_4466_ = v___x_4310_;
v_currNamespace_4467_ = v___x_4312_;
v_openDecls_4468_ = v___x_4313_;
v_initHeartbeats_4469_ = v___x_4333_;
v_maxHeartbeats_4470_ = v___x_4315_;
v_quotContext_4471_ = v___x_4312_;
v_currMacroScope_4472_ = v___x_4316_;
v_cancelTk_x3f_4473_ = v___x_4317_;
v_inheritedTraceOptions_4474_ = v___x_4498_;
v_currRecDepth_4475_ = v___x_4314_;
v_ref_4476_ = v___x_4318_;
v_suppressElabErrors_4477_ = v___x_4320_;
v_checkDeprecated_4478_ = v___x_4321_;
v_isRecordingDeps_4479_ = v___x_4320_;
goto v___jp_4464_;
}
else
{
v___y_4501_ = v___x_4320_;
goto v___jp_4500_;
}
}
v___jp_4284_:
{
lean_object* v___x_4286_; lean_object* v___x_4287_; 
v___x_4286_ = lean_mk_io_user_error(v_a_4285_);
v___x_4287_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4287_, 0, v___x_4286_);
return v___x_4287_;
}
v___jp_4288_:
{
lean_object* v___x_4290_; lean_object* v___x_4291_; lean_object* v___x_4292_; 
v___x_4290_ = l_Lean_MessageData_toString(v_msg_4289_);
v___x_4291_ = lean_mk_io_user_error(v___x_4290_);
v___x_4292_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4292_, 0, v___x_4291_);
return v___x_4292_;
}
v___jp_4293_:
{
if (lean_ptr_tag(v_a_4294_) == 0)
{
lean_object* v_msg_4295_; 
v_msg_4295_ = lean_ctor_get(v_a_4294_, 1);
lean_inc_ref(v_msg_4295_);
lean_dec_ref_known(v_a_4294_, 2);
v_msg_4289_ = v_msg_4295_;
goto v___jp_4288_;
}
else
{
lean_object* v_id_4296_; lean_object* v___x_4297_; 
v_id_4296_ = lean_ctor_get(v_a_4294_, 0);
lean_inc(v_id_4296_);
lean_dec_ref_known(v_a_4294_, 2);
v___x_4297_ = l_Lean_InternalExceptionId_getName(v_id_4296_);
if (lean_ptr_tag(v___x_4297_) == 0)
{
lean_object* v_a_4298_; lean_object* v___x_4299_; uint8_t v___x_4300_; lean_object* v___x_4301_; lean_object* v___x_4302_; 
lean_dec(v_id_4296_);
v_a_4298_ = lean_ctor_get(v___x_4297_, 0);
lean_inc(v_a_4298_);
lean_dec_ref_known(v___x_4297_, 1);
v___x_4299_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__0));
v___x_4300_ = 1;
v___x_4301_ = l_Lean_Name_toString(v_a_4298_, v___x_4300_);
v___x_4302_ = lean_string_append(v___x_4299_, v___x_4301_);
lean_dec_ref(v___x_4301_);
v_a_4285_ = v___x_4302_;
goto v___jp_4284_;
}
else
{
lean_object* v___x_4303_; lean_object* v___x_4304_; lean_object* v___x_4305_; lean_object* v___x_4306_; lean_object* v___x_4307_; 
lean_dec_ref_known(v___x_4297_, 1);
v___x_4303_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__1));
v___x_4304_ = l_Nat_reprFast(v_id_4296_);
lean_dec(v_id_4296_);
v___x_4305_ = lean_string_append(v___x_4303_, v___x_4304_);
lean_dec_ref(v___x_4304_);
v___x_4306_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__2));
v___x_4307_ = lean_string_append(v___x_4305_, v___x_4306_);
v_a_4285_ = v___x_4307_;
goto v___jp_4284_;
}
}
}
v___jp_4335_:
{
lean_object* v___x_4337_; lean_object* v___x_4338_; 
v___x_4337_ = lean_st_ref_get(v___x_4334_);
lean_dec(v___x_4334_);
lean_dec(v___x_4337_);
v___x_4338_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4338_, 0, v_a_4336_);
return v___x_4338_;
}
v___jp_4339_:
{
lean_object* v_a_4341_; 
v_a_4341_ = lean_ctor_get(v___y_4340_, 0);
lean_inc(v_a_4341_);
lean_dec_ref(v___y_4340_);
v_a_4336_ = v_a_4341_;
goto v___jp_4335_;
}
v___jp_4342_:
{
switch(v___y_4348_)
{
case 0:
{
lean_dec(v_sp_4280_);
if (v___y_4350_ == 0)
{
lean_object* v___x_4351_; lean_object* v___x_4352_; lean_object* v___x_4353_; lean_object* v___x_4354_; lean_object* v___x_4355_; lean_object* v___x_4356_; 
lean_dec_ref(v___y_4349_);
lean_dec_ref(v___y_4345_);
lean_dec_ref(v___y_4343_);
v___x_4351_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___closed__0));
v___x_4352_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_mod_4282_, v___x_4330_);
v___x_4353_ = lean_string_append(v___x_4351_, v___x_4352_);
lean_dec_ref(v___x_4352_);
v___x_4354_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___closed__1));
v___x_4355_ = lean_string_append(v___x_4353_, v___x_4354_);
v___x_4356_ = l_IO_println___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__13(v___x_4355_);
if (lean_ptr_tag(v___x_4356_) == 0)
{
lean_object* v_a_4357_; lean_object* v___x_4358_; 
v_a_4357_ = lean_ctor_get(v___x_4356_, 0);
lean_inc(v_a_4357_);
lean_dec_ref_known(v___x_4356_, 1);
v___x_4358_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___lam__0(v___y_4350_, v_a_4357_, v___y_4344_, v___y_4347_);
lean_dec(v___y_4347_);
lean_dec_ref(v___y_4344_);
v___y_4340_ = v___x_4358_;
goto v___jp_4339_;
}
else
{
lean_object* v_a_4359_; lean_object* v___x_4361_; uint8_t v_isShared_4362_; uint8_t v_isSharedCheck_4368_; 
lean_dec(v___y_4347_);
lean_dec_ref(v___y_4344_);
lean_dec(v___x_4334_);
v_a_4359_ = lean_ctor_get(v___x_4356_, 0);
v_isSharedCheck_4368_ = !lean_is_exclusive(v___x_4356_);
if (v_isSharedCheck_4368_ == 0)
{
v___x_4361_ = v___x_4356_;
v_isShared_4362_ = v_isSharedCheck_4368_;
goto v_resetjp_4360_;
}
else
{
lean_inc(v_a_4359_);
lean_dec(v___x_4356_);
v___x_4361_ = lean_box(0);
v_isShared_4362_ = v_isSharedCheck_4368_;
goto v_resetjp_4360_;
}
v_resetjp_4360_:
{
lean_object* v___x_4363_; lean_object* v___x_4365_; 
v___x_4363_ = lean_io_error_to_string(v_a_4359_);
if (v_isShared_4362_ == 0)
{
lean_ctor_set_tag(v___x_4361_, 3);
lean_ctor_set(v___x_4361_, 0, v___x_4363_);
v___x_4365_ = v___x_4361_;
goto v_reusejp_4364_;
}
else
{
lean_object* v_reuseFailAlloc_4367_; 
v_reuseFailAlloc_4367_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4367_, 0, v___x_4363_);
v___x_4365_ = v_reuseFailAlloc_4367_;
goto v_reusejp_4364_;
}
v_reusejp_4364_:
{
lean_object* v___x_4366_; 
v___x_4366_ = l_Lean_MessageData_ofFormat(v___x_4365_);
v_msg_4289_ = v___x_4366_;
goto v___jp_4288_;
}
}
}
}
else
{
lean_object* v___x_4369_; lean_object* v___x_4370_; lean_object* v___x_4371_; lean_object* v___x_4372_; lean_object* v___x_4373_; 
v___x_4369_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___closed__2));
v___x_4370_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_mod_4282_, v___y_4350_);
v___x_4371_ = lean_string_append(v___x_4369_, v___x_4370_);
lean_dec_ref(v___x_4370_);
v___x_4372_ = lean_array_get_size(v___y_4345_);
lean_dec_ref(v___y_4345_);
v___x_4373_ = l_Lean_Linter_EnvLinter_formatLinterResults(v___y_4343_, v___y_4349_, v___x_4330_, v___x_4371_, v___x_4372_, v___x_4330_, v___y_4344_, v___y_4347_);
lean_dec_ref(v___y_4349_);
if (lean_ptr_tag(v___x_4373_) == 0)
{
lean_object* v_a_4374_; lean_object* v___x_4375_; lean_object* v___x_4376_; 
v_a_4374_ = lean_ctor_get(v___x_4373_, 0);
lean_inc(v_a_4374_);
lean_dec_ref_known(v___x_4373_, 1);
v___x_4375_ = l_Lean_MessageData_toString(v_a_4374_);
v___x_4376_ = l_IO_print___at___00IO_println___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__13_spec__23(v___x_4375_);
if (lean_ptr_tag(v___x_4376_) == 0)
{
lean_object* v_a_4377_; lean_object* v___x_4378_; 
v_a_4377_ = lean_ctor_get(v___x_4376_, 0);
lean_inc(v_a_4377_);
lean_dec_ref_known(v___x_4376_, 1);
v___x_4378_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___lam__0(v___y_4350_, v_a_4377_, v___y_4344_, v___y_4347_);
lean_dec(v___y_4347_);
lean_dec_ref(v___y_4344_);
v___y_4340_ = v___x_4378_;
goto v___jp_4339_;
}
else
{
lean_object* v_a_4379_; lean_object* v___x_4381_; uint8_t v_isShared_4382_; uint8_t v_isSharedCheck_4388_; 
lean_dec(v___y_4347_);
lean_dec_ref(v___y_4344_);
lean_dec(v___x_4334_);
v_a_4379_ = lean_ctor_get(v___x_4376_, 0);
v_isSharedCheck_4388_ = !lean_is_exclusive(v___x_4376_);
if (v_isSharedCheck_4388_ == 0)
{
v___x_4381_ = v___x_4376_;
v_isShared_4382_ = v_isSharedCheck_4388_;
goto v_resetjp_4380_;
}
else
{
lean_inc(v_a_4379_);
lean_dec(v___x_4376_);
v___x_4381_ = lean_box(0);
v_isShared_4382_ = v_isSharedCheck_4388_;
goto v_resetjp_4380_;
}
v_resetjp_4380_:
{
lean_object* v___x_4383_; lean_object* v___x_4385_; 
v___x_4383_ = lean_io_error_to_string(v_a_4379_);
if (v_isShared_4382_ == 0)
{
lean_ctor_set_tag(v___x_4381_, 3);
lean_ctor_set(v___x_4381_, 0, v___x_4383_);
v___x_4385_ = v___x_4381_;
goto v_reusejp_4384_;
}
else
{
lean_object* v_reuseFailAlloc_4387_; 
v_reuseFailAlloc_4387_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4387_, 0, v___x_4383_);
v___x_4385_ = v_reuseFailAlloc_4387_;
goto v_reusejp_4384_;
}
v_reusejp_4384_:
{
lean_object* v___x_4386_; 
v___x_4386_ = l_Lean_MessageData_ofFormat(v___x_4385_);
v_msg_4289_ = v___x_4386_;
goto v___jp_4288_;
}
}
}
}
else
{
lean_object* v_a_4389_; 
lean_dec(v___y_4347_);
lean_dec_ref(v___y_4344_);
lean_dec(v___x_4334_);
v_a_4389_ = lean_ctor_get(v___x_4373_, 0);
lean_inc(v_a_4389_);
lean_dec_ref_known(v___x_4373_, 1);
v_a_4294_ = v_a_4389_;
goto v___jp_4293_;
}
}
}
case 1:
{
lean_object* v___x_4390_; lean_object* v_env_4391_; lean_object* v___x_4392_; lean_object* v___x_4393_; lean_object* v___x_4394_; size_t v_sz_4395_; size_t v___x_4396_; lean_object* v___x_4397_; 
lean_dec_ref(v___y_4349_);
lean_dec_ref(v___y_4345_);
lean_dec(v_mod_4282_);
v___x_4390_ = lean_st_ref_get(v___y_4347_);
v_env_4391_ = lean_ctor_get(v___x_4390_, 0);
lean_inc_ref(v_env_4391_);
lean_dec(v___x_4390_);
v___x_4392_ = l_Lean_Environment_mainModule(v_env_4391_);
lean_dec_ref(v_env_4391_);
v___x_4393_ = lean_box(v___y_4346_);
v___x_4394_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4394_, 0, v___x_4327_);
lean_ctor_set(v___x_4394_, 1, v___x_4393_);
v_sz_4395_ = lean_array_size(v___y_4343_);
v___x_4396_ = ((size_t)0ULL);
v___x_4397_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__4(v_sp_4280_, v___x_4392_, v___y_4343_, v_sz_4395_, v___x_4396_, v___x_4394_, v___y_4344_, v___y_4347_);
lean_dec(v___y_4347_);
lean_dec_ref(v___y_4344_);
lean_dec_ref(v___y_4343_);
if (lean_ptr_tag(v___x_4397_) == 0)
{
lean_object* v_a_4398_; lean_object* v_fst_4399_; lean_object* v_snd_4400_; lean_object* v___x_4401_; uint8_t v___x_4402_; 
v_a_4398_ = lean_ctor_get(v___x_4397_, 0);
lean_inc(v_a_4398_);
lean_dec_ref_known(v___x_4397_, 1);
v_fst_4399_ = lean_ctor_get(v_a_4398_, 0);
lean_inc(v_fst_4399_);
v_snd_4400_ = lean_ctor_get(v_a_4398_, 1);
lean_inc(v_snd_4400_);
lean_dec(v_a_4398_);
v___x_4401_ = lean_alloc_ctor(1, 1, 1);
lean_ctor_set(v___x_4401_, 0, v_fst_4399_);
v___x_4402_ = lean_unbox(v_snd_4400_);
lean_dec(v_snd_4400_);
lean_ctor_set_uint8(v___x_4401_, sizeof(void*)*1, v___x_4402_);
v_a_4336_ = v___x_4401_;
goto v___jp_4335_;
}
else
{
lean_object* v_a_4403_; 
lean_dec(v___x_4334_);
v_a_4403_ = lean_ctor_get(v___x_4397_, 0);
lean_inc(v_a_4403_);
lean_dec_ref_known(v___x_4397_, 1);
v_a_4294_ = v_a_4403_;
goto v___jp_4293_;
}
}
default: 
{
lean_object* v___x_4404_; lean_object* v_env_4405_; lean_object* v___x_4406_; size_t v_sz_4407_; size_t v___x_4408_; lean_object* v___x_4409_; 
lean_dec_ref(v___y_4349_);
lean_dec_ref(v___y_4345_);
lean_dec(v_mod_4282_);
lean_dec(v_sp_4280_);
v___x_4404_ = lean_st_ref_get(v___y_4347_);
v_env_4405_ = lean_ctor_get(v___x_4404_, 0);
lean_inc_ref(v_env_4405_);
lean_dec(v___x_4404_);
v___x_4406_ = l_Lean_Environment_mainModule(v_env_4405_);
lean_dec_ref(v_env_4405_);
v_sz_4407_ = lean_array_size(v___y_4343_);
v___x_4408_ = ((size_t)0ULL);
v___x_4409_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__9(v___x_4406_, v___y_4343_, v_sz_4407_, v___x_4408_, v___x_4327_, v___y_4344_, v___y_4347_);
lean_dec(v___y_4347_);
lean_dec_ref(v___y_4344_);
lean_dec_ref(v___y_4343_);
if (lean_ptr_tag(v___x_4409_) == 0)
{
lean_object* v_a_4410_; lean_object* v___x_4412_; uint8_t v_isShared_4413_; uint8_t v_isSharedCheck_4417_; 
v_a_4410_ = lean_ctor_get(v___x_4409_, 0);
v_isSharedCheck_4417_ = !lean_is_exclusive(v___x_4409_);
if (v_isSharedCheck_4417_ == 0)
{
v___x_4412_ = v___x_4409_;
v_isShared_4413_ = v_isSharedCheck_4417_;
goto v_resetjp_4411_;
}
else
{
lean_inc(v_a_4410_);
lean_dec(v___x_4409_);
v___x_4412_ = lean_box(0);
v_isShared_4413_ = v_isSharedCheck_4417_;
goto v_resetjp_4411_;
}
v_resetjp_4411_:
{
lean_object* v___x_4415_; 
if (v_isShared_4413_ == 0)
{
lean_ctor_set_tag(v___x_4412_, 2);
v___x_4415_ = v___x_4412_;
goto v_reusejp_4414_;
}
else
{
lean_object* v_reuseFailAlloc_4416_; 
v_reuseFailAlloc_4416_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4416_, 0, v_a_4410_);
v___x_4415_ = v_reuseFailAlloc_4416_;
goto v_reusejp_4414_;
}
v_reusejp_4414_:
{
v_a_4336_ = v___x_4415_;
goto v___jp_4335_;
}
}
}
else
{
lean_object* v_a_4418_; 
lean_dec(v___x_4334_);
v_a_4418_ = lean_ctor_get(v___x_4409_, 0);
lean_inc(v_a_4418_);
lean_dec_ref_known(v___x_4409_, 1);
v_a_4294_ = v_a_4418_;
goto v___jp_4293_;
}
}
}
}
v___jp_4419_:
{
lean_object* v___x_4426_; 
lean_inc_ref(v___y_4421_);
v___x_4426_ = l_Lean_Linter_EnvLinter_lintCore(v___y_4424_, v___y_4421_, v___y_4420_, v___y_4422_);
if (lean_ptr_tag(v___x_4426_) == 0)
{
lean_object* v_a_4427_; lean_object* v___x_4428_; uint8_t v___x_4429_; 
v_a_4427_ = lean_ctor_get(v___x_4426_, 0);
lean_inc(v_a_4427_);
lean_dec_ref_known(v___x_4426_, 1);
v___x_4428_ = lean_array_get_size(v_a_4427_);
v___x_4429_ = lean_nat_dec_lt(v___x_4314_, v___x_4428_);
if (v___x_4429_ == 0)
{
v___y_4343_ = v_a_4427_;
v___y_4344_ = v___y_4420_;
v___y_4345_ = v___y_4421_;
v___y_4346_ = v___y_4425_;
v___y_4347_ = v___y_4422_;
v___y_4348_ = v___y_4423_;
v___y_4349_ = v___y_4424_;
v___y_4350_ = v___x_4429_;
goto v___jp_4342_;
}
else
{
if (v___x_4429_ == 0)
{
v___y_4343_ = v_a_4427_;
v___y_4344_ = v___y_4420_;
v___y_4345_ = v___y_4421_;
v___y_4346_ = v___y_4425_;
v___y_4347_ = v___y_4422_;
v___y_4348_ = v___y_4423_;
v___y_4349_ = v___y_4424_;
v___y_4350_ = v___x_4429_;
goto v___jp_4342_;
}
else
{
size_t v___x_4430_; size_t v___x_4431_; uint8_t v___x_4432_; 
v___x_4430_ = ((size_t)0ULL);
v___x_4431_ = lean_usize_of_nat(v___x_4428_);
v___x_4432_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__10(v___y_4425_, v_a_4427_, v___x_4430_, v___x_4431_);
v___y_4343_ = v_a_4427_;
v___y_4344_ = v___y_4420_;
v___y_4345_ = v___y_4421_;
v___y_4346_ = v___y_4425_;
v___y_4347_ = v___y_4422_;
v___y_4348_ = v___y_4423_;
v___y_4349_ = v___y_4424_;
v___y_4350_ = v___x_4432_;
goto v___jp_4342_;
}
}
}
else
{
lean_object* v_a_4433_; 
lean_dec_ref(v___y_4424_);
lean_dec(v___y_4422_);
lean_dec_ref(v___y_4421_);
lean_dec_ref(v___y_4420_);
lean_dec(v___x_4334_);
lean_dec(v_mod_4282_);
lean_dec(v_sp_4280_);
v_a_4433_ = lean_ctor_get(v___x_4426_, 0);
lean_inc(v_a_4433_);
lean_dec_ref_known(v___x_4426_, 1);
v_a_4294_ = v_a_4433_;
goto v___jp_4293_;
}
}
v___jp_4434_:
{
lean_object* v___x_4440_; 
v___x_4440_ = l_Lean_Linter_EnvLinter_getEnvLinters(v___y_4439_, v___y_4435_, v___y_4436_);
lean_dec(v___y_4439_);
if (lean_ptr_tag(v___x_4440_) == 0)
{
lean_object* v_a_4441_; lean_object* v___x_4442_; uint8_t v___x_4443_; 
v_a_4441_ = lean_ctor_get(v___x_4440_, 0);
lean_inc(v_a_4441_);
lean_dec_ref_known(v___x_4440_, 1);
v___x_4442_ = lean_array_get_size(v_a_4441_);
v___x_4443_ = lean_nat_dec_eq(v___x_4442_, v___x_4314_);
if (v___x_4443_ == 0)
{
v___y_4420_ = v___y_4435_;
v___y_4421_ = v_a_4441_;
v___y_4422_ = v___y_4436_;
v___y_4423_ = v___y_4437_;
v___y_4424_ = v___y_4438_;
v___y_4425_ = v___x_4443_;
goto v___jp_4419_;
}
else
{
uint8_t v___x_4444_; uint8_t v___x_4445_; 
v___x_4444_ = 0;
v___x_4445_ = l_Lake_BuiltinLint_instBEqMode_beq(v___y_4437_, v___x_4444_);
if (v___x_4445_ == 0)
{
v___y_4420_ = v___y_4435_;
v___y_4421_ = v_a_4441_;
v___y_4422_ = v___y_4436_;
v___y_4423_ = v___y_4437_;
v___y_4424_ = v___y_4438_;
v___y_4425_ = v___x_4445_;
goto v___jp_4419_;
}
else
{
lean_object* v___x_4446_; lean_object* v___x_4447_; lean_object* v___x_4448_; lean_object* v___x_4449_; lean_object* v___x_4450_; lean_object* v___x_4451_; 
lean_dec(v_a_4441_);
lean_dec_ref(v___y_4438_);
lean_dec(v___y_4436_);
lean_dec_ref(v___y_4435_);
lean_dec(v_sp_4280_);
v___x_4446_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___closed__3));
v___x_4447_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_mod_4282_, v___x_4445_);
v___x_4448_ = lean_string_append(v___x_4446_, v___x_4447_);
lean_dec_ref(v___x_4447_);
v___x_4449_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___closed__1));
v___x_4450_ = lean_string_append(v___x_4448_, v___x_4449_);
v___x_4451_ = l_IO_println___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__13(v___x_4450_);
if (lean_ptr_tag(v___x_4451_) == 0)
{
lean_object* v___x_4452_; 
lean_dec_ref_known(v___x_4451_, 1);
v___x_4452_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___closed__4));
v_a_4336_ = v___x_4452_;
goto v___jp_4335_;
}
else
{
lean_object* v_a_4453_; lean_object* v___x_4455_; uint8_t v_isShared_4456_; uint8_t v_isSharedCheck_4462_; 
lean_dec(v___x_4334_);
v_a_4453_ = lean_ctor_get(v___x_4451_, 0);
v_isSharedCheck_4462_ = !lean_is_exclusive(v___x_4451_);
if (v_isSharedCheck_4462_ == 0)
{
v___x_4455_ = v___x_4451_;
v_isShared_4456_ = v_isSharedCheck_4462_;
goto v_resetjp_4454_;
}
else
{
lean_inc(v_a_4453_);
lean_dec(v___x_4451_);
v___x_4455_ = lean_box(0);
v_isShared_4456_ = v_isSharedCheck_4462_;
goto v_resetjp_4454_;
}
v_resetjp_4454_:
{
lean_object* v___x_4457_; lean_object* v___x_4459_; 
v___x_4457_ = lean_io_error_to_string(v_a_4453_);
if (v_isShared_4456_ == 0)
{
lean_ctor_set_tag(v___x_4455_, 3);
lean_ctor_set(v___x_4455_, 0, v___x_4457_);
v___x_4459_ = v___x_4455_;
goto v_reusejp_4458_;
}
else
{
lean_object* v_reuseFailAlloc_4461_; 
v_reuseFailAlloc_4461_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4461_, 0, v___x_4457_);
v___x_4459_ = v_reuseFailAlloc_4461_;
goto v_reusejp_4458_;
}
v_reusejp_4458_:
{
lean_object* v___x_4460_; 
v___x_4460_ = l_Lean_MessageData_ofFormat(v___x_4459_);
v_msg_4289_ = v___x_4460_;
goto v___jp_4288_;
}
}
}
}
}
}
else
{
lean_object* v_a_4463_; 
lean_dec_ref(v___y_4438_);
lean_dec(v___y_4436_);
lean_dec_ref(v___y_4435_);
lean_dec(v___x_4334_);
lean_dec(v_mod_4282_);
lean_dec(v_sp_4280_);
v_a_4463_ = lean_ctor_get(v___x_4440_, 0);
lean_inc(v_a_4463_);
lean_dec_ref_known(v___x_4440_, 1);
v_a_4294_ = v_a_4463_;
goto v___jp_4293_;
}
}
v___jp_4464_:
{
lean_object* v___x_4480_; lean_object* v___x_4481_; lean_object* v___x_4482_; lean_object* v___x_4483_; 
v___x_4480_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___closed__5, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___closed__5_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___closed__5);
lean_inc(v_currMacroScope_4472_);
lean_inc(v_quotContext_4471_);
lean_inc(v_maxHeartbeats_4470_);
lean_inc(v_openDecls_4468_);
lean_inc(v_currNamespace_4467_);
lean_inc_ref(v_fileMap_4466_);
lean_inc_ref(v_fileName_4465_);
v___x_4481_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_4481_, 0, v_fileName_4465_);
lean_ctor_set(v___x_4481_, 1, v_fileMap_4466_);
lean_ctor_set(v___x_4481_, 2, v___x_4311_);
lean_ctor_set(v___x_4481_, 3, v___x_4480_);
lean_ctor_set(v___x_4481_, 4, v_currNamespace_4467_);
lean_ctor_set(v___x_4481_, 5, v_openDecls_4468_);
lean_ctor_set(v___x_4481_, 6, v_initHeartbeats_4469_);
lean_ctor_set(v___x_4481_, 7, v_maxHeartbeats_4470_);
lean_ctor_set(v___x_4481_, 8, v_quotContext_4471_);
lean_ctor_set(v___x_4481_, 9, v_currMacroScope_4472_);
lean_ctor_set(v___x_4481_, 10, v_cancelTk_x3f_4473_);
lean_ctor_set(v___x_4481_, 11, v_inheritedTraceOptions_4474_);
lean_inc(v_ref_4476_);
v___x_4482_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_4482_, 0, v___x_4481_);
lean_ctor_set(v___x_4482_, 1, v_currRecDepth_4475_);
lean_ctor_set(v___x_4482_, 2, v_ref_4476_);
lean_ctor_set_uint16(v___x_4482_, sizeof(void*)*3, v___x_4319_);
lean_ctor_set_uint8(v___x_4482_, sizeof(void*)*3 + 2, v_suppressElabErrors_4477_);
lean_ctor_set_uint8(v___x_4482_, sizeof(void*)*3 + 3, v_checkDeprecated_4478_);
lean_ctor_set_uint8(v___x_4482_, sizeof(void*)*3 + 4, v_isRecordingDeps_4479_);
v___x_4483_ = l_Lean_Linter_EnvLinter_getDeclsInPackage___redArg(v___x_4308_, v___x_4334_);
lean_dec(v___x_4308_);
if (lean_ptr_tag(v___x_4483_) == 0)
{
uint8_t v_lintOnly_4484_; 
v_lintOnly_4484_ = lean_ctor_get_uint8(v_args_4278_, sizeof(void*)*4);
if (v_lintOnly_4484_ == 0)
{
lean_object* v_a_4485_; uint8_t v_mode_4486_; 
lean_dec_ref(v_linterOpts_4279_);
v_a_4485_ = lean_ctor_get(v___x_4483_, 0);
lean_inc(v_a_4485_);
lean_dec_ref_known(v___x_4483_, 1);
v_mode_4486_ = lean_ctor_get_uint8(v_args_4278_, sizeof(void*)*4 + 1);
lean_inc(v___x_4334_);
v___y_4435_ = v___x_4482_;
v___y_4436_ = v___x_4334_;
v___y_4437_ = v_mode_4486_;
v___y_4438_ = v_a_4485_;
v___y_4439_ = v___x_4317_;
goto v___jp_4434_;
}
else
{
lean_object* v_a_4487_; lean_object* v___x_4489_; uint8_t v_isShared_4490_; uint8_t v_isSharedCheck_4495_; 
v_a_4487_ = lean_ctor_get(v___x_4483_, 0);
v_isSharedCheck_4495_ = !lean_is_exclusive(v___x_4483_);
if (v_isSharedCheck_4495_ == 0)
{
v___x_4489_ = v___x_4483_;
v_isShared_4490_ = v_isSharedCheck_4495_;
goto v_resetjp_4488_;
}
else
{
lean_inc(v_a_4487_);
lean_dec(v___x_4483_);
v___x_4489_ = lean_box(0);
v_isShared_4490_ = v_isSharedCheck_4495_;
goto v_resetjp_4488_;
}
v_resetjp_4488_:
{
uint8_t v_mode_4491_; lean_object* v___x_4493_; 
v_mode_4491_ = lean_ctor_get_uint8(v_args_4278_, sizeof(void*)*4 + 1);
if (v_isShared_4490_ == 0)
{
lean_ctor_set_tag(v___x_4489_, 1);
lean_ctor_set(v___x_4489_, 0, v_linterOpts_4279_);
v___x_4493_ = v___x_4489_;
goto v_reusejp_4492_;
}
else
{
lean_object* v_reuseFailAlloc_4494_; 
v_reuseFailAlloc_4494_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4494_, 0, v_linterOpts_4279_);
v___x_4493_ = v_reuseFailAlloc_4494_;
goto v_reusejp_4492_;
}
v_reusejp_4492_:
{
lean_inc(v___x_4334_);
v___y_4435_ = v___x_4482_;
v___y_4436_ = v___x_4334_;
v___y_4437_ = v_mode_4491_;
v___y_4438_ = v_a_4487_;
v___y_4439_ = v___x_4493_;
goto v___jp_4434_;
}
}
}
}
else
{
lean_object* v_a_4496_; 
lean_dec_ref_known(v___x_4482_, 3);
lean_dec(v___x_4334_);
lean_dec(v_mod_4282_);
lean_dec(v_sp_4280_);
lean_dec_ref(v_linterOpts_4279_);
v_a_4496_ = lean_ctor_get(v___x_4483_, 0);
lean_inc(v_a_4496_);
lean_dec_ref_known(v___x_4483_, 1);
v_a_4294_ = v_a_4496_;
goto v___jp_4293_;
}
}
v___jp_4500_:
{
lean_object* v___x_4502_; lean_object* v_env_4503_; lean_object* v_nextMacroScope_4504_; lean_object* v_ngen_4505_; lean_object* v_auxDeclNGen_4506_; lean_object* v_traceState_4507_; lean_object* v_recordedDeps_4508_; lean_object* v_messages_4509_; lean_object* v_infoState_4510_; lean_object* v_snapshotTasks_4511_; lean_object* v___x_4513_; uint8_t v_isShared_4514_; uint8_t v_isSharedCheck_4520_; 
v___x_4502_ = lean_st_ref_take(v___x_4334_);
v_env_4503_ = lean_ctor_get(v___x_4502_, 0);
v_nextMacroScope_4504_ = lean_ctor_get(v___x_4502_, 1);
v_ngen_4505_ = lean_ctor_get(v___x_4502_, 2);
v_auxDeclNGen_4506_ = lean_ctor_get(v___x_4502_, 3);
v_traceState_4507_ = lean_ctor_get(v___x_4502_, 4);
v_recordedDeps_4508_ = lean_ctor_get(v___x_4502_, 6);
v_messages_4509_ = lean_ctor_get(v___x_4502_, 7);
v_infoState_4510_ = lean_ctor_get(v___x_4502_, 8);
v_snapshotTasks_4511_ = lean_ctor_get(v___x_4502_, 9);
v_isSharedCheck_4520_ = !lean_is_exclusive(v___x_4502_);
if (v_isSharedCheck_4520_ == 0)
{
lean_object* v_unused_4521_; 
v_unused_4521_ = lean_ctor_get(v___x_4502_, 5);
lean_dec(v_unused_4521_);
v___x_4513_ = v___x_4502_;
v_isShared_4514_ = v_isSharedCheck_4520_;
goto v_resetjp_4512_;
}
else
{
lean_inc(v_snapshotTasks_4511_);
lean_inc(v_infoState_4510_);
lean_inc(v_messages_4509_);
lean_inc(v_recordedDeps_4508_);
lean_inc(v_traceState_4507_);
lean_inc(v_auxDeclNGen_4506_);
lean_inc(v_ngen_4505_);
lean_inc(v_nextMacroScope_4504_);
lean_inc(v_env_4503_);
lean_dec(v___x_4502_);
v___x_4513_ = lean_box(0);
v_isShared_4514_ = v_isSharedCheck_4520_;
goto v_resetjp_4512_;
}
v_resetjp_4512_:
{
lean_object* v___x_4515_; lean_object* v___x_4517_; 
v___x_4515_ = l_Lean_Kernel_enableDiag(v_env_4503_, v___y_4501_);
if (v_isShared_4514_ == 0)
{
lean_ctor_set(v___x_4513_, 5, v___x_4326_);
lean_ctor_set(v___x_4513_, 0, v___x_4515_);
v___x_4517_ = v___x_4513_;
goto v_reusejp_4516_;
}
else
{
lean_object* v_reuseFailAlloc_4519_; 
v_reuseFailAlloc_4519_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4519_, 0, v___x_4515_);
lean_ctor_set(v_reuseFailAlloc_4519_, 1, v_nextMacroScope_4504_);
lean_ctor_set(v_reuseFailAlloc_4519_, 2, v_ngen_4505_);
lean_ctor_set(v_reuseFailAlloc_4519_, 3, v_auxDeclNGen_4506_);
lean_ctor_set(v_reuseFailAlloc_4519_, 4, v_traceState_4507_);
lean_ctor_set(v_reuseFailAlloc_4519_, 5, v___x_4326_);
lean_ctor_set(v_reuseFailAlloc_4519_, 6, v_recordedDeps_4508_);
lean_ctor_set(v_reuseFailAlloc_4519_, 7, v_messages_4509_);
lean_ctor_set(v_reuseFailAlloc_4519_, 8, v_infoState_4510_);
lean_ctor_set(v_reuseFailAlloc_4519_, 9, v_snapshotTasks_4511_);
v___x_4517_ = v_reuseFailAlloc_4519_;
goto v_reusejp_4516_;
}
v_reusejp_4516_:
{
lean_object* v___x_4518_; 
v___x_4518_ = lean_st_ref_put(v___x_4334_, v___x_4517_);
v_fileName_4465_ = v___x_4309_;
v_fileMap_4466_ = v___x_4310_;
v_currNamespace_4467_ = v___x_4312_;
v_openDecls_4468_ = v___x_4313_;
v_initHeartbeats_4469_ = v___x_4333_;
v_maxHeartbeats_4470_ = v___x_4315_;
v_quotContext_4471_ = v___x_4312_;
v_currMacroScope_4472_ = v___x_4316_;
v_cancelTk_x3f_4473_ = v___x_4317_;
v_inheritedTraceOptions_4474_ = v___x_4498_;
v_currRecDepth_4475_ = v___x_4314_;
v_ref_4476_ = v___x_4318_;
v_suppressElabErrors_4477_ = v___x_4320_;
v_checkDeprecated_4478_ = v___x_4321_;
v_isRecordingDeps_4479_ = v___x_4320_;
goto v___jp_4464_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___boxed(lean_object* v_args_4525_, lean_object* v_linterOpts_4526_, lean_object* v_sp_4527_, lean_object* v_env_4528_, lean_object* v_mod_4529_, lean_object* v_a_4530_){
_start:
{
lean_object* v_res_4531_; 
v_res_4531_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters(v_args_4525_, v_linterOpts_4526_, v_sp_4527_, v_env_4528_, v_mod_4529_);
lean_dec_ref(v_args_4525_);
return v_res_4531_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__5(lean_object* v_00_u03b4_4532_, lean_object* v_t_4533_, lean_object* v_k_4534_, lean_object* v_fallback_4535_){
_start:
{
lean_object* v___x_4536_; 
v___x_4536_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__5___redArg(v_t_4533_, v_k_4534_, v_fallback_4535_);
return v___x_4536_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__5___boxed(lean_object* v_00_u03b4_4537_, lean_object* v_t_4538_, lean_object* v_k_4539_, lean_object* v_fallback_4540_){
_start:
{
lean_object* v_res_4541_; 
v_res_4541_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__5(v_00_u03b4_4537_, v_t_4538_, v_k_4539_, v_fallback_4540_);
lean_dec(v_fallback_4540_);
lean_dec_ref(v_k_4539_);
lean_dec(v_t_4538_);
return v_res_4541_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__6(lean_object* v_00_u03b2_4542_, lean_object* v_k_4543_, lean_object* v_v_4544_, lean_object* v_t_4545_, lean_object* v_hl_4546_){
_start:
{
lean_object* v___x_4547_; 
v___x_4547_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__6___redArg(v_k_4543_, v_v_4544_, v_t_4545_);
return v___x_4547_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__8(lean_object* v_fst_4548_, lean_object* v_init_4549_, lean_object* v_x_4550_, lean_object* v___y_4551_, lean_object* v___y_4552_){
_start:
{
lean_object* v___x_4554_; 
v___x_4554_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__8___redArg(v_fst_4548_, v_init_4549_, v_x_4550_);
return v___x_4554_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__8___boxed(lean_object* v_fst_4555_, lean_object* v_init_4556_, lean_object* v_x_4557_, lean_object* v___y_4558_, lean_object* v___y_4559_, lean_object* v___y_4560_){
_start:
{
lean_object* v_res_4561_; 
v_res_4561_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__8(v_fst_4555_, v_init_4556_, v_x_4557_, v___y_4558_, v___y_4559_);
lean_dec(v___y_4559_);
lean_dec_ref(v___y_4558_);
return v_res_4561_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_4562_, lean_object* v_constName_4563_, lean_object* v___y_4564_, lean_object* v___y_4565_){
_start:
{
lean_object* v___x_4567_; 
v___x_4567_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1___redArg(v_constName_4563_, v___y_4564_, v___y_4565_);
return v___x_4567_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b1_4568_, lean_object* v_constName_4569_, lean_object* v___y_4570_, lean_object* v___y_4571_, lean_object* v___y_4572_){
_start:
{
lean_object* v_res_4573_; 
v_res_4573_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1(v_00_u03b1_4568_, v_constName_4569_, v___y_4570_, v___y_4571_);
lean_dec(v___y_4571_);
lean_dec_ref(v___y_4570_);
return v_res_4573_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12(lean_object* v_00_u03b1_4574_, lean_object* v_ref_4575_, lean_object* v_constName_4576_, lean_object* v___y_4577_, lean_object* v___y_4578_){
_start:
{
lean_object* v___x_4580_; 
v___x_4580_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___redArg(v_ref_4575_, v_constName_4576_, v___y_4577_, v___y_4578_);
return v___x_4580_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12___boxed(lean_object* v_00_u03b1_4581_, lean_object* v_ref_4582_, lean_object* v_constName_4583_, lean_object* v___y_4584_, lean_object* v___y_4585_, lean_object* v___y_4586_){
_start:
{
lean_object* v_res_4587_; 
v_res_4587_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12(v_00_u03b1_4581_, v_ref_4582_, v_constName_4583_, v___y_4584_, v___y_4585_);
lean_dec(v___y_4585_);
lean_dec_ref(v___y_4584_);
lean_dec(v_ref_4582_);
return v_res_4587_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13(lean_object* v_00_u03b1_4588_, lean_object* v_ref_4589_, lean_object* v_msg_4590_, lean_object* v_declHint_4591_, lean_object* v___y_4592_, lean_object* v___y_4593_){
_start:
{
lean_object* v___x_4595_; 
v___x_4595_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13___redArg(v_ref_4589_, v_msg_4590_, v_declHint_4591_, v___y_4592_, v___y_4593_);
return v___x_4595_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13___boxed(lean_object* v_00_u03b1_4596_, lean_object* v_ref_4597_, lean_object* v_msg_4598_, lean_object* v_declHint_4599_, lean_object* v___y_4600_, lean_object* v___y_4601_, lean_object* v___y_4602_){
_start:
{
lean_object* v_res_4603_; 
v_res_4603_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13(v_00_u03b1_4596_, v_ref_4597_, v_msg_4598_, v_declHint_4599_, v___y_4600_, v___y_4601_);
lean_dec(v___y_4601_);
lean_dec_ref(v___y_4600_);
lean_dec(v_ref_4597_);
return v_res_4603_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15(lean_object* v_msg_4604_, lean_object* v_declHint_4605_, lean_object* v___y_4606_, lean_object* v___y_4607_){
_start:
{
lean_object* v___x_4609_; 
v___x_4609_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___redArg(v_msg_4604_, v_declHint_4605_, v___y_4607_);
return v___x_4609_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15___boxed(lean_object* v_msg_4610_, lean_object* v_declHint_4611_, lean_object* v___y_4612_, lean_object* v___y_4613_, lean_object* v___y_4614_){
_start:
{
lean_object* v_res_4615_; 
v_res_4615_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__14_spec__15(v_msg_4610_, v_declHint_4611_, v___y_4612_, v___y_4613_);
lean_dec(v___y_4613_);
lean_dec_ref(v___y_4612_);
return v_res_4615_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15(lean_object* v_00_u03b1_4616_, lean_object* v_ref_4617_, lean_object* v_msg_4618_, lean_object* v___y_4619_, lean_object* v___y_4620_){
_start:
{
lean_object* v___x_4622_; 
v___x_4622_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15___redArg(v_ref_4617_, v_msg_4618_, v___y_4619_, v___y_4620_);
return v___x_4622_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15___boxed(lean_object* v_00_u03b1_4623_, lean_object* v_ref_4624_, lean_object* v_msg_4625_, lean_object* v___y_4626_, lean_object* v___y_4627_, lean_object* v___y_4628_){
_start:
{
lean_object* v_res_4629_; 
v_res_4629_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15(v_00_u03b1_4623_, v_ref_4624_, v_msg_4625_, v___y_4626_, v___y_4627_);
lean_dec(v___y_4627_);
lean_dec_ref(v___y_4626_);
lean_dec(v_ref_4624_);
return v_res_4629_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17(lean_object* v_00_u03b1_4630_, lean_object* v_msg_4631_, lean_object* v___y_4632_, lean_object* v___y_4633_){
_start:
{
lean_object* v___x_4635_; 
v___x_4635_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17___redArg(v_msg_4631_, v___y_4632_, v___y_4633_);
return v___x_4635_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17___boxed(lean_object* v_00_u03b1_4636_, lean_object* v_msg_4637_, lean_object* v___y_4638_, lean_object* v___y_4639_, lean_object* v___y_4640_){
_start:
{
lean_object* v_res_4641_; 
v_res_4641_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters_spec__0_spec__0_spec__1_spec__12_spec__13_spec__15_spec__17(v_00_u03b1_4636_, v_msg_4637_, v___y_4638_, v___y_4639_);
lean_dec(v___y_4639_);
lean_dec_ref(v___y_4638_);
return v_res_4641_;
}
}
LEAN_EXPORT lean_object* l_IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks_spec__0(lean_object* v_s_4642_){
_start:
{
lean_object* v___x_4644_; lean_object* v___x_4645_; lean_object* v___x_4646_; uint32_t v___x_4647_; lean_object* v___x_4648_; lean_object* v___x_4649_; 
v___x_4644_ = l_Std_Format_defWidth;
v___x_4645_ = lean_unsigned_to_nat(0u);
v___x_4646_ = l_Std_Format_pretty(v_s_4642_, v___x_4644_, v___x_4645_, v___x_4645_);
v___x_4647_ = 10;
v___x_4648_ = lean_string_push(v___x_4646_, v___x_4647_);
v___x_4649_ = l_IO_eprint___at___00IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17_spec__29(v___x_4648_);
return v___x_4649_;
}
}
LEAN_EXPORT lean_object* l_IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks_spec__0___boxed(lean_object* v_s_4650_, lean_object* v_a_4651_){
_start:
{
lean_object* v_res_4652_; 
v_res_4652_ = l_IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks_spec__0(v_s_4650_);
return v_res_4652_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks_spec__1___redArg(lean_object* v_as_4653_, size_t v_sz_4654_, size_t v_i_4655_, lean_object* v_b_4656_, lean_object* v___y_4657_){
_start:
{
uint8_t v___x_4659_; 
v___x_4659_ = lean_usize_dec_lt(v_i_4655_, v_sz_4654_);
if (v___x_4659_ == 0)
{
lean_object* v___x_4660_; 
v___x_4660_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4660_, 0, v_b_4656_);
return v___x_4660_;
}
else
{
lean_object* v___x_4661_; lean_object* v_a_4662_; lean_object* v___x_4663_; lean_object* v___x_4664_; lean_object* v_ref_4665_; lean_object* v___x_4666_; 
v___x_4661_ = lean_box(0);
v_a_4662_ = lean_array_uget_borrowed(v_as_4653_, v_i_4655_);
v___x_4663_ = lean_box(0);
lean_inc(v_a_4662_);
v___x_4664_ = l_Lean_MessageData_format(v_a_4662_, v___x_4663_);
v_ref_4665_ = lean_ctor_get(v___y_4657_, 2);
v___x_4666_ = l_IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks_spec__0(v___x_4664_);
if (lean_ptr_tag(v___x_4666_) == 0)
{
size_t v___x_4667_; size_t v___x_4668_; 
lean_dec_ref_known(v___x_4666_, 1);
v___x_4667_ = ((size_t)1ULL);
v___x_4668_ = lean_usize_add(v_i_4655_, v___x_4667_);
v_i_4655_ = v___x_4668_;
v_b_4656_ = v___x_4661_;
goto _start;
}
else
{
lean_object* v_a_4670_; lean_object* v___x_4672_; uint8_t v_isShared_4673_; uint8_t v_isSharedCheck_4681_; 
v_a_4670_ = lean_ctor_get(v___x_4666_, 0);
v_isSharedCheck_4681_ = !lean_is_exclusive(v___x_4666_);
if (v_isSharedCheck_4681_ == 0)
{
v___x_4672_ = v___x_4666_;
v_isShared_4673_ = v_isSharedCheck_4681_;
goto v_resetjp_4671_;
}
else
{
lean_inc(v_a_4670_);
lean_dec(v___x_4666_);
v___x_4672_ = lean_box(0);
v_isShared_4673_ = v_isSharedCheck_4681_;
goto v_resetjp_4671_;
}
v_resetjp_4671_:
{
lean_object* v___x_4674_; lean_object* v___x_4675_; lean_object* v___x_4676_; lean_object* v___x_4677_; lean_object* v___x_4679_; 
v___x_4674_ = lean_io_error_to_string(v_a_4670_);
v___x_4675_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4675_, 0, v___x_4674_);
v___x_4676_ = l_Lean_MessageData_ofFormat(v___x_4675_);
lean_inc(v_ref_4665_);
v___x_4677_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4677_, 0, v_ref_4665_);
lean_ctor_set(v___x_4677_, 1, v___x_4676_);
if (v_isShared_4673_ == 0)
{
lean_ctor_set(v___x_4672_, 0, v___x_4677_);
v___x_4679_ = v___x_4672_;
goto v_reusejp_4678_;
}
else
{
lean_object* v_reuseFailAlloc_4680_; 
v_reuseFailAlloc_4680_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4680_, 0, v___x_4677_);
v___x_4679_ = v_reuseFailAlloc_4680_;
goto v_reusejp_4678_;
}
v_reusejp_4678_:
{
return v___x_4679_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks_spec__1___redArg___boxed(lean_object* v_as_4682_, lean_object* v_sz_4683_, lean_object* v_i_4684_, lean_object* v_b_4685_, lean_object* v___y_4686_, lean_object* v___y_4687_){
_start:
{
size_t v_sz_boxed_4688_; size_t v_i_boxed_4689_; lean_object* v_res_4690_; 
v_sz_boxed_4688_ = lean_unbox_usize(v_sz_4683_);
lean_dec(v_sz_4683_);
v_i_boxed_4689_ = lean_unbox_usize(v_i_4684_);
lean_dec(v_i_4684_);
v_res_4690_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks_spec__1___redArg(v_as_4682_, v_sz_boxed_4688_, v_i_boxed_4689_, v_b_4685_, v___y_4686_);
lean_dec_ref(v___y_4686_);
lean_dec_ref(v_as_4682_);
return v_res_4690_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks___lam__0(lean_object* v_errors_4691_, lean_object* v_entries_4692_, lean_object* v_____r_4693_, uint8_t v_anyFailed_4694_, lean_object* v___y_4695_, lean_object* v___y_4696_){
_start:
{
lean_object* v___x_4698_; size_t v_sz_4699_; size_t v___x_4700_; lean_object* v___x_4701_; 
v___x_4698_ = lean_box(0);
v_sz_4699_ = lean_array_size(v_errors_4691_);
v___x_4700_ = ((size_t)0ULL);
v___x_4701_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks_spec__1___redArg(v_errors_4691_, v_sz_4699_, v___x_4700_, v___x_4698_, v___y_4695_);
if (lean_ptr_tag(v___x_4701_) == 0)
{
lean_object* v___x_4703_; uint8_t v_isShared_4704_; uint8_t v_isSharedCheck_4710_; 
v_isSharedCheck_4710_ = !lean_is_exclusive(v___x_4701_);
if (v_isSharedCheck_4710_ == 0)
{
lean_object* v_unused_4711_; 
v_unused_4711_ = lean_ctor_get(v___x_4701_, 0);
lean_dec(v_unused_4711_);
v___x_4703_ = v___x_4701_;
v_isShared_4704_ = v_isSharedCheck_4710_;
goto v_resetjp_4702_;
}
else
{
lean_dec(v___x_4701_);
v___x_4703_ = lean_box(0);
v_isShared_4704_ = v_isSharedCheck_4710_;
goto v_resetjp_4702_;
}
v_resetjp_4702_:
{
lean_object* v___x_4705_; lean_object* v___x_4706_; lean_object* v___x_4708_; 
v___x_4705_ = lean_box(v_anyFailed_4694_);
v___x_4706_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4706_, 0, v_entries_4692_);
lean_ctor_set(v___x_4706_, 1, v___x_4705_);
if (v_isShared_4704_ == 0)
{
lean_ctor_set(v___x_4703_, 0, v___x_4706_);
v___x_4708_ = v___x_4703_;
goto v_reusejp_4707_;
}
else
{
lean_object* v_reuseFailAlloc_4709_; 
v_reuseFailAlloc_4709_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4709_, 0, v___x_4706_);
v___x_4708_ = v_reuseFailAlloc_4709_;
goto v_reusejp_4707_;
}
v_reusejp_4707_:
{
return v___x_4708_;
}
}
}
else
{
lean_object* v_a_4712_; lean_object* v___x_4714_; uint8_t v_isShared_4715_; uint8_t v_isSharedCheck_4719_; 
lean_dec_ref(v_entries_4692_);
v_a_4712_ = lean_ctor_get(v___x_4701_, 0);
v_isSharedCheck_4719_ = !lean_is_exclusive(v___x_4701_);
if (v_isSharedCheck_4719_ == 0)
{
v___x_4714_ = v___x_4701_;
v_isShared_4715_ = v_isSharedCheck_4719_;
goto v_resetjp_4713_;
}
else
{
lean_inc(v_a_4712_);
lean_dec(v___x_4701_);
v___x_4714_ = lean_box(0);
v_isShared_4715_ = v_isSharedCheck_4719_;
goto v_resetjp_4713_;
}
v_resetjp_4713_:
{
lean_object* v___x_4717_; 
if (v_isShared_4715_ == 0)
{
v___x_4717_ = v___x_4714_;
goto v_reusejp_4716_;
}
else
{
lean_object* v_reuseFailAlloc_4718_; 
v_reuseFailAlloc_4718_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4718_, 0, v_a_4712_);
v___x_4717_ = v_reuseFailAlloc_4718_;
goto v_reusejp_4716_;
}
v_reusejp_4716_:
{
return v___x_4717_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks___lam__0___boxed(lean_object* v_errors_4720_, lean_object* v_entries_4721_, lean_object* v_____r_4722_, lean_object* v_anyFailed_4723_, lean_object* v___y_4724_, lean_object* v___y_4725_, lean_object* v___y_4726_){
_start:
{
uint8_t v_anyFailed_boxed_4727_; lean_object* v_res_4728_; 
v_anyFailed_boxed_4727_ = lean_unbox(v_anyFailed_4723_);
v_res_4728_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks___lam__0(v_errors_4720_, v_entries_4721_, v_____r_4722_, v_anyFailed_boxed_4727_, v___y_4724_, v___y_4725_);
lean_dec(v___y_4725_);
lean_dec_ref(v___y_4724_);
lean_dec_ref(v_errors_4720_);
return v_res_4728_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks(lean_object* v_sp_4729_, lean_object* v_env_4730_, lean_object* v_mod_4731_){
_start:
{
lean_object* v_a_4734_; lean_object* v_a_4738_; uint8_t v_anyFailed_4755_; lean_object* v___x_4756_; lean_object* v___x_4757_; lean_object* v___x_4758_; lean_object* v___x_4759_; lean_object* v___x_4760_; lean_object* v___x_4761_; lean_object* v___x_4762_; lean_object* v___x_4763_; lean_object* v___x_4764_; lean_object* v___x_4765_; uint16_t v___x_4766_; uint8_t v___x_4767_; lean_object* v___x_4768_; lean_object* v___x_4769_; lean_object* v___x_4770_; lean_object* v___x_4771_; lean_object* v___x_4772_; lean_object* v___x_4773_; lean_object* v___x_4774_; lean_object* v___x_4775_; lean_object* v___x_4776_; lean_object* v___x_4777_; uint8_t v___x_4778_; lean_object* v___x_4779_; lean_object* v___x_4780_; lean_object* v___x_4781_; lean_object* v___x_4782_; lean_object* v___y_4784_; lean_object* v_fileName_4800_; lean_object* v_fileMap_4801_; lean_object* v_currNamespace_4802_; lean_object* v_openDecls_4803_; lean_object* v_initHeartbeats_4804_; lean_object* v_maxHeartbeats_4805_; lean_object* v_quotContext_4806_; lean_object* v_currMacroScope_4807_; lean_object* v_cancelTk_x3f_4808_; lean_object* v_inheritedTraceOptions_4809_; lean_object* v_currRecDepth_4810_; lean_object* v_ref_4811_; uint8_t v_suppressElabErrors_4812_; uint8_t v_checkDeprecated_4813_; uint8_t v_isRecordingDeps_4814_; lean_object* v___x_4833_; lean_object* v___x_4834_; lean_object* v___x_4835_; uint8_t v___y_4837_; lean_object* v_env_4858_; uint8_t v___x_4859_; uint8_t v___x_4860_; 
v_anyFailed_4755_ = 0;
v___x_4756_ = ((lean_object*)(l_Lake_BuiltinLint_instInhabitedExceptionRecord_default___closed__0));
v___x_4757_ = l_Lean_instInhabitedFileMap_default;
v___x_4758_ = l_Lean_Options_empty;
v___x_4759_ = lean_box(0);
v___x_4760_ = lean_box(0);
v___x_4761_ = lean_unsigned_to_nat(0u);
v___x_4762_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__5, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__5_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__5);
v___x_4763_ = l_Lean_firstFrontendMacroScope;
v___x_4764_ = lean_box(0);
v___x_4765_ = lean_box(0);
v___x_4766_ = lean_uint16_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__6, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__6_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__6);
v___x_4767_ = 0;
v___x_4768_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__7, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__7_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__7);
v___x_4769_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__10));
v___x_4770_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__11));
v___x_4771_ = lean_unsigned_to_nat(32u);
v___x_4772_ = lean_mk_empty_array_with_capacity(v___x_4771_);
lean_dec_ref(v___x_4772_);
v___x_4773_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__14, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__14_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__14);
v___x_4774_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__17, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__17_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__17);
v___x_4775_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__6___closed__0));
v___x_4776_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__18, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__18_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__18);
v___x_4777_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__19, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__19_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__19);
v___x_4778_ = 1;
v___x_4779_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__20, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__20_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__20);
v___x_4780_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_4780_, 0, v_env_4730_);
lean_ctor_set(v___x_4780_, 1, v___x_4768_);
lean_ctor_set(v___x_4780_, 2, v___x_4769_);
lean_ctor_set(v___x_4780_, 3, v___x_4770_);
lean_ctor_set(v___x_4780_, 4, v___x_4773_);
lean_ctor_set(v___x_4780_, 5, v___x_4774_);
lean_ctor_set(v___x_4780_, 6, v___x_4776_);
lean_ctor_set(v___x_4780_, 7, v___x_4777_);
lean_ctor_set(v___x_4780_, 8, v___x_4779_);
lean_ctor_set(v___x_4780_, 9, v___x_4775_);
v___x_4781_ = lean_io_get_num_heartbeats();
v___x_4782_ = lean_st_mk_ref(v___x_4780_);
v___x_4833_ = l_Lean_inheritedTraceOptions;
v___x_4834_ = lean_st_ref_get(v___x_4833_);
v___x_4835_ = lean_st_ref_get(v___x_4782_);
v_env_4858_ = lean_ctor_get(v___x_4835_, 0);
lean_inc_ref(v_env_4858_);
lean_dec(v___x_4835_);
v___x_4859_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_4858_);
lean_dec_ref(v_env_4858_);
v___x_4860_ = lean_uint8_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__22, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__22_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__22);
if (v___x_4860_ == 0)
{
if (v___x_4859_ == 0)
{
v___y_4837_ = v___x_4778_;
goto v___jp_4836_;
}
else
{
v_fileName_4800_ = v___x_4756_;
v_fileMap_4801_ = v___x_4757_;
v_currNamespace_4802_ = v___x_4759_;
v_openDecls_4803_ = v___x_4760_;
v_initHeartbeats_4804_ = v___x_4781_;
v_maxHeartbeats_4805_ = v___x_4762_;
v_quotContext_4806_ = v___x_4759_;
v_currMacroScope_4807_ = v___x_4763_;
v_cancelTk_x3f_4808_ = v___x_4764_;
v_inheritedTraceOptions_4809_ = v___x_4834_;
v_currRecDepth_4810_ = v___x_4761_;
v_ref_4811_ = v___x_4765_;
v_suppressElabErrors_4812_ = v_anyFailed_4755_;
v_checkDeprecated_4813_ = v___x_4767_;
v_isRecordingDeps_4814_ = v_anyFailed_4755_;
goto v___jp_4799_;
}
}
else
{
if (v___x_4859_ == 0)
{
v_fileName_4800_ = v___x_4756_;
v_fileMap_4801_ = v___x_4757_;
v_currNamespace_4802_ = v___x_4759_;
v_openDecls_4803_ = v___x_4760_;
v_initHeartbeats_4804_ = v___x_4781_;
v_maxHeartbeats_4805_ = v___x_4762_;
v_quotContext_4806_ = v___x_4759_;
v_currMacroScope_4807_ = v___x_4763_;
v_cancelTk_x3f_4808_ = v___x_4764_;
v_inheritedTraceOptions_4809_ = v___x_4834_;
v_currRecDepth_4810_ = v___x_4761_;
v_ref_4811_ = v___x_4765_;
v_suppressElabErrors_4812_ = v_anyFailed_4755_;
v_checkDeprecated_4813_ = v___x_4767_;
v_isRecordingDeps_4814_ = v_anyFailed_4755_;
goto v___jp_4799_;
}
else
{
v___y_4837_ = v_anyFailed_4755_;
goto v___jp_4836_;
}
}
v___jp_4733_:
{
lean_object* v___x_4735_; lean_object* v___x_4736_; 
v___x_4735_ = lean_mk_io_user_error(v_a_4734_);
v___x_4736_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4736_, 0, v___x_4735_);
return v___x_4736_;
}
v___jp_4737_:
{
if (lean_ptr_tag(v_a_4738_) == 0)
{
lean_object* v_msg_4739_; lean_object* v___x_4740_; lean_object* v___x_4741_; lean_object* v___x_4742_; 
v_msg_4739_ = lean_ctor_get(v_a_4738_, 1);
lean_inc_ref(v_msg_4739_);
lean_dec_ref_known(v_a_4738_, 2);
v___x_4740_ = l_Lean_MessageData_toString(v_msg_4739_);
v___x_4741_ = lean_mk_io_user_error(v___x_4740_);
v___x_4742_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4742_, 0, v___x_4741_);
return v___x_4742_;
}
else
{
lean_object* v_id_4743_; lean_object* v___x_4744_; 
v_id_4743_ = lean_ctor_get(v_a_4738_, 0);
lean_inc(v_id_4743_);
lean_dec_ref_known(v_a_4738_, 2);
v___x_4744_ = l_Lean_InternalExceptionId_getName(v_id_4743_);
if (lean_ptr_tag(v___x_4744_) == 0)
{
lean_object* v_a_4745_; lean_object* v___x_4746_; uint8_t v___x_4747_; lean_object* v___x_4748_; lean_object* v___x_4749_; 
lean_dec(v_id_4743_);
v_a_4745_ = lean_ctor_get(v___x_4744_, 0);
lean_inc(v_a_4745_);
lean_dec_ref_known(v___x_4744_, 1);
v___x_4746_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__0));
v___x_4747_ = 1;
v___x_4748_ = l_Lean_Name_toString(v_a_4745_, v___x_4747_);
v___x_4749_ = lean_string_append(v___x_4746_, v___x_4748_);
lean_dec_ref(v___x_4748_);
v_a_4734_ = v___x_4749_;
goto v___jp_4733_;
}
else
{
lean_object* v___x_4750_; lean_object* v___x_4751_; lean_object* v___x_4752_; lean_object* v___x_4753_; lean_object* v___x_4754_; 
lean_dec_ref_known(v___x_4744_, 1);
v___x_4750_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__1));
v___x_4751_ = l_Nat_reprFast(v_id_4743_);
lean_dec(v_id_4743_);
v___x_4752_ = lean_string_append(v___x_4750_, v___x_4751_);
lean_dec_ref(v___x_4751_);
v___x_4753_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__2));
v___x_4754_ = lean_string_append(v___x_4752_, v___x_4753_);
v_a_4734_ = v___x_4754_;
goto v___jp_4733_;
}
}
}
v___jp_4783_:
{
if (lean_ptr_tag(v___y_4784_) == 0)
{
lean_object* v_a_4785_; lean_object* v___x_4787_; uint8_t v_isShared_4788_; uint8_t v_isSharedCheck_4797_; 
v_a_4785_ = lean_ctor_get(v___y_4784_, 0);
v_isSharedCheck_4797_ = !lean_is_exclusive(v___y_4784_);
if (v_isSharedCheck_4797_ == 0)
{
v___x_4787_ = v___y_4784_;
v_isShared_4788_ = v_isSharedCheck_4797_;
goto v_resetjp_4786_;
}
else
{
lean_inc(v_a_4785_);
lean_dec(v___y_4784_);
v___x_4787_ = lean_box(0);
v_isShared_4788_ = v_isSharedCheck_4797_;
goto v_resetjp_4786_;
}
v_resetjp_4786_:
{
lean_object* v___x_4789_; lean_object* v_fst_4790_; lean_object* v_snd_4791_; lean_object* v___x_4792_; uint8_t v___x_4793_; lean_object* v___x_4795_; 
v___x_4789_ = lean_st_ref_get(v___x_4782_);
lean_dec(v___x_4782_);
lean_dec(v___x_4789_);
v_fst_4790_ = lean_ctor_get(v_a_4785_, 0);
lean_inc(v_fst_4790_);
v_snd_4791_ = lean_ctor_get(v_a_4785_, 1);
lean_inc(v_snd_4791_);
lean_dec(v_a_4785_);
v___x_4792_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4792_, 0, v_fst_4790_);
v___x_4793_ = lean_unbox(v_snd_4791_);
lean_dec(v_snd_4791_);
lean_ctor_set_uint8(v___x_4792_, sizeof(void*)*1, v___x_4793_);
if (v_isShared_4788_ == 0)
{
lean_ctor_set(v___x_4787_, 0, v___x_4792_);
v___x_4795_ = v___x_4787_;
goto v_reusejp_4794_;
}
else
{
lean_object* v_reuseFailAlloc_4796_; 
v_reuseFailAlloc_4796_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4796_, 0, v___x_4792_);
v___x_4795_ = v_reuseFailAlloc_4796_;
goto v_reusejp_4794_;
}
v_reusejp_4794_:
{
return v___x_4795_;
}
}
}
else
{
lean_object* v_a_4798_; 
lean_dec(v___x_4782_);
v_a_4798_ = lean_ctor_get(v___y_4784_, 0);
lean_inc(v_a_4798_);
lean_dec_ref_known(v___y_4784_, 1);
v_a_4738_ = v_a_4798_;
goto v___jp_4737_;
}
}
v___jp_4799_:
{
lean_object* v___x_4815_; lean_object* v___x_4816_; lean_object* v___x_4817_; lean_object* v___x_4818_; 
v___x_4815_ = lean_obj_once(&l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___closed__5, &l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___closed__5_once, _init_l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters___closed__5);
lean_inc(v_cancelTk_x3f_4808_);
lean_inc(v_currMacroScope_4807_);
lean_inc(v_quotContext_4806_);
lean_inc(v_maxHeartbeats_4805_);
lean_inc(v_openDecls_4803_);
lean_inc(v_currNamespace_4802_);
lean_inc_ref(v_fileMap_4801_);
lean_inc_ref(v_fileName_4800_);
v___x_4816_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_4816_, 0, v_fileName_4800_);
lean_ctor_set(v___x_4816_, 1, v_fileMap_4801_);
lean_ctor_set(v___x_4816_, 2, v___x_4758_);
lean_ctor_set(v___x_4816_, 3, v___x_4815_);
lean_ctor_set(v___x_4816_, 4, v_currNamespace_4802_);
lean_ctor_set(v___x_4816_, 5, v_openDecls_4803_);
lean_ctor_set(v___x_4816_, 6, v_initHeartbeats_4804_);
lean_ctor_set(v___x_4816_, 7, v_maxHeartbeats_4805_);
lean_ctor_set(v___x_4816_, 8, v_quotContext_4806_);
lean_ctor_set(v___x_4816_, 9, v_currMacroScope_4807_);
lean_ctor_set(v___x_4816_, 10, v_cancelTk_x3f_4808_);
lean_ctor_set(v___x_4816_, 11, v_inheritedTraceOptions_4809_);
lean_inc(v_ref_4811_);
v___x_4817_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_4817_, 0, v___x_4816_);
lean_ctor_set(v___x_4817_, 1, v_currRecDepth_4810_);
lean_ctor_set(v___x_4817_, 2, v_ref_4811_);
lean_ctor_set_uint16(v___x_4817_, sizeof(void*)*3, v___x_4766_);
lean_ctor_set_uint8(v___x_4817_, sizeof(void*)*3 + 2, v_suppressElabErrors_4812_);
lean_ctor_set_uint8(v___x_4817_, sizeof(void*)*3 + 3, v_checkDeprecated_4813_);
lean_ctor_set_uint8(v___x_4817_, sizeof(void*)*3 + 4, v_isRecordingDeps_4814_);
v___x_4818_ = l_Lean_Linter_CodeQuality_getPackageChecks(v___x_4817_, v___x_4782_);
if (lean_ptr_tag(v___x_4818_) == 0)
{
lean_object* v_a_4819_; lean_object* v___x_4820_; lean_object* v___x_4821_; 
v_a_4819_ = lean_ctor_get(v___x_4818_, 0);
lean_inc(v_a_4819_);
lean_dec_ref_known(v___x_4818_, 1);
v___x_4820_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4820_, 0, v_sp_4729_);
lean_ctor_set(v___x_4820_, 1, v_mod_4731_);
v___x_4821_ = l_Lean_Linter_CodeQuality_runPackageChecks(v_a_4819_, v___x_4820_, v___x_4817_, v___x_4782_);
if (lean_ptr_tag(v___x_4821_) == 0)
{
lean_object* v_a_4822_; lean_object* v_entries_4823_; lean_object* v_errors_4824_; lean_object* v___x_4825_; uint8_t v___x_4826_; 
v_a_4822_ = lean_ctor_get(v___x_4821_, 0);
lean_inc(v_a_4822_);
lean_dec_ref_known(v___x_4821_, 1);
v_entries_4823_ = lean_ctor_get(v_a_4822_, 0);
lean_inc_ref(v_entries_4823_);
v_errors_4824_ = lean_ctor_get(v_a_4822_, 1);
lean_inc_ref(v_errors_4824_);
lean_dec(v_a_4822_);
v___x_4825_ = lean_array_get_size(v_errors_4824_);
v___x_4826_ = lean_nat_dec_eq(v___x_4825_, v___x_4761_);
if (v___x_4826_ == 0)
{
lean_object* v___x_4827_; lean_object* v___x_4828_; 
v___x_4827_ = lean_box(0);
v___x_4828_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks___lam__0(v_errors_4824_, v_entries_4823_, v___x_4827_, v___x_4778_, v___x_4817_, v___x_4782_);
lean_dec_ref_known(v___x_4817_, 3);
lean_dec_ref(v_errors_4824_);
v___y_4784_ = v___x_4828_;
goto v___jp_4783_;
}
else
{
lean_object* v___x_4829_; lean_object* v___x_4830_; 
v___x_4829_ = lean_box(0);
v___x_4830_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks___lam__0(v_errors_4824_, v_entries_4823_, v___x_4829_, v_anyFailed_4755_, v___x_4817_, v___x_4782_);
lean_dec_ref_known(v___x_4817_, 3);
lean_dec_ref(v_errors_4824_);
v___y_4784_ = v___x_4830_;
goto v___jp_4783_;
}
}
else
{
lean_object* v_a_4831_; 
lean_dec_ref_known(v___x_4817_, 3);
lean_dec(v___x_4782_);
v_a_4831_ = lean_ctor_get(v___x_4821_, 0);
lean_inc(v_a_4831_);
lean_dec_ref_known(v___x_4821_, 1);
v_a_4738_ = v_a_4831_;
goto v___jp_4737_;
}
}
else
{
lean_object* v_a_4832_; 
lean_dec_ref_known(v___x_4817_, 3);
lean_dec(v___x_4782_);
lean_dec(v_mod_4731_);
lean_dec(v_sp_4729_);
v_a_4832_ = lean_ctor_get(v___x_4818_, 0);
lean_inc(v_a_4832_);
lean_dec_ref_known(v___x_4818_, 1);
v_a_4738_ = v_a_4832_;
goto v___jp_4737_;
}
}
v___jp_4836_:
{
lean_object* v___x_4838_; lean_object* v_env_4839_; lean_object* v_nextMacroScope_4840_; lean_object* v_ngen_4841_; lean_object* v_auxDeclNGen_4842_; lean_object* v_traceState_4843_; lean_object* v_recordedDeps_4844_; lean_object* v_messages_4845_; lean_object* v_infoState_4846_; lean_object* v_snapshotTasks_4847_; lean_object* v___x_4849_; uint8_t v_isShared_4850_; uint8_t v_isSharedCheck_4856_; 
v___x_4838_ = lean_st_ref_take(v___x_4782_);
v_env_4839_ = lean_ctor_get(v___x_4838_, 0);
v_nextMacroScope_4840_ = lean_ctor_get(v___x_4838_, 1);
v_ngen_4841_ = lean_ctor_get(v___x_4838_, 2);
v_auxDeclNGen_4842_ = lean_ctor_get(v___x_4838_, 3);
v_traceState_4843_ = lean_ctor_get(v___x_4838_, 4);
v_recordedDeps_4844_ = lean_ctor_get(v___x_4838_, 6);
v_messages_4845_ = lean_ctor_get(v___x_4838_, 7);
v_infoState_4846_ = lean_ctor_get(v___x_4838_, 8);
v_snapshotTasks_4847_ = lean_ctor_get(v___x_4838_, 9);
v_isSharedCheck_4856_ = !lean_is_exclusive(v___x_4838_);
if (v_isSharedCheck_4856_ == 0)
{
lean_object* v_unused_4857_; 
v_unused_4857_ = lean_ctor_get(v___x_4838_, 5);
lean_dec(v_unused_4857_);
v___x_4849_ = v___x_4838_;
v_isShared_4850_ = v_isSharedCheck_4856_;
goto v_resetjp_4848_;
}
else
{
lean_inc(v_snapshotTasks_4847_);
lean_inc(v_infoState_4846_);
lean_inc(v_messages_4845_);
lean_inc(v_recordedDeps_4844_);
lean_inc(v_traceState_4843_);
lean_inc(v_auxDeclNGen_4842_);
lean_inc(v_ngen_4841_);
lean_inc(v_nextMacroScope_4840_);
lean_inc(v_env_4839_);
lean_dec(v___x_4838_);
v___x_4849_ = lean_box(0);
v_isShared_4850_ = v_isSharedCheck_4856_;
goto v_resetjp_4848_;
}
v_resetjp_4848_:
{
lean_object* v___x_4851_; lean_object* v___x_4853_; 
v___x_4851_ = l_Lean_Kernel_enableDiag(v_env_4839_, v___y_4837_);
if (v_isShared_4850_ == 0)
{
lean_ctor_set(v___x_4849_, 5, v___x_4774_);
lean_ctor_set(v___x_4849_, 0, v___x_4851_);
v___x_4853_ = v___x_4849_;
goto v_reusejp_4852_;
}
else
{
lean_object* v_reuseFailAlloc_4855_; 
v_reuseFailAlloc_4855_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4855_, 0, v___x_4851_);
lean_ctor_set(v_reuseFailAlloc_4855_, 1, v_nextMacroScope_4840_);
lean_ctor_set(v_reuseFailAlloc_4855_, 2, v_ngen_4841_);
lean_ctor_set(v_reuseFailAlloc_4855_, 3, v_auxDeclNGen_4842_);
lean_ctor_set(v_reuseFailAlloc_4855_, 4, v_traceState_4843_);
lean_ctor_set(v_reuseFailAlloc_4855_, 5, v___x_4774_);
lean_ctor_set(v_reuseFailAlloc_4855_, 6, v_recordedDeps_4844_);
lean_ctor_set(v_reuseFailAlloc_4855_, 7, v_messages_4845_);
lean_ctor_set(v_reuseFailAlloc_4855_, 8, v_infoState_4846_);
lean_ctor_set(v_reuseFailAlloc_4855_, 9, v_snapshotTasks_4847_);
v___x_4853_ = v_reuseFailAlloc_4855_;
goto v_reusejp_4852_;
}
v_reusejp_4852_:
{
lean_object* v___x_4854_; 
v___x_4854_ = lean_st_ref_put(v___x_4782_, v___x_4853_);
v_fileName_4800_ = v___x_4756_;
v_fileMap_4801_ = v___x_4757_;
v_currNamespace_4802_ = v___x_4759_;
v_openDecls_4803_ = v___x_4760_;
v_initHeartbeats_4804_ = v___x_4781_;
v_maxHeartbeats_4805_ = v___x_4762_;
v_quotContext_4806_ = v___x_4759_;
v_currMacroScope_4807_ = v___x_4763_;
v_cancelTk_x3f_4808_ = v___x_4764_;
v_inheritedTraceOptions_4809_ = v___x_4834_;
v_currRecDepth_4810_ = v___x_4761_;
v_ref_4811_ = v___x_4765_;
v_suppressElabErrors_4812_ = v_anyFailed_4755_;
v_checkDeprecated_4813_ = v___x_4767_;
v_isRecordingDeps_4814_ = v_anyFailed_4755_;
goto v___jp_4799_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks___boxed(lean_object* v_sp_4861_, lean_object* v_env_4862_, lean_object* v_mod_4863_, lean_object* v_a_4864_){
_start:
{
lean_object* v_res_4865_; 
v_res_4865_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks(v_sp_4861_, v_env_4862_, v_mod_4863_);
return v_res_4865_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks_spec__1(lean_object* v_as_4866_, size_t v_sz_4867_, size_t v_i_4868_, lean_object* v_b_4869_, lean_object* v___y_4870_, lean_object* v___y_4871_){
_start:
{
lean_object* v___x_4873_; 
v___x_4873_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks_spec__1___redArg(v_as_4866_, v_sz_4867_, v_i_4868_, v_b_4869_, v___y_4870_);
return v___x_4873_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks_spec__1___boxed(lean_object* v_as_4874_, lean_object* v_sz_4875_, lean_object* v_i_4876_, lean_object* v_b_4877_, lean_object* v___y_4878_, lean_object* v___y_4879_, lean_object* v___y_4880_){
_start:
{
size_t v_sz_boxed_4881_; size_t v_i_boxed_4882_; lean_object* v_res_4883_; 
v_sz_boxed_4881_ = lean_unbox_usize(v_sz_4875_);
lean_dec(v_sz_4875_);
v_i_boxed_4882_ = lean_unbox_usize(v_i_4876_);
lean_dec(v_i_4876_);
v_res_4883_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks_spec__1(v_as_4874_, v_sz_boxed_4881_, v_i_boxed_4882_, v_b_4877_, v___y_4878_, v___y_4879_);
lean_dec(v___y_4879_);
lean_dec_ref(v___y_4878_);
lean_dec_ref(v_as_4874_);
return v_res_4883_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_run_unsafe__1(){
_start:
{
lean_object* v___x_4885_; 
v___x_4885_ = lean_enable_initializer_execution();
return v___x_4885_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_run_unsafe__1___boxed(lean_object* v_a_4886_){
_start:
{
lean_object* v_res_4887_; 
v_res_4887_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_run_unsafe__1();
return v_res_4887_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_run_unsafe__4(lean_object* v_region_4888_){
_start:
{
lean_object* v___x_4890_; 
v___x_4890_ = lean_compacted_region_free(v_region_4888_);
return v___x_4890_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_run_unsafe__4___boxed(lean_object* v_region_4891_, lean_object* v_a_4892_){
_start:
{
lean_object* v_res_4893_; 
v_res_4893_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_run_unsafe__4(v_region_4891_);
return v_res_4893_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lake_BuiltinLint_run_spec__0(lean_object* v_o_4897_, lean_object* v_k_4898_, uint8_t v_v_4899_){
_start:
{
lean_object* v_map_4900_; uint8_t v_hasTrace_4901_; lean_object* v___x_4903_; uint8_t v_isShared_4904_; uint8_t v_isSharedCheck_4915_; 
v_map_4900_ = lean_ctor_get(v_o_4897_, 0);
v_hasTrace_4901_ = lean_ctor_get_uint8(v_o_4897_, sizeof(void*)*1);
v_isSharedCheck_4915_ = !lean_is_exclusive(v_o_4897_);
if (v_isSharedCheck_4915_ == 0)
{
v___x_4903_ = v_o_4897_;
v_isShared_4904_ = v_isSharedCheck_4915_;
goto v_resetjp_4902_;
}
else
{
lean_inc(v_map_4900_);
lean_dec(v_o_4897_);
v___x_4903_ = lean_box(0);
v_isShared_4904_ = v_isSharedCheck_4915_;
goto v_resetjp_4902_;
}
v_resetjp_4902_:
{
lean_object* v___x_4905_; lean_object* v___x_4906_; 
v___x_4905_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_4905_, 0, v_v_4899_);
lean_inc(v_k_4898_);
v___x_4906_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_4898_, v___x_4905_, v_map_4900_);
if (v_hasTrace_4901_ == 0)
{
lean_object* v___x_4907_; uint8_t v___x_4908_; lean_object* v___x_4910_; 
v___x_4907_ = ((lean_object*)(l_Lean_Options_set___at___00Lake_BuiltinLint_run_spec__0___closed__1));
v___x_4908_ = l_Lean_Name_isPrefixOf(v___x_4907_, v_k_4898_);
lean_dec(v_k_4898_);
if (v_isShared_4904_ == 0)
{
lean_ctor_set(v___x_4903_, 0, v___x_4906_);
v___x_4910_ = v___x_4903_;
goto v_reusejp_4909_;
}
else
{
lean_object* v_reuseFailAlloc_4911_; 
v_reuseFailAlloc_4911_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_4911_, 0, v___x_4906_);
v___x_4910_ = v_reuseFailAlloc_4911_;
goto v_reusejp_4909_;
}
v_reusejp_4909_:
{
lean_ctor_set_uint8(v___x_4910_, sizeof(void*)*1, v___x_4908_);
return v___x_4910_;
}
}
else
{
lean_object* v___x_4913_; 
lean_dec(v_k_4898_);
if (v_isShared_4904_ == 0)
{
lean_ctor_set(v___x_4903_, 0, v___x_4906_);
v___x_4913_ = v___x_4903_;
goto v_reusejp_4912_;
}
else
{
lean_object* v_reuseFailAlloc_4914_; 
v_reuseFailAlloc_4914_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_4914_, 0, v___x_4906_);
lean_ctor_set_uint8(v_reuseFailAlloc_4914_, sizeof(void*)*1, v_hasTrace_4901_);
v___x_4913_ = v_reuseFailAlloc_4914_;
goto v_reusejp_4912_;
}
v_reusejp_4912_:
{
return v___x_4913_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lake_BuiltinLint_run_spec__0___boxed(lean_object* v_o_4916_, lean_object* v_k_4917_, lean_object* v_v_4918_){
_start:
{
uint8_t v_v_boxed_4919_; lean_object* v_res_4920_; 
v_v_boxed_4919_ = lean_unbox(v_v_4918_);
v_res_4920_ = l_Lean_Options_set___at___00Lake_BuiltinLint_run_spec__0(v_o_4916_, v_k_4917_, v_v_boxed_4919_);
return v_res_4920_;
}
}
LEAN_EXPORT lean_object* l_IO_println___at___00Lake_BuiltinLint_run_spec__4(lean_object* v_s_4921_){
_start:
{
lean_object* v___x_4923_; lean_object* v___x_4924_; uint32_t v___x_4925_; lean_object* v___x_4926_; lean_object* v___x_4927_; 
v___x_4923_ = lean_unsigned_to_nat(80u);
v___x_4924_ = l_Lean_Json_pretty(v_s_4921_, v___x_4923_);
v___x_4925_ = 10;
v___x_4926_ = lean_string_push(v___x_4924_, v___x_4925_);
v___x_4927_ = l_IO_print___at___00IO_println___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__13_spec__23(v___x_4926_);
return v___x_4927_;
}
}
LEAN_EXPORT lean_object* l_IO_println___at___00Lake_BuiltinLint_run_spec__4___boxed(lean_object* v_s_4928_, lean_object* v_a_4929_){
_start:
{
lean_object* v_res_4930_; 
v_res_4930_ = l_IO_println___at___00Lake_BuiltinLint_run_spec__4(v_s_4928_);
return v_res_4930_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_BuiltinLint_run_spec__5(lean_object* v_as_4931_, size_t v_sz_4932_, size_t v_i_4933_, lean_object* v_b_4934_){
_start:
{
uint8_t v___x_4936_; 
v___x_4936_ = lean_usize_dec_lt(v_i_4933_, v_sz_4932_);
if (v___x_4936_ == 0)
{
lean_object* v___x_4937_; 
v___x_4937_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4937_, 0, v_b_4934_);
return v___x_4937_;
}
else
{
lean_object* v___x_4938_; lean_object* v_a_4939_; lean_object* v___x_4940_; lean_object* v___x_4941_; 
v___x_4938_ = lean_box(0);
v_a_4939_ = lean_array_uget_borrowed(v_as_4931_, v_i_4933_);
lean_inc(v_a_4939_);
v___x_4940_ = l_Lean_Linter_CodeQuality_instToJsonEntry_toJson(v_a_4939_);
v___x_4941_ = l_IO_println___at___00Lake_BuiltinLint_run_spec__4(v___x_4940_);
if (lean_ptr_tag(v___x_4941_) == 0)
{
size_t v___x_4942_; size_t v___x_4943_; 
lean_dec_ref_known(v___x_4941_, 1);
v___x_4942_ = ((size_t)1ULL);
v___x_4943_ = lean_usize_add(v_i_4933_, v___x_4942_);
v_i_4933_ = v___x_4943_;
v_b_4934_ = v___x_4938_;
goto _start;
}
else
{
return v___x_4941_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_BuiltinLint_run_spec__5___boxed(lean_object* v_as_4945_, lean_object* v_sz_4946_, lean_object* v_i_4947_, lean_object* v_b_4948_, lean_object* v___y_4949_){
_start:
{
size_t v_sz_boxed_4950_; size_t v_i_boxed_4951_; lean_object* v_res_4952_; 
v_sz_boxed_4950_ = lean_unbox_usize(v_sz_4946_);
lean_dec(v_sz_4946_);
v_i_boxed_4951_ = lean_unbox_usize(v_i_4947_);
lean_dec(v_i_4947_);
v_res_4952_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_BuiltinLint_run_spec__5(v_as_4945_, v_sz_boxed_4950_, v_i_boxed_4951_, v_b_4948_);
lean_dec_ref(v_as_4945_);
return v_res_4952_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_BuiltinLint_run_spec__1(lean_object* v___x_4953_, size_t v_sz_4954_, size_t v_i_4955_, lean_object* v_bs_4956_){
_start:
{
uint8_t v_anyUnlocated_4957_; 
v_anyUnlocated_4957_ = lean_usize_dec_lt(v_i_4955_, v_sz_4954_);
if (v_anyUnlocated_4957_ == 0)
{
return v_bs_4956_;
}
else
{
lean_object* v___x_4958_; uint8_t v_anyFailed_4959_; lean_object* v_xs_4960_; lean_object* v_v_4961_; lean_object* v_bs_x27_4962_; lean_object* v___x_4963_; size_t v___x_4964_; size_t v___x_4965_; lean_object* v___x_4966_; 
v___x_4958_ = lean_unsigned_to_nat(0u);
v_anyFailed_4959_ = lean_nat_dec_eq(v___x_4953_, v___x_4958_);
v_xs_4960_ = lean_ensure_exclusive_array(v_bs_4956_);
v_v_4961_ = lean_array_uget_borrowed(v_xs_4960_, v_i_4955_);
v_bs_x27_4962_ = lean_array_uset_exclusive_no_dec(v_xs_4960_, v_i_4955_, v___x_4958_);
v___x_4963_ = lean_alloc_ctor(0, 1, 3);
lean_ctor_set(v___x_4963_, 0, v_v_4961_);
lean_ctor_set_uint8(v___x_4963_, sizeof(void*)*1, v_anyFailed_4959_);
lean_ctor_set_uint8(v___x_4963_, sizeof(void*)*1 + 1, v_anyUnlocated_4957_);
lean_ctor_set_uint8(v___x_4963_, sizeof(void*)*1 + 2, v_anyFailed_4959_);
v___x_4964_ = ((size_t)1ULL);
v___x_4965_ = lean_usize_add(v_i_4955_, v___x_4964_);
v___x_4966_ = lean_array_uset(v_bs_x27_4962_, v_i_4955_, v___x_4963_);
v_i_4955_ = v___x_4965_;
v_bs_4956_ = v___x_4966_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_BuiltinLint_run_spec__1___boxed(lean_object* v___x_4968_, lean_object* v_sz_4969_, lean_object* v_i_4970_, lean_object* v_bs_4971_){
_start:
{
size_t v_sz_boxed_4972_; size_t v_i_boxed_4973_; lean_object* v_res_4974_; 
v_sz_boxed_4972_ = lean_unbox_usize(v_sz_4969_);
lean_dec(v_sz_4969_);
v_i_boxed_4973_ = lean_unbox_usize(v_i_4970_);
lean_dec(v_i_4970_);
v_res_4974_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_BuiltinLint_run_spec__1(v___x_4968_, v_sz_boxed_4972_, v_i_boxed_4973_, v_bs_4971_);
lean_dec(v___x_4968_);
return v_res_4974_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_BuiltinLint_run_spec__2(lean_object* v_as_4975_, size_t v_i_4976_, size_t v_stop_4977_, lean_object* v_b_4978_){
_start:
{
uint8_t v___x_4979_; 
v___x_4979_ = lean_usize_dec_eq(v_i_4976_, v_stop_4977_);
if (v___x_4979_ == 0)
{
lean_object* v___x_4980_; lean_object* v_fst_4981_; lean_object* v_snd_4982_; uint8_t v___x_4983_; lean_object* v___x_4984_; size_t v___x_4985_; size_t v___x_4986_; 
v___x_4980_ = lean_array_uget_borrowed(v_as_4975_, v_i_4976_);
v_fst_4981_ = lean_ctor_get(v___x_4980_, 0);
v_snd_4982_ = lean_ctor_get(v___x_4980_, 1);
v___x_4983_ = lean_unbox(v_snd_4982_);
lean_inc(v_fst_4981_);
v___x_4984_ = l_Lean_Options_set___at___00Lake_BuiltinLint_run_spec__0(v_b_4978_, v_fst_4981_, v___x_4983_);
v___x_4985_ = ((size_t)1ULL);
v___x_4986_ = lean_usize_add(v_i_4976_, v___x_4985_);
v_i_4976_ = v___x_4986_;
v_b_4978_ = v___x_4984_;
goto _start;
}
else
{
return v_b_4978_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_BuiltinLint_run_spec__2___boxed(lean_object* v_as_4988_, lean_object* v_i_4989_, lean_object* v_stop_4990_, lean_object* v_b_4991_){
_start:
{
size_t v_i_boxed_4992_; size_t v_stop_boxed_4993_; lean_object* v_res_4994_; 
v_i_boxed_4992_ = lean_unbox_usize(v_i_4989_);
lean_dec(v_i_4989_);
v_stop_boxed_4993_ = lean_unbox_usize(v_stop_4990_);
lean_dec(v_stop_4990_);
v_res_4994_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_BuiltinLint_run_spec__2(v_as_4988_, v_i_boxed_4992_, v_stop_boxed_4993_, v_b_4991_);
lean_dec_ref(v_as_4988_);
return v_res_4994_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_BuiltinLint_run_spec__3(lean_object* v___x_5004_, lean_object* v_checkImports_5005_, lean_object* v_args_5006_, lean_object* v___x_5007_, lean_object* v_as_5008_, size_t v_sz_5009_, size_t v_i_5010_, lean_object* v_b_5011_){
_start:
{
lean_object* v_a_5014_; lean_object* v___x_5018_; uint8_t v_anyFailed_5019_; uint8_t v_anyUnlocated_5020_; lean_object* v___x_5021_; lean_object* v_envLinterModule_5022_; uint8_t v___x_5023_; 
v___x_5018_ = lean_unsigned_to_nat(0u);
v_anyFailed_5019_ = lean_nat_dec_eq(v___x_5004_, v___x_5018_);
v_anyUnlocated_5020_ = 1;
v___x_5021_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_BuiltinLint_run_spec__3___closed__3));
v_envLinterModule_5022_ = lean_alloc_ctor(0, 1, 3);
lean_ctor_set(v_envLinterModule_5022_, 0, v___x_5021_);
lean_ctor_set_uint8(v_envLinterModule_5022_, sizeof(void*)*1, v_anyFailed_5019_);
lean_ctor_set_uint8(v_envLinterModule_5022_, sizeof(void*)*1 + 1, v_anyUnlocated_5020_);
lean_ctor_set_uint8(v_envLinterModule_5022_, sizeof(void*)*1 + 2, v_anyFailed_5019_);
v___x_5023_ = lean_usize_dec_lt(v_i_5010_, v_sz_5009_);
if (v___x_5023_ == 0)
{
lean_object* v___x_5024_; 
lean_dec_ref_known(v_envLinterModule_5022_, 1);
lean_dec(v___x_5007_);
v___x_5024_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5024_, 0, v_b_5011_);
return v___x_5024_;
}
else
{
lean_object* v_snd_5025_; lean_object* v_snd_5026_; lean_object* v_snd_5027_; lean_object* v_snd_5028_; lean_object* v_fst_5029_; lean_object* v___x_5031_; uint8_t v_isShared_5032_; uint8_t v_isSharedCheck_5339_; 
v_snd_5025_ = lean_ctor_get(v_b_5011_, 1);
lean_inc(v_snd_5025_);
v_snd_5026_ = lean_ctor_get(v_snd_5025_, 1);
lean_inc(v_snd_5026_);
v_snd_5027_ = lean_ctor_get(v_snd_5026_, 1);
lean_inc(v_snd_5027_);
v_snd_5028_ = lean_ctor_get(v_snd_5027_, 1);
lean_inc(v_snd_5028_);
v_fst_5029_ = lean_ctor_get(v_b_5011_, 0);
v_isSharedCheck_5339_ = !lean_is_exclusive(v_b_5011_);
if (v_isSharedCheck_5339_ == 0)
{
lean_object* v_unused_5340_; 
v_unused_5340_ = lean_ctor_get(v_b_5011_, 1);
lean_dec(v_unused_5340_);
v___x_5031_ = v_b_5011_;
v_isShared_5032_ = v_isSharedCheck_5339_;
goto v_resetjp_5030_;
}
else
{
lean_inc(v_fst_5029_);
lean_dec(v_b_5011_);
v___x_5031_ = lean_box(0);
v_isShared_5032_ = v_isSharedCheck_5339_;
goto v_resetjp_5030_;
}
v_resetjp_5030_:
{
lean_object* v_fst_5033_; lean_object* v___x_5035_; uint8_t v_isShared_5036_; uint8_t v_isSharedCheck_5337_; 
v_fst_5033_ = lean_ctor_get(v_snd_5025_, 0);
v_isSharedCheck_5337_ = !lean_is_exclusive(v_snd_5025_);
if (v_isSharedCheck_5337_ == 0)
{
lean_object* v_unused_5338_; 
v_unused_5338_ = lean_ctor_get(v_snd_5025_, 1);
lean_dec(v_unused_5338_);
v___x_5035_ = v_snd_5025_;
v_isShared_5036_ = v_isSharedCheck_5337_;
goto v_resetjp_5034_;
}
else
{
lean_inc(v_fst_5033_);
lean_dec(v_snd_5025_);
v___x_5035_ = lean_box(0);
v_isShared_5036_ = v_isSharedCheck_5337_;
goto v_resetjp_5034_;
}
v_resetjp_5034_:
{
lean_object* v_fst_5037_; lean_object* v___x_5039_; uint8_t v_isShared_5040_; uint8_t v_isSharedCheck_5335_; 
v_fst_5037_ = lean_ctor_get(v_snd_5026_, 0);
v_isSharedCheck_5335_ = !lean_is_exclusive(v_snd_5026_);
if (v_isSharedCheck_5335_ == 0)
{
lean_object* v_unused_5336_; 
v_unused_5336_ = lean_ctor_get(v_snd_5026_, 1);
lean_dec(v_unused_5336_);
v___x_5039_ = v_snd_5026_;
v_isShared_5040_ = v_isSharedCheck_5335_;
goto v_resetjp_5038_;
}
else
{
lean_inc(v_fst_5037_);
lean_dec(v_snd_5026_);
v___x_5039_ = lean_box(0);
v_isShared_5040_ = v_isSharedCheck_5335_;
goto v_resetjp_5038_;
}
v_resetjp_5038_:
{
lean_object* v_fst_5041_; lean_object* v___x_5043_; uint8_t v_isShared_5044_; uint8_t v_isSharedCheck_5333_; 
v_fst_5041_ = lean_ctor_get(v_snd_5027_, 0);
v_isSharedCheck_5333_ = !lean_is_exclusive(v_snd_5027_);
if (v_isSharedCheck_5333_ == 0)
{
lean_object* v_unused_5334_; 
v_unused_5334_ = lean_ctor_get(v_snd_5027_, 1);
lean_dec(v_unused_5334_);
v___x_5043_ = v_snd_5027_;
v_isShared_5044_ = v_isSharedCheck_5333_;
goto v_resetjp_5042_;
}
else
{
lean_inc(v_fst_5041_);
lean_dec(v_snd_5027_);
v___x_5043_ = lean_box(0);
v_isShared_5044_ = v_isSharedCheck_5333_;
goto v_resetjp_5042_;
}
v_resetjp_5042_:
{
lean_object* v_fst_5045_; lean_object* v_snd_5046_; lean_object* v___x_5048_; uint8_t v_isShared_5049_; uint8_t v_isSharedCheck_5332_; 
v_fst_5045_ = lean_ctor_get(v_snd_5028_, 0);
v_snd_5046_ = lean_ctor_get(v_snd_5028_, 1);
v_isSharedCheck_5332_ = !lean_is_exclusive(v_snd_5028_);
if (v_isSharedCheck_5332_ == 0)
{
v___x_5048_ = v_snd_5028_;
v_isShared_5049_ = v_isSharedCheck_5332_;
goto v_resetjp_5047_;
}
else
{
lean_inc(v_snd_5046_);
lean_inc(v_fst_5045_);
lean_dec(v_snd_5028_);
v___x_5048_ = lean_box(0);
v_isShared_5049_ = v_isSharedCheck_5332_;
goto v_resetjp_5047_;
}
v_resetjp_5047_:
{
lean_object* v_a_5050_; lean_object* v___y_5052_; lean_object* v___y_5053_; uint8_t v_anyFailed_5054_; uint8_t v_anyUnlocated_5055_; lean_object* v_records_5056_; lean_object* v_codeQualityEntries_5057_; lean_object* v___y_5204_; lean_object* v___y_5205_; uint8_t v_anyFailed_5206_; uint8_t v_anyUnlocated_5207_; lean_object* v_records_5208_; lean_object* v_codeQualityEntries_5209_; lean_object* v___y_5227_; lean_object* v___y_5228_; lean_object* v___x_5269_; lean_object* v___x_5270_; 
v_a_5050_ = lean_array_uget_borrowed(v_as_5008_, v_i_5010_);
v___x_5269_ = lean_enable_initializer_execution();
lean_inc(v_a_5050_);
v___x_5270_ = l_Lean_findOLean(v_a_5050_);
if (lean_ptr_tag(v___x_5270_) == 0)
{
lean_object* v_a_5271_; lean_object* v___x_5272_; 
v_a_5271_ = lean_ctor_get(v___x_5270_, 0);
lean_inc(v_a_5271_);
lean_dec_ref_known(v___x_5270_, 1);
v___x_5272_ = l_Lean_readModuleData(v_a_5271_);
lean_dec(v_a_5271_);
if (lean_ptr_tag(v___x_5272_) == 0)
{
lean_object* v_a_5273_; lean_object* v_fst_5274_; lean_object* v_snd_5275_; uint8_t v___x_5276_; uint8_t v___y_5278_; 
v_a_5273_ = lean_ctor_get(v___x_5272_, 0);
lean_inc(v_a_5273_);
lean_dec_ref_known(v___x_5272_, 1);
v_fst_5274_ = lean_ctor_get(v_a_5273_, 0);
lean_inc(v_fst_5274_);
v_snd_5275_ = lean_ctor_get(v_a_5273_, 1);
lean_inc(v_snd_5275_);
lean_dec(v_a_5273_);
v___x_5276_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_getIsModule(v_fst_5274_);
lean_dec(v_fst_5274_);
if (v___x_5276_ == 0)
{
uint8_t v___x_5314_; 
v___x_5314_ = 2;
v___y_5278_ = v___x_5314_;
goto v___jp_5277_;
}
else
{
uint8_t v___x_5315_; 
v___x_5315_ = 1;
v___y_5278_ = v___x_5315_;
goto v___jp_5277_;
}
v___jp_5277_:
{
lean_object* v___x_5279_; 
v___x_5279_ = lean_compacted_region_free(v_snd_5275_);
if (lean_ptr_tag(v___x_5279_) == 0)
{
lean_object* v___x_5280_; lean_object* v___x_5281_; lean_object* v___x_5282_; lean_object* v___x_5283_; lean_object* v___x_5284_; lean_object* v___x_5285_; lean_object* v___x_5286_; uint32_t v___x_5287_; lean_object* v___x_5288_; lean_object* v___x_5289_; lean_object* v___x_5290_; 
lean_dec_ref_known(v___x_5279_, 1);
lean_inc(v_a_5050_);
v___x_5280_ = lean_alloc_ctor(0, 1, 3);
lean_ctor_set(v___x_5280_, 0, v_a_5050_);
lean_ctor_set_uint8(v___x_5280_, sizeof(void*)*1, v_anyFailed_5019_);
lean_ctor_set_uint8(v___x_5280_, sizeof(void*)*1 + 1, v_anyUnlocated_5020_);
lean_ctor_set_uint8(v___x_5280_, sizeof(void*)*1 + 2, v_anyFailed_5019_);
v___x_5281_ = lean_unsigned_to_nat(2u);
v___x_5282_ = lean_mk_empty_array_with_capacity(v___x_5281_);
v___x_5283_ = lean_array_push(v___x_5282_, v___x_5280_);
v___x_5284_ = lean_array_push(v___x_5283_, v_envLinterModule_5022_);
v___x_5285_ = l_Array_append___redArg(v___x_5284_, v_checkImports_5005_);
v___x_5286_ = l_Lean_Options_empty;
v___x_5287_ = 1024;
v___x_5288_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_BuiltinLint_run_spec__3___closed__4));
v___x_5289_ = lean_box(1);
v___x_5290_ = l_Lean_importModules(v___x_5285_, v___x_5286_, v___x_5287_, v___x_5288_, v_anyFailed_5019_, v_anyUnlocated_5020_, v___y_5278_, v___x_5289_, v_anyFailed_5019_);
if (lean_ptr_tag(v___x_5290_) == 0)
{
lean_object* v_a_5291_; lean_object* v_linterOverrides_5292_; lean_object* v___x_5293_; uint8_t v___x_5294_; 
v_a_5291_ = lean_ctor_get(v___x_5290_, 0);
lean_inc(v_a_5291_);
lean_dec_ref_known(v___x_5290_, 1);
v_linterOverrides_5292_ = lean_ctor_get(v_args_5006_, 0);
v___x_5293_ = lean_array_get_size(v_linterOverrides_5292_);
v___x_5294_ = lean_nat_dec_lt(v___x_5018_, v___x_5293_);
if (v___x_5294_ == 0)
{
v___y_5227_ = v_a_5291_;
v___y_5228_ = v___x_5286_;
goto v___jp_5226_;
}
else
{
size_t v___x_5295_; size_t v___x_5296_; lean_object* v___x_5297_; 
v___x_5295_ = ((size_t)0ULL);
v___x_5296_ = lean_usize_of_nat(v___x_5293_);
v___x_5297_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_BuiltinLint_run_spec__2(v_linterOverrides_5292_, v___x_5295_, v___x_5296_, v___x_5286_);
v___y_5227_ = v_a_5291_;
v___y_5228_ = v___x_5297_;
goto v___jp_5226_;
}
}
else
{
lean_object* v_a_5298_; lean_object* v___x_5300_; uint8_t v_isShared_5301_; uint8_t v_isSharedCheck_5305_; 
lean_del_object(v___x_5048_);
lean_dec(v_snd_5046_);
lean_dec(v_fst_5045_);
lean_del_object(v___x_5043_);
lean_dec(v_fst_5041_);
lean_del_object(v___x_5039_);
lean_dec(v_fst_5037_);
lean_del_object(v___x_5035_);
lean_dec(v_fst_5033_);
lean_del_object(v___x_5031_);
lean_dec(v_fst_5029_);
lean_dec(v___x_5007_);
v_a_5298_ = lean_ctor_get(v___x_5290_, 0);
v_isSharedCheck_5305_ = !lean_is_exclusive(v___x_5290_);
if (v_isSharedCheck_5305_ == 0)
{
v___x_5300_ = v___x_5290_;
v_isShared_5301_ = v_isSharedCheck_5305_;
goto v_resetjp_5299_;
}
else
{
lean_inc(v_a_5298_);
lean_dec(v___x_5290_);
v___x_5300_ = lean_box(0);
v_isShared_5301_ = v_isSharedCheck_5305_;
goto v_resetjp_5299_;
}
v_resetjp_5299_:
{
lean_object* v___x_5303_; 
if (v_isShared_5301_ == 0)
{
v___x_5303_ = v___x_5300_;
goto v_reusejp_5302_;
}
else
{
lean_object* v_reuseFailAlloc_5304_; 
v_reuseFailAlloc_5304_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5304_, 0, v_a_5298_);
v___x_5303_ = v_reuseFailAlloc_5304_;
goto v_reusejp_5302_;
}
v_reusejp_5302_:
{
return v___x_5303_;
}
}
}
}
else
{
lean_object* v_a_5306_; lean_object* v___x_5308_; uint8_t v_isShared_5309_; uint8_t v_isSharedCheck_5313_; 
lean_del_object(v___x_5048_);
lean_dec(v_snd_5046_);
lean_dec(v_fst_5045_);
lean_del_object(v___x_5043_);
lean_dec(v_fst_5041_);
lean_del_object(v___x_5039_);
lean_dec(v_fst_5037_);
lean_del_object(v___x_5035_);
lean_dec(v_fst_5033_);
lean_del_object(v___x_5031_);
lean_dec(v_fst_5029_);
lean_dec_ref_known(v_envLinterModule_5022_, 1);
lean_dec(v___x_5007_);
v_a_5306_ = lean_ctor_get(v___x_5279_, 0);
v_isSharedCheck_5313_ = !lean_is_exclusive(v___x_5279_);
if (v_isSharedCheck_5313_ == 0)
{
v___x_5308_ = v___x_5279_;
v_isShared_5309_ = v_isSharedCheck_5313_;
goto v_resetjp_5307_;
}
else
{
lean_inc(v_a_5306_);
lean_dec(v___x_5279_);
v___x_5308_ = lean_box(0);
v_isShared_5309_ = v_isSharedCheck_5313_;
goto v_resetjp_5307_;
}
v_resetjp_5307_:
{
lean_object* v___x_5311_; 
if (v_isShared_5309_ == 0)
{
v___x_5311_ = v___x_5308_;
goto v_reusejp_5310_;
}
else
{
lean_object* v_reuseFailAlloc_5312_; 
v_reuseFailAlloc_5312_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5312_, 0, v_a_5306_);
v___x_5311_ = v_reuseFailAlloc_5312_;
goto v_reusejp_5310_;
}
v_reusejp_5310_:
{
return v___x_5311_;
}
}
}
}
}
else
{
lean_object* v_a_5316_; lean_object* v___x_5318_; uint8_t v_isShared_5319_; uint8_t v_isSharedCheck_5323_; 
lean_del_object(v___x_5048_);
lean_dec(v_snd_5046_);
lean_dec(v_fst_5045_);
lean_del_object(v___x_5043_);
lean_dec(v_fst_5041_);
lean_del_object(v___x_5039_);
lean_dec(v_fst_5037_);
lean_del_object(v___x_5035_);
lean_dec(v_fst_5033_);
lean_del_object(v___x_5031_);
lean_dec(v_fst_5029_);
lean_dec_ref_known(v_envLinterModule_5022_, 1);
lean_dec(v___x_5007_);
v_a_5316_ = lean_ctor_get(v___x_5272_, 0);
v_isSharedCheck_5323_ = !lean_is_exclusive(v___x_5272_);
if (v_isSharedCheck_5323_ == 0)
{
v___x_5318_ = v___x_5272_;
v_isShared_5319_ = v_isSharedCheck_5323_;
goto v_resetjp_5317_;
}
else
{
lean_inc(v_a_5316_);
lean_dec(v___x_5272_);
v___x_5318_ = lean_box(0);
v_isShared_5319_ = v_isSharedCheck_5323_;
goto v_resetjp_5317_;
}
v_resetjp_5317_:
{
lean_object* v___x_5321_; 
if (v_isShared_5319_ == 0)
{
v___x_5321_ = v___x_5318_;
goto v_reusejp_5320_;
}
else
{
lean_object* v_reuseFailAlloc_5322_; 
v_reuseFailAlloc_5322_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5322_, 0, v_a_5316_);
v___x_5321_ = v_reuseFailAlloc_5322_;
goto v_reusejp_5320_;
}
v_reusejp_5320_:
{
return v___x_5321_;
}
}
}
}
else
{
lean_object* v_a_5324_; lean_object* v___x_5326_; uint8_t v_isShared_5327_; uint8_t v_isSharedCheck_5331_; 
lean_del_object(v___x_5048_);
lean_dec(v_snd_5046_);
lean_dec(v_fst_5045_);
lean_del_object(v___x_5043_);
lean_dec(v_fst_5041_);
lean_del_object(v___x_5039_);
lean_dec(v_fst_5037_);
lean_del_object(v___x_5035_);
lean_dec(v_fst_5033_);
lean_del_object(v___x_5031_);
lean_dec(v_fst_5029_);
lean_dec_ref_known(v_envLinterModule_5022_, 1);
lean_dec(v___x_5007_);
v_a_5324_ = lean_ctor_get(v___x_5270_, 0);
v_isSharedCheck_5331_ = !lean_is_exclusive(v___x_5270_);
if (v_isSharedCheck_5331_ == 0)
{
v___x_5326_ = v___x_5270_;
v_isShared_5327_ = v_isSharedCheck_5331_;
goto v_resetjp_5325_;
}
else
{
lean_inc(v_a_5324_);
lean_dec(v___x_5270_);
v___x_5326_ = lean_box(0);
v_isShared_5327_ = v_isSharedCheck_5331_;
goto v_resetjp_5325_;
}
v_resetjp_5325_:
{
lean_object* v___x_5329_; 
if (v_isShared_5327_ == 0)
{
v___x_5329_ = v___x_5326_;
goto v_reusejp_5328_;
}
else
{
lean_object* v_reuseFailAlloc_5330_; 
v_reuseFailAlloc_5330_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5330_, 0, v_a_5324_);
v___x_5329_ = v_reuseFailAlloc_5330_;
goto v_reusejp_5328_;
}
v_reusejp_5328_:
{
return v___x_5329_;
}
}
}
v___jp_5051_:
{
uint8_t v_mode_5058_; uint8_t v___x_5059_; uint8_t v___x_5060_; 
v_mode_5058_ = lean_ctor_get_uint8(v_args_5006_, sizeof(void*)*4 + 1);
v___x_5059_ = 2;
v___x_5060_ = l_Lake_BuiltinLint_instBEqMode_beq(v_mode_5058_, v___x_5059_);
if (v___x_5060_ == 0)
{
lean_object* v___x_5061_; lean_object* v___x_5062_; 
v___x_5061_ = l_Lean_Name_getRoot(v_a_5050_);
lean_inc(v___x_5007_);
v___x_5062_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks(v_args_5006_, v___y_5053_, v___x_5007_, v___y_5052_, v___x_5061_, v_fst_5045_);
lean_dec_ref(v___y_5053_);
if (lean_ptr_tag(v___x_5062_) == 0)
{
lean_object* v_a_5063_; lean_object* v_outcome_5064_; 
v_a_5063_ = lean_ctor_get(v___x_5062_, 0);
lean_inc(v_a_5063_);
lean_dec_ref_known(v___x_5062_, 1);
v_outcome_5064_ = lean_ctor_get(v_a_5063_, 0);
if (lean_ptr_tag(v_outcome_5064_) == 0)
{
uint8_t v_failed_5065_; 
v_failed_5065_ = lean_ctor_get_uint8(v_outcome_5064_, 0);
if (v_failed_5065_ == 0)
{
lean_object* v_checkedModules_5066_; lean_object* v___x_5068_; 
v_checkedModules_5066_ = lean_ctor_get(v_a_5063_, 1);
lean_inc(v_checkedModules_5066_);
lean_dec(v_a_5063_);
if (v_isShared_5049_ == 0)
{
lean_ctor_set(v___x_5048_, 0, v_checkedModules_5066_);
v___x_5068_ = v___x_5048_;
goto v_reusejp_5067_;
}
else
{
lean_object* v_reuseFailAlloc_5083_; 
v_reuseFailAlloc_5083_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5083_, 0, v_checkedModules_5066_);
lean_ctor_set(v_reuseFailAlloc_5083_, 1, v_snd_5046_);
v___x_5068_ = v_reuseFailAlloc_5083_;
goto v_reusejp_5067_;
}
v_reusejp_5067_:
{
lean_object* v___x_5070_; 
if (v_isShared_5044_ == 0)
{
lean_ctor_set(v___x_5043_, 1, v___x_5068_);
lean_ctor_set(v___x_5043_, 0, v_codeQualityEntries_5057_);
v___x_5070_ = v___x_5043_;
goto v_reusejp_5069_;
}
else
{
lean_object* v_reuseFailAlloc_5082_; 
v_reuseFailAlloc_5082_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5082_, 0, v_codeQualityEntries_5057_);
lean_ctor_set(v_reuseFailAlloc_5082_, 1, v___x_5068_);
v___x_5070_ = v_reuseFailAlloc_5082_;
goto v_reusejp_5069_;
}
v_reusejp_5069_:
{
lean_object* v___x_5072_; 
if (v_isShared_5040_ == 0)
{
lean_ctor_set(v___x_5039_, 1, v___x_5070_);
lean_ctor_set(v___x_5039_, 0, v_records_5056_);
v___x_5072_ = v___x_5039_;
goto v_reusejp_5071_;
}
else
{
lean_object* v_reuseFailAlloc_5081_; 
v_reuseFailAlloc_5081_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5081_, 0, v_records_5056_);
lean_ctor_set(v_reuseFailAlloc_5081_, 1, v___x_5070_);
v___x_5072_ = v_reuseFailAlloc_5081_;
goto v_reusejp_5071_;
}
v_reusejp_5071_:
{
lean_object* v___x_5073_; lean_object* v___x_5075_; 
v___x_5073_ = lean_box(v_anyUnlocated_5055_);
if (v_isShared_5036_ == 0)
{
lean_ctor_set(v___x_5035_, 1, v___x_5072_);
lean_ctor_set(v___x_5035_, 0, v___x_5073_);
v___x_5075_ = v___x_5035_;
goto v_reusejp_5074_;
}
else
{
lean_object* v_reuseFailAlloc_5080_; 
v_reuseFailAlloc_5080_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5080_, 0, v___x_5073_);
lean_ctor_set(v_reuseFailAlloc_5080_, 1, v___x_5072_);
v___x_5075_ = v_reuseFailAlloc_5080_;
goto v_reusejp_5074_;
}
v_reusejp_5074_:
{
lean_object* v___x_5076_; lean_object* v___x_5078_; 
v___x_5076_ = lean_box(v_anyFailed_5054_);
if (v_isShared_5032_ == 0)
{
lean_ctor_set(v___x_5031_, 1, v___x_5075_);
lean_ctor_set(v___x_5031_, 0, v___x_5076_);
v___x_5078_ = v___x_5031_;
goto v_reusejp_5077_;
}
else
{
lean_object* v_reuseFailAlloc_5079_; 
v_reuseFailAlloc_5079_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5079_, 0, v___x_5076_);
lean_ctor_set(v_reuseFailAlloc_5079_, 1, v___x_5075_);
v___x_5078_ = v_reuseFailAlloc_5079_;
goto v_reusejp_5077_;
}
v_reusejp_5077_:
{
v_a_5014_ = v___x_5078_;
goto v___jp_5013_;
}
}
}
}
}
}
else
{
lean_object* v_checkedModules_5084_; lean_object* v___x_5086_; 
v_checkedModules_5084_ = lean_ctor_get(v_a_5063_, 1);
lean_inc(v_checkedModules_5084_);
lean_dec(v_a_5063_);
if (v_isShared_5049_ == 0)
{
lean_ctor_set(v___x_5048_, 0, v_checkedModules_5084_);
v___x_5086_ = v___x_5048_;
goto v_reusejp_5085_;
}
else
{
lean_object* v_reuseFailAlloc_5101_; 
v_reuseFailAlloc_5101_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5101_, 0, v_checkedModules_5084_);
lean_ctor_set(v_reuseFailAlloc_5101_, 1, v_snd_5046_);
v___x_5086_ = v_reuseFailAlloc_5101_;
goto v_reusejp_5085_;
}
v_reusejp_5085_:
{
lean_object* v___x_5088_; 
if (v_isShared_5044_ == 0)
{
lean_ctor_set(v___x_5043_, 1, v___x_5086_);
lean_ctor_set(v___x_5043_, 0, v_codeQualityEntries_5057_);
v___x_5088_ = v___x_5043_;
goto v_reusejp_5087_;
}
else
{
lean_object* v_reuseFailAlloc_5100_; 
v_reuseFailAlloc_5100_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5100_, 0, v_codeQualityEntries_5057_);
lean_ctor_set(v_reuseFailAlloc_5100_, 1, v___x_5086_);
v___x_5088_ = v_reuseFailAlloc_5100_;
goto v_reusejp_5087_;
}
v_reusejp_5087_:
{
lean_object* v___x_5090_; 
if (v_isShared_5040_ == 0)
{
lean_ctor_set(v___x_5039_, 1, v___x_5088_);
lean_ctor_set(v___x_5039_, 0, v_records_5056_);
v___x_5090_ = v___x_5039_;
goto v_reusejp_5089_;
}
else
{
lean_object* v_reuseFailAlloc_5099_; 
v_reuseFailAlloc_5099_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5099_, 0, v_records_5056_);
lean_ctor_set(v_reuseFailAlloc_5099_, 1, v___x_5088_);
v___x_5090_ = v_reuseFailAlloc_5099_;
goto v_reusejp_5089_;
}
v_reusejp_5089_:
{
lean_object* v___x_5091_; lean_object* v___x_5093_; 
v___x_5091_ = lean_box(v_anyUnlocated_5055_);
if (v_isShared_5036_ == 0)
{
lean_ctor_set(v___x_5035_, 1, v___x_5090_);
lean_ctor_set(v___x_5035_, 0, v___x_5091_);
v___x_5093_ = v___x_5035_;
goto v_reusejp_5092_;
}
else
{
lean_object* v_reuseFailAlloc_5098_; 
v_reuseFailAlloc_5098_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5098_, 0, v___x_5091_);
lean_ctor_set(v_reuseFailAlloc_5098_, 1, v___x_5090_);
v___x_5093_ = v_reuseFailAlloc_5098_;
goto v_reusejp_5092_;
}
v_reusejp_5092_:
{
lean_object* v___x_5094_; lean_object* v___x_5096_; 
v___x_5094_ = lean_box(v_anyUnlocated_5020_);
if (v_isShared_5032_ == 0)
{
lean_ctor_set(v___x_5031_, 1, v___x_5093_);
lean_ctor_set(v___x_5031_, 0, v___x_5094_);
v___x_5096_ = v___x_5031_;
goto v_reusejp_5095_;
}
else
{
lean_object* v_reuseFailAlloc_5097_; 
v_reuseFailAlloc_5097_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5097_, 0, v___x_5094_);
lean_ctor_set(v_reuseFailAlloc_5097_, 1, v___x_5093_);
v___x_5096_ = v_reuseFailAlloc_5097_;
goto v_reusejp_5095_;
}
v_reusejp_5095_:
{
v_a_5014_ = v___x_5096_;
goto v___jp_5013_;
}
}
}
}
}
}
}
else
{
lean_object* v_checkedModules_5102_; lean_object* v_records_5103_; uint8_t v_unlocated_5104_; lean_object* v___x_5105_; 
lean_inc_ref(v_outcome_5064_);
v_checkedModules_5102_ = lean_ctor_get(v_a_5063_, 1);
lean_inc(v_checkedModules_5102_);
lean_dec(v_a_5063_);
v_records_5103_ = lean_ctor_get(v_outcome_5064_, 0);
lean_inc_ref(v_records_5103_);
v_unlocated_5104_ = lean_ctor_get_uint8(v_outcome_5064_, sizeof(void*)*1);
lean_dec_ref_known(v_outcome_5064_, 1);
v___x_5105_ = l_Array_append___redArg(v_records_5056_, v_records_5103_);
lean_dec_ref(v_records_5103_);
if (v_unlocated_5104_ == 0)
{
lean_object* v___x_5107_; 
if (v_isShared_5049_ == 0)
{
lean_ctor_set(v___x_5048_, 0, v_checkedModules_5102_);
v___x_5107_ = v___x_5048_;
goto v_reusejp_5106_;
}
else
{
lean_object* v_reuseFailAlloc_5122_; 
v_reuseFailAlloc_5122_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5122_, 0, v_checkedModules_5102_);
lean_ctor_set(v_reuseFailAlloc_5122_, 1, v_snd_5046_);
v___x_5107_ = v_reuseFailAlloc_5122_;
goto v_reusejp_5106_;
}
v_reusejp_5106_:
{
lean_object* v___x_5109_; 
if (v_isShared_5044_ == 0)
{
lean_ctor_set(v___x_5043_, 1, v___x_5107_);
lean_ctor_set(v___x_5043_, 0, v_codeQualityEntries_5057_);
v___x_5109_ = v___x_5043_;
goto v_reusejp_5108_;
}
else
{
lean_object* v_reuseFailAlloc_5121_; 
v_reuseFailAlloc_5121_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5121_, 0, v_codeQualityEntries_5057_);
lean_ctor_set(v_reuseFailAlloc_5121_, 1, v___x_5107_);
v___x_5109_ = v_reuseFailAlloc_5121_;
goto v_reusejp_5108_;
}
v_reusejp_5108_:
{
lean_object* v___x_5111_; 
if (v_isShared_5040_ == 0)
{
lean_ctor_set(v___x_5039_, 1, v___x_5109_);
lean_ctor_set(v___x_5039_, 0, v___x_5105_);
v___x_5111_ = v___x_5039_;
goto v_reusejp_5110_;
}
else
{
lean_object* v_reuseFailAlloc_5120_; 
v_reuseFailAlloc_5120_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5120_, 0, v___x_5105_);
lean_ctor_set(v_reuseFailAlloc_5120_, 1, v___x_5109_);
v___x_5111_ = v_reuseFailAlloc_5120_;
goto v_reusejp_5110_;
}
v_reusejp_5110_:
{
lean_object* v___x_5112_; lean_object* v___x_5114_; 
v___x_5112_ = lean_box(v_anyUnlocated_5055_);
if (v_isShared_5036_ == 0)
{
lean_ctor_set(v___x_5035_, 1, v___x_5111_);
lean_ctor_set(v___x_5035_, 0, v___x_5112_);
v___x_5114_ = v___x_5035_;
goto v_reusejp_5113_;
}
else
{
lean_object* v_reuseFailAlloc_5119_; 
v_reuseFailAlloc_5119_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5119_, 0, v___x_5112_);
lean_ctor_set(v_reuseFailAlloc_5119_, 1, v___x_5111_);
v___x_5114_ = v_reuseFailAlloc_5119_;
goto v_reusejp_5113_;
}
v_reusejp_5113_:
{
lean_object* v___x_5115_; lean_object* v___x_5117_; 
v___x_5115_ = lean_box(v_anyFailed_5054_);
if (v_isShared_5032_ == 0)
{
lean_ctor_set(v___x_5031_, 1, v___x_5114_);
lean_ctor_set(v___x_5031_, 0, v___x_5115_);
v___x_5117_ = v___x_5031_;
goto v_reusejp_5116_;
}
else
{
lean_object* v_reuseFailAlloc_5118_; 
v_reuseFailAlloc_5118_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5118_, 0, v___x_5115_);
lean_ctor_set(v_reuseFailAlloc_5118_, 1, v___x_5114_);
v___x_5117_ = v_reuseFailAlloc_5118_;
goto v_reusejp_5116_;
}
v_reusejp_5116_:
{
v_a_5014_ = v___x_5117_;
goto v___jp_5013_;
}
}
}
}
}
}
else
{
lean_object* v___x_5124_; 
if (v_isShared_5049_ == 0)
{
lean_ctor_set(v___x_5048_, 0, v_checkedModules_5102_);
v___x_5124_ = v___x_5048_;
goto v_reusejp_5123_;
}
else
{
lean_object* v_reuseFailAlloc_5139_; 
v_reuseFailAlloc_5139_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5139_, 0, v_checkedModules_5102_);
lean_ctor_set(v_reuseFailAlloc_5139_, 1, v_snd_5046_);
v___x_5124_ = v_reuseFailAlloc_5139_;
goto v_reusejp_5123_;
}
v_reusejp_5123_:
{
lean_object* v___x_5126_; 
if (v_isShared_5044_ == 0)
{
lean_ctor_set(v___x_5043_, 1, v___x_5124_);
lean_ctor_set(v___x_5043_, 0, v_codeQualityEntries_5057_);
v___x_5126_ = v___x_5043_;
goto v_reusejp_5125_;
}
else
{
lean_object* v_reuseFailAlloc_5138_; 
v_reuseFailAlloc_5138_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5138_, 0, v_codeQualityEntries_5057_);
lean_ctor_set(v_reuseFailAlloc_5138_, 1, v___x_5124_);
v___x_5126_ = v_reuseFailAlloc_5138_;
goto v_reusejp_5125_;
}
v_reusejp_5125_:
{
lean_object* v___x_5128_; 
if (v_isShared_5040_ == 0)
{
lean_ctor_set(v___x_5039_, 1, v___x_5126_);
lean_ctor_set(v___x_5039_, 0, v___x_5105_);
v___x_5128_ = v___x_5039_;
goto v_reusejp_5127_;
}
else
{
lean_object* v_reuseFailAlloc_5137_; 
v_reuseFailAlloc_5137_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5137_, 0, v___x_5105_);
lean_ctor_set(v_reuseFailAlloc_5137_, 1, v___x_5126_);
v___x_5128_ = v_reuseFailAlloc_5137_;
goto v_reusejp_5127_;
}
v_reusejp_5127_:
{
lean_object* v___x_5129_; lean_object* v___x_5131_; 
v___x_5129_ = lean_box(v_anyUnlocated_5020_);
if (v_isShared_5036_ == 0)
{
lean_ctor_set(v___x_5035_, 1, v___x_5128_);
lean_ctor_set(v___x_5035_, 0, v___x_5129_);
v___x_5131_ = v___x_5035_;
goto v_reusejp_5130_;
}
else
{
lean_object* v_reuseFailAlloc_5136_; 
v_reuseFailAlloc_5136_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5136_, 0, v___x_5129_);
lean_ctor_set(v_reuseFailAlloc_5136_, 1, v___x_5128_);
v___x_5131_ = v_reuseFailAlloc_5136_;
goto v_reusejp_5130_;
}
v_reusejp_5130_:
{
lean_object* v___x_5132_; lean_object* v___x_5134_; 
v___x_5132_ = lean_box(v_anyFailed_5054_);
if (v_isShared_5032_ == 0)
{
lean_ctor_set(v___x_5031_, 1, v___x_5131_);
lean_ctor_set(v___x_5031_, 0, v___x_5132_);
v___x_5134_ = v___x_5031_;
goto v_reusejp_5133_;
}
else
{
lean_object* v_reuseFailAlloc_5135_; 
v_reuseFailAlloc_5135_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5135_, 0, v___x_5132_);
lean_ctor_set(v_reuseFailAlloc_5135_, 1, v___x_5131_);
v___x_5134_ = v_reuseFailAlloc_5135_;
goto v_reusejp_5133_;
}
v_reusejp_5133_:
{
v_a_5014_ = v___x_5134_;
goto v___jp_5013_;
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
lean_object* v_a_5140_; lean_object* v___x_5142_; uint8_t v_isShared_5143_; uint8_t v_isSharedCheck_5147_; 
lean_dec_ref(v_codeQualityEntries_5057_);
lean_dec_ref(v_records_5056_);
lean_del_object(v___x_5048_);
lean_dec(v_snd_5046_);
lean_del_object(v___x_5043_);
lean_del_object(v___x_5039_);
lean_del_object(v___x_5035_);
lean_del_object(v___x_5031_);
lean_dec(v___x_5007_);
v_a_5140_ = lean_ctor_get(v___x_5062_, 0);
v_isSharedCheck_5147_ = !lean_is_exclusive(v___x_5062_);
if (v_isSharedCheck_5147_ == 0)
{
v___x_5142_ = v___x_5062_;
v_isShared_5143_ = v_isSharedCheck_5147_;
goto v_resetjp_5141_;
}
else
{
lean_inc(v_a_5140_);
lean_dec(v___x_5062_);
v___x_5142_ = lean_box(0);
v_isShared_5143_ = v_isSharedCheck_5147_;
goto v_resetjp_5141_;
}
v_resetjp_5141_:
{
lean_object* v___x_5145_; 
if (v_isShared_5143_ == 0)
{
v___x_5145_ = v___x_5142_;
goto v_reusejp_5144_;
}
else
{
lean_object* v_reuseFailAlloc_5146_; 
v_reuseFailAlloc_5146_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5146_, 0, v_a_5140_);
v___x_5145_ = v_reuseFailAlloc_5146_;
goto v_reusejp_5144_;
}
v_reusejp_5144_:
{
return v___x_5145_;
}
}
}
}
else
{
lean_object* v___x_5148_; lean_object* v_fst_5149_; lean_object* v_snd_5150_; lean_object* v___x_5152_; uint8_t v_isShared_5153_; uint8_t v_isSharedCheck_5202_; 
lean_del_object(v___x_5031_);
v___x_5148_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_collectRecordedCodeQuality(v_args_5006_, v___y_5053_, v___y_5052_, v_a_5050_, v_snd_5046_);
lean_dec_ref(v___y_5053_);
v_fst_5149_ = lean_ctor_get(v___x_5148_, 0);
v_snd_5150_ = lean_ctor_get(v___x_5148_, 1);
v_isSharedCheck_5202_ = !lean_is_exclusive(v___x_5148_);
if (v_isSharedCheck_5202_ == 0)
{
v___x_5152_ = v___x_5148_;
v_isShared_5153_ = v_isSharedCheck_5202_;
goto v_resetjp_5151_;
}
else
{
lean_inc(v_snd_5150_);
lean_inc(v_fst_5149_);
lean_dec(v___x_5148_);
v___x_5152_ = lean_box(0);
v_isShared_5153_ = v_isSharedCheck_5202_;
goto v_resetjp_5151_;
}
v_resetjp_5151_:
{
lean_object* v___x_5154_; lean_object* v___x_5155_; 
v___x_5154_ = l_Array_append___redArg(v_codeQualityEntries_5057_, v_fst_5149_);
lean_dec(v_fst_5149_);
lean_inc(v_a_5050_);
lean_inc(v___x_5007_);
v___x_5155_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runPackageCodeQualityChecks(v___x_5007_, v___y_5052_, v_a_5050_);
if (lean_ptr_tag(v___x_5155_) == 0)
{
lean_object* v_a_5156_; lean_object* v_entries_5157_; uint8_t v_failed_5158_; lean_object* v___x_5159_; 
v_a_5156_ = lean_ctor_get(v___x_5155_, 0);
lean_inc(v_a_5156_);
lean_dec_ref_known(v___x_5155_, 1);
v_entries_5157_ = lean_ctor_get(v_a_5156_, 0);
lean_inc_ref(v_entries_5157_);
v_failed_5158_ = lean_ctor_get_uint8(v_a_5156_, sizeof(void*)*1);
lean_dec(v_a_5156_);
v___x_5159_ = l_Array_append___redArg(v___x_5154_, v_entries_5157_);
lean_dec_ref(v_entries_5157_);
if (v_failed_5158_ == 0)
{
lean_object* v___x_5161_; 
if (v_isShared_5153_ == 0)
{
lean_ctor_set(v___x_5152_, 0, v_fst_5045_);
v___x_5161_ = v___x_5152_;
goto v_reusejp_5160_;
}
else
{
lean_object* v_reuseFailAlloc_5176_; 
v_reuseFailAlloc_5176_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5176_, 0, v_fst_5045_);
lean_ctor_set(v_reuseFailAlloc_5176_, 1, v_snd_5150_);
v___x_5161_ = v_reuseFailAlloc_5176_;
goto v_reusejp_5160_;
}
v_reusejp_5160_:
{
lean_object* v___x_5163_; 
if (v_isShared_5049_ == 0)
{
lean_ctor_set(v___x_5048_, 1, v___x_5161_);
lean_ctor_set(v___x_5048_, 0, v___x_5159_);
v___x_5163_ = v___x_5048_;
goto v_reusejp_5162_;
}
else
{
lean_object* v_reuseFailAlloc_5175_; 
v_reuseFailAlloc_5175_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5175_, 0, v___x_5159_);
lean_ctor_set(v_reuseFailAlloc_5175_, 1, v___x_5161_);
v___x_5163_ = v_reuseFailAlloc_5175_;
goto v_reusejp_5162_;
}
v_reusejp_5162_:
{
lean_object* v___x_5165_; 
if (v_isShared_5044_ == 0)
{
lean_ctor_set(v___x_5043_, 1, v___x_5163_);
lean_ctor_set(v___x_5043_, 0, v_records_5056_);
v___x_5165_ = v___x_5043_;
goto v_reusejp_5164_;
}
else
{
lean_object* v_reuseFailAlloc_5174_; 
v_reuseFailAlloc_5174_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5174_, 0, v_records_5056_);
lean_ctor_set(v_reuseFailAlloc_5174_, 1, v___x_5163_);
v___x_5165_ = v_reuseFailAlloc_5174_;
goto v_reusejp_5164_;
}
v_reusejp_5164_:
{
lean_object* v___x_5166_; lean_object* v___x_5168_; 
v___x_5166_ = lean_box(v_anyUnlocated_5055_);
if (v_isShared_5040_ == 0)
{
lean_ctor_set(v___x_5039_, 1, v___x_5165_);
lean_ctor_set(v___x_5039_, 0, v___x_5166_);
v___x_5168_ = v___x_5039_;
goto v_reusejp_5167_;
}
else
{
lean_object* v_reuseFailAlloc_5173_; 
v_reuseFailAlloc_5173_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5173_, 0, v___x_5166_);
lean_ctor_set(v_reuseFailAlloc_5173_, 1, v___x_5165_);
v___x_5168_ = v_reuseFailAlloc_5173_;
goto v_reusejp_5167_;
}
v_reusejp_5167_:
{
lean_object* v___x_5169_; lean_object* v___x_5171_; 
v___x_5169_ = lean_box(v_anyFailed_5054_);
if (v_isShared_5036_ == 0)
{
lean_ctor_set(v___x_5035_, 1, v___x_5168_);
lean_ctor_set(v___x_5035_, 0, v___x_5169_);
v___x_5171_ = v___x_5035_;
goto v_reusejp_5170_;
}
else
{
lean_object* v_reuseFailAlloc_5172_; 
v_reuseFailAlloc_5172_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5172_, 0, v___x_5169_);
lean_ctor_set(v_reuseFailAlloc_5172_, 1, v___x_5168_);
v___x_5171_ = v_reuseFailAlloc_5172_;
goto v_reusejp_5170_;
}
v_reusejp_5170_:
{
v_a_5014_ = v___x_5171_;
goto v___jp_5013_;
}
}
}
}
}
}
else
{
lean_object* v___x_5178_; 
if (v_isShared_5153_ == 0)
{
lean_ctor_set(v___x_5152_, 0, v_fst_5045_);
v___x_5178_ = v___x_5152_;
goto v_reusejp_5177_;
}
else
{
lean_object* v_reuseFailAlloc_5193_; 
v_reuseFailAlloc_5193_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5193_, 0, v_fst_5045_);
lean_ctor_set(v_reuseFailAlloc_5193_, 1, v_snd_5150_);
v___x_5178_ = v_reuseFailAlloc_5193_;
goto v_reusejp_5177_;
}
v_reusejp_5177_:
{
lean_object* v___x_5180_; 
if (v_isShared_5049_ == 0)
{
lean_ctor_set(v___x_5048_, 1, v___x_5178_);
lean_ctor_set(v___x_5048_, 0, v___x_5159_);
v___x_5180_ = v___x_5048_;
goto v_reusejp_5179_;
}
else
{
lean_object* v_reuseFailAlloc_5192_; 
v_reuseFailAlloc_5192_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5192_, 0, v___x_5159_);
lean_ctor_set(v_reuseFailAlloc_5192_, 1, v___x_5178_);
v___x_5180_ = v_reuseFailAlloc_5192_;
goto v_reusejp_5179_;
}
v_reusejp_5179_:
{
lean_object* v___x_5182_; 
if (v_isShared_5044_ == 0)
{
lean_ctor_set(v___x_5043_, 1, v___x_5180_);
lean_ctor_set(v___x_5043_, 0, v_records_5056_);
v___x_5182_ = v___x_5043_;
goto v_reusejp_5181_;
}
else
{
lean_object* v_reuseFailAlloc_5191_; 
v_reuseFailAlloc_5191_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5191_, 0, v_records_5056_);
lean_ctor_set(v_reuseFailAlloc_5191_, 1, v___x_5180_);
v___x_5182_ = v_reuseFailAlloc_5191_;
goto v_reusejp_5181_;
}
v_reusejp_5181_:
{
lean_object* v___x_5183_; lean_object* v___x_5185_; 
v___x_5183_ = lean_box(v_anyUnlocated_5055_);
if (v_isShared_5040_ == 0)
{
lean_ctor_set(v___x_5039_, 1, v___x_5182_);
lean_ctor_set(v___x_5039_, 0, v___x_5183_);
v___x_5185_ = v___x_5039_;
goto v_reusejp_5184_;
}
else
{
lean_object* v_reuseFailAlloc_5190_; 
v_reuseFailAlloc_5190_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5190_, 0, v___x_5183_);
lean_ctor_set(v_reuseFailAlloc_5190_, 1, v___x_5182_);
v___x_5185_ = v_reuseFailAlloc_5190_;
goto v_reusejp_5184_;
}
v_reusejp_5184_:
{
lean_object* v___x_5186_; lean_object* v___x_5188_; 
v___x_5186_ = lean_box(v_anyUnlocated_5020_);
if (v_isShared_5036_ == 0)
{
lean_ctor_set(v___x_5035_, 1, v___x_5185_);
lean_ctor_set(v___x_5035_, 0, v___x_5186_);
v___x_5188_ = v___x_5035_;
goto v_reusejp_5187_;
}
else
{
lean_object* v_reuseFailAlloc_5189_; 
v_reuseFailAlloc_5189_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5189_, 0, v___x_5186_);
lean_ctor_set(v_reuseFailAlloc_5189_, 1, v___x_5185_);
v___x_5188_ = v_reuseFailAlloc_5189_;
goto v_reusejp_5187_;
}
v_reusejp_5187_:
{
v_a_5014_ = v___x_5188_;
goto v___jp_5013_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_5194_; lean_object* v___x_5196_; uint8_t v_isShared_5197_; uint8_t v_isSharedCheck_5201_; 
lean_dec_ref(v___x_5154_);
lean_del_object(v___x_5152_);
lean_dec(v_snd_5150_);
lean_dec_ref(v_records_5056_);
lean_del_object(v___x_5048_);
lean_dec(v_fst_5045_);
lean_del_object(v___x_5043_);
lean_del_object(v___x_5039_);
lean_del_object(v___x_5035_);
lean_dec(v___x_5007_);
v_a_5194_ = lean_ctor_get(v___x_5155_, 0);
v_isSharedCheck_5201_ = !lean_is_exclusive(v___x_5155_);
if (v_isSharedCheck_5201_ == 0)
{
v___x_5196_ = v___x_5155_;
v_isShared_5197_ = v_isSharedCheck_5201_;
goto v_resetjp_5195_;
}
else
{
lean_inc(v_a_5194_);
lean_dec(v___x_5155_);
v___x_5196_ = lean_box(0);
v_isShared_5197_ = v_isSharedCheck_5201_;
goto v_resetjp_5195_;
}
v_resetjp_5195_:
{
lean_object* v___x_5199_; 
if (v_isShared_5197_ == 0)
{
v___x_5199_ = v___x_5196_;
goto v_reusejp_5198_;
}
else
{
lean_object* v_reuseFailAlloc_5200_; 
v_reuseFailAlloc_5200_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5200_, 0, v_a_5194_);
v___x_5199_ = v_reuseFailAlloc_5200_;
goto v_reusejp_5198_;
}
v_reusejp_5198_:
{
return v___x_5199_;
}
}
}
}
}
}
v___jp_5203_:
{
lean_object* v___x_5210_; 
lean_inc(v_a_5050_);
lean_inc_ref(v___y_5204_);
lean_inc(v___x_5007_);
lean_inc_ref(v___y_5205_);
v___x_5210_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runEnvironmentLinters(v_args_5006_, v___y_5205_, v___x_5007_, v___y_5204_, v_a_5050_);
if (lean_ptr_tag(v___x_5210_) == 0)
{
lean_object* v_a_5211_; 
v_a_5211_ = lean_ctor_get(v___x_5210_, 0);
lean_inc(v_a_5211_);
lean_dec_ref_known(v___x_5210_, 1);
switch(lean_obj_tag(v_a_5211_))
{
case 0:
{
uint8_t v_failed_5212_; 
v_failed_5212_ = lean_ctor_get_uint8(v_a_5211_, 0);
lean_dec_ref_known(v_a_5211_, 0);
if (v_failed_5212_ == 0)
{
v___y_5052_ = v___y_5204_;
v___y_5053_ = v___y_5205_;
v_anyFailed_5054_ = v_anyFailed_5206_;
v_anyUnlocated_5055_ = v_anyUnlocated_5207_;
v_records_5056_ = v_records_5208_;
v_codeQualityEntries_5057_ = v_codeQualityEntries_5209_;
goto v___jp_5051_;
}
else
{
v___y_5052_ = v___y_5204_;
v___y_5053_ = v___y_5205_;
v_anyFailed_5054_ = v_anyUnlocated_5020_;
v_anyUnlocated_5055_ = v_anyUnlocated_5207_;
v_records_5056_ = v_records_5208_;
v_codeQualityEntries_5057_ = v_codeQualityEntries_5209_;
goto v___jp_5051_;
}
}
case 1:
{
lean_object* v_records_5213_; uint8_t v_unlocated_5214_; lean_object* v___x_5215_; 
v_records_5213_ = lean_ctor_get(v_a_5211_, 0);
lean_inc_ref(v_records_5213_);
v_unlocated_5214_ = lean_ctor_get_uint8(v_a_5211_, sizeof(void*)*1);
lean_dec_ref_known(v_a_5211_, 1);
v___x_5215_ = l_Array_append___redArg(v_records_5208_, v_records_5213_);
lean_dec_ref(v_records_5213_);
if (v_unlocated_5214_ == 0)
{
v___y_5052_ = v___y_5204_;
v___y_5053_ = v___y_5205_;
v_anyFailed_5054_ = v_anyFailed_5206_;
v_anyUnlocated_5055_ = v_anyUnlocated_5207_;
v_records_5056_ = v___x_5215_;
v_codeQualityEntries_5057_ = v_codeQualityEntries_5209_;
goto v___jp_5051_;
}
else
{
v___y_5052_ = v___y_5204_;
v___y_5053_ = v___y_5205_;
v_anyFailed_5054_ = v_anyFailed_5206_;
v_anyUnlocated_5055_ = v_anyUnlocated_5020_;
v_records_5056_ = v___x_5215_;
v_codeQualityEntries_5057_ = v_codeQualityEntries_5209_;
goto v___jp_5051_;
}
}
default: 
{
lean_object* v_entries_5216_; lean_object* v___x_5217_; 
v_entries_5216_ = lean_ctor_get(v_a_5211_, 0);
lean_inc_ref(v_entries_5216_);
lean_dec_ref_known(v_a_5211_, 1);
v___x_5217_ = l_Array_append___redArg(v_codeQualityEntries_5209_, v_entries_5216_);
lean_dec_ref(v_entries_5216_);
v___y_5052_ = v___y_5204_;
v___y_5053_ = v___y_5205_;
v_anyFailed_5054_ = v_anyFailed_5206_;
v_anyUnlocated_5055_ = v_anyUnlocated_5207_;
v_records_5056_ = v_records_5208_;
v_codeQualityEntries_5057_ = v___x_5217_;
goto v___jp_5051_;
}
}
}
else
{
lean_object* v_a_5218_; lean_object* v___x_5220_; uint8_t v_isShared_5221_; uint8_t v_isSharedCheck_5225_; 
lean_dec_ref(v_codeQualityEntries_5209_);
lean_dec_ref(v_records_5208_);
lean_dec_ref(v___y_5205_);
lean_dec_ref(v___y_5204_);
lean_del_object(v___x_5048_);
lean_dec(v_snd_5046_);
lean_dec(v_fst_5045_);
lean_del_object(v___x_5043_);
lean_del_object(v___x_5039_);
lean_del_object(v___x_5035_);
lean_del_object(v___x_5031_);
lean_dec(v___x_5007_);
v_a_5218_ = lean_ctor_get(v___x_5210_, 0);
v_isSharedCheck_5225_ = !lean_is_exclusive(v___x_5210_);
if (v_isSharedCheck_5225_ == 0)
{
v___x_5220_ = v___x_5210_;
v_isShared_5221_ = v_isSharedCheck_5225_;
goto v_resetjp_5219_;
}
else
{
lean_inc(v_a_5218_);
lean_dec(v___x_5210_);
v___x_5220_ = lean_box(0);
v_isShared_5221_ = v_isSharedCheck_5225_;
goto v_resetjp_5219_;
}
v_resetjp_5219_:
{
lean_object* v___x_5223_; 
if (v_isShared_5221_ == 0)
{
v___x_5223_ = v___x_5220_;
goto v_reusejp_5222_;
}
else
{
lean_object* v_reuseFailAlloc_5224_; 
v_reuseFailAlloc_5224_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5224_, 0, v_a_5218_);
v___x_5223_ = v_reuseFailAlloc_5224_;
goto v_reusejp_5222_;
}
v_reusejp_5222_:
{
return v___x_5223_;
}
}
}
}
v___jp_5226_:
{
lean_object* v___x_5229_; lean_object* v_toEnvExtension_5230_; lean_object* v_asyncMode_5231_; lean_object* v___x_5232_; lean_object* v___x_5233_; lean_object* v___x_5234_; lean_object* v_state_5235_; lean_object* v_merged_5236_; lean_object* v___x_5238_; uint8_t v_isShared_5239_; uint8_t v_isSharedCheck_5267_; 
v___x_5229_ = l_Lean_Linter_linterSetsExt;
v_toEnvExtension_5230_ = lean_ctor_get(v___x_5229_, 0);
v_asyncMode_5231_ = lean_ctor_get(v_toEnvExtension_5230_, 2);
v___x_5232_ = lean_box(0);
v___x_5233_ = lean_obj_once(&l_Lean_Options_toLinterOptions___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__0___redArg___closed__0, &l_Lean_Options_toLinterOptions___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__0___redArg___closed__0_once, _init_l_Lean_Options_toLinterOptions___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks_spec__0___redArg___closed__0);
v___x_5234_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_5233_, v_toEnvExtension_5230_, v___y_5227_, v_asyncMode_5231_, v___x_5232_, v_anyFailed_5019_);
v_state_5235_ = lean_ctor_get(v___x_5234_, 1);
lean_inc(v_state_5235_);
lean_dec(v___x_5234_);
v_merged_5236_ = lean_ctor_get(v_state_5235_, 0);
v_isSharedCheck_5267_ = !lean_is_exclusive(v_state_5235_);
if (v_isSharedCheck_5267_ == 0)
{
lean_object* v_unused_5268_; 
v_unused_5268_ = lean_ctor_get(v_state_5235_, 1);
lean_dec(v_unused_5268_);
v___x_5238_ = v_state_5235_;
v_isShared_5239_ = v_isSharedCheck_5267_;
goto v_resetjp_5237_;
}
else
{
lean_inc(v_merged_5236_);
lean_dec(v_state_5235_);
v___x_5238_ = lean_box(0);
v_isShared_5239_ = v_isSharedCheck_5267_;
goto v_resetjp_5237_;
}
v_resetjp_5237_:
{
lean_object* v___x_5241_; 
if (v_isShared_5239_ == 0)
{
lean_ctor_set(v___x_5238_, 1, v_merged_5236_);
lean_ctor_set(v___x_5238_, 0, v___y_5228_);
v___x_5241_ = v___x_5238_;
goto v_reusejp_5240_;
}
else
{
lean_object* v_reuseFailAlloc_5266_; 
v_reuseFailAlloc_5266_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5266_, 0, v___y_5228_);
lean_ctor_set(v_reuseFailAlloc_5266_, 1, v_merged_5236_);
v___x_5241_ = v_reuseFailAlloc_5266_;
goto v_reusejp_5240_;
}
v_reusejp_5240_:
{
lean_object* v___x_5242_; 
lean_inc(v___x_5007_);
v___x_5242_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runTextLinters(v_args_5006_, v___x_5241_, v___x_5007_, v___y_5227_, v_a_5050_);
if (lean_ptr_tag(v___x_5242_) == 0)
{
lean_object* v_a_5243_; 
v_a_5243_ = lean_ctor_get(v___x_5242_, 0);
lean_inc(v_a_5243_);
lean_dec_ref_known(v___x_5242_, 1);
switch(lean_obj_tag(v_a_5243_))
{
case 0:
{
uint8_t v___x_5244_; 
v___x_5244_ = lean_unbox(v_fst_5029_);
lean_dec(v_fst_5029_);
if (v___x_5244_ == 0)
{
uint8_t v_failed_5245_; uint8_t v___x_5246_; 
v_failed_5245_ = lean_ctor_get_uint8(v_a_5243_, 0);
lean_dec_ref_known(v_a_5243_, 0);
v___x_5246_ = lean_unbox(v_fst_5033_);
lean_dec(v_fst_5033_);
v___y_5204_ = v___y_5227_;
v___y_5205_ = v___x_5241_;
v_anyFailed_5206_ = v_failed_5245_;
v_anyUnlocated_5207_ = v___x_5246_;
v_records_5208_ = v_fst_5037_;
v_codeQualityEntries_5209_ = v_fst_5041_;
goto v___jp_5203_;
}
else
{
uint8_t v___x_5247_; 
lean_dec_ref_known(v_a_5243_, 0);
v___x_5247_ = lean_unbox(v_fst_5033_);
lean_dec(v_fst_5033_);
v___y_5204_ = v___y_5227_;
v___y_5205_ = v___x_5241_;
v_anyFailed_5206_ = v_anyUnlocated_5020_;
v_anyUnlocated_5207_ = v___x_5247_;
v_records_5208_ = v_fst_5037_;
v_codeQualityEntries_5209_ = v_fst_5041_;
goto v___jp_5203_;
}
}
case 1:
{
lean_object* v_records_5248_; uint8_t v_unlocated_5249_; lean_object* v___x_5250_; 
v_records_5248_ = lean_ctor_get(v_a_5243_, 0);
lean_inc_ref(v_records_5248_);
v_unlocated_5249_ = lean_ctor_get_uint8(v_a_5243_, sizeof(void*)*1);
lean_dec_ref_known(v_a_5243_, 1);
v___x_5250_ = l_Array_append___redArg(v_fst_5037_, v_records_5248_);
lean_dec_ref(v_records_5248_);
if (v_unlocated_5249_ == 0)
{
uint8_t v___x_5251_; uint8_t v___x_5252_; 
v___x_5251_ = lean_unbox(v_fst_5029_);
lean_dec(v_fst_5029_);
v___x_5252_ = lean_unbox(v_fst_5033_);
lean_dec(v_fst_5033_);
v___y_5204_ = v___y_5227_;
v___y_5205_ = v___x_5241_;
v_anyFailed_5206_ = v___x_5251_;
v_anyUnlocated_5207_ = v___x_5252_;
v_records_5208_ = v___x_5250_;
v_codeQualityEntries_5209_ = v_fst_5041_;
goto v___jp_5203_;
}
else
{
uint8_t v___x_5253_; 
lean_dec(v_fst_5033_);
v___x_5253_ = lean_unbox(v_fst_5029_);
lean_dec(v_fst_5029_);
v___y_5204_ = v___y_5227_;
v___y_5205_ = v___x_5241_;
v_anyFailed_5206_ = v___x_5253_;
v_anyUnlocated_5207_ = v_anyUnlocated_5020_;
v_records_5208_ = v___x_5250_;
v_codeQualityEntries_5209_ = v_fst_5041_;
goto v___jp_5203_;
}
}
default: 
{
lean_object* v_entries_5254_; lean_object* v___x_5255_; uint8_t v___x_5256_; uint8_t v___x_5257_; 
v_entries_5254_ = lean_ctor_get(v_a_5243_, 0);
lean_inc_ref(v_entries_5254_);
lean_dec_ref_known(v_a_5243_, 1);
v___x_5255_ = l_Array_append___redArg(v_fst_5041_, v_entries_5254_);
lean_dec_ref(v_entries_5254_);
v___x_5256_ = lean_unbox(v_fst_5029_);
lean_dec(v_fst_5029_);
v___x_5257_ = lean_unbox(v_fst_5033_);
lean_dec(v_fst_5033_);
v___y_5204_ = v___y_5227_;
v___y_5205_ = v___x_5241_;
v_anyFailed_5206_ = v___x_5256_;
v_anyUnlocated_5207_ = v___x_5257_;
v_records_5208_ = v_fst_5037_;
v_codeQualityEntries_5209_ = v___x_5255_;
goto v___jp_5203_;
}
}
}
else
{
lean_object* v_a_5258_; lean_object* v___x_5260_; uint8_t v_isShared_5261_; uint8_t v_isSharedCheck_5265_; 
lean_dec_ref(v___x_5241_);
lean_dec_ref(v___y_5227_);
lean_del_object(v___x_5048_);
lean_dec(v_snd_5046_);
lean_dec(v_fst_5045_);
lean_del_object(v___x_5043_);
lean_dec(v_fst_5041_);
lean_del_object(v___x_5039_);
lean_dec(v_fst_5037_);
lean_del_object(v___x_5035_);
lean_dec(v_fst_5033_);
lean_del_object(v___x_5031_);
lean_dec(v_fst_5029_);
lean_dec(v___x_5007_);
v_a_5258_ = lean_ctor_get(v___x_5242_, 0);
v_isSharedCheck_5265_ = !lean_is_exclusive(v___x_5242_);
if (v_isSharedCheck_5265_ == 0)
{
v___x_5260_ = v___x_5242_;
v_isShared_5261_ = v_isSharedCheck_5265_;
goto v_resetjp_5259_;
}
else
{
lean_inc(v_a_5258_);
lean_dec(v___x_5242_);
v___x_5260_ = lean_box(0);
v_isShared_5261_ = v_isSharedCheck_5265_;
goto v_resetjp_5259_;
}
v_resetjp_5259_:
{
lean_object* v___x_5263_; 
if (v_isShared_5261_ == 0)
{
v___x_5263_ = v___x_5260_;
goto v_reusejp_5262_;
}
else
{
lean_object* v_reuseFailAlloc_5264_; 
v_reuseFailAlloc_5264_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5264_, 0, v_a_5258_);
v___x_5263_ = v_reuseFailAlloc_5264_;
goto v_reusejp_5262_;
}
v_reusejp_5262_:
{
return v___x_5263_;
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
v___jp_5013_:
{
size_t v___x_5015_; size_t v___x_5016_; 
v___x_5015_ = ((size_t)1ULL);
v___x_5016_ = lean_usize_add(v_i_5010_, v___x_5015_);
v_i_5010_ = v___x_5016_;
v_b_5011_ = v_a_5014_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_BuiltinLint_run_spec__3___boxed(lean_object* v___x_5341_, lean_object* v_checkImports_5342_, lean_object* v_args_5343_, lean_object* v___x_5344_, lean_object* v_as_5345_, lean_object* v_sz_5346_, lean_object* v_i_5347_, lean_object* v_b_5348_, lean_object* v___y_5349_){
_start:
{
size_t v_sz_boxed_5350_; size_t v_i_boxed_5351_; lean_object* v_res_5352_; 
v_sz_boxed_5350_ = lean_unbox_usize(v_sz_5346_);
lean_dec(v_sz_5346_);
v_i_boxed_5351_ = lean_unbox_usize(v_i_5347_);
lean_dec(v_i_5347_);
v_res_5352_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_BuiltinLint_run_spec__3(v___x_5341_, v_checkImports_5342_, v_args_5343_, v___x_5344_, v_as_5345_, v_sz_boxed_5350_, v_i_boxed_5351_, v_b_5348_);
lean_dec_ref(v_as_5345_);
lean_dec_ref(v_args_5343_);
lean_dec_ref(v_checkImports_5342_);
lean_dec(v___x_5341_);
return v_res_5352_;
}
}
static lean_object* _init_l_Lake_BuiltinLint_run___closed__0(void){
_start:
{
lean_object* v___x_5353_; lean_object* v___x_5354_; 
v___x_5353_ = l_Lean_NameSet_empty;
v___x_5354_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5354_, 0, v___x_5353_);
lean_ctor_set(v___x_5354_, 1, v___x_5353_);
return v___x_5354_;
}
}
static lean_object* _init_l_Lake_BuiltinLint_run___closed__1(void){
_start:
{
lean_object* v___x_5355_; lean_object* v___x_5356_; lean_object* v___x_5357_; 
v___x_5355_ = lean_obj_once(&l_Lake_BuiltinLint_run___closed__0, &l_Lake_BuiltinLint_run___closed__0_once, _init_l_Lake_BuiltinLint_run___closed__0);
v___x_5356_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__4));
v___x_5357_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5357_, 0, v___x_5356_);
lean_ctor_set(v___x_5357_, 1, v___x_5355_);
return v___x_5357_;
}
}
static lean_object* _init_l_Lake_BuiltinLint_run___closed__2(void){
_start:
{
lean_object* v___x_5358_; lean_object* v___x_5359_; lean_object* v___x_5360_; 
v___x_5358_ = lean_obj_once(&l_Lake_BuiltinLint_run___closed__1, &l_Lake_BuiltinLint_run___closed__1_once, _init_l_Lake_BuiltinLint_run___closed__1);
v___x_5359_ = ((lean_object*)(l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_runDeferredChecks___closed__4));
v___x_5360_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5360_, 0, v___x_5359_);
lean_ctor_set(v___x_5360_, 1, v___x_5358_);
return v___x_5360_;
}
}
static lean_object* _init_l_Lake_BuiltinLint_run___boxed__const__1(void){
_start:
{
uint32_t v___x_5362_; lean_object* v___x_5363_; 
v___x_5362_ = 0;
v___x_5363_ = lean_box_uint32(v___x_5362_);
return v___x_5363_;
}
}
static lean_object* _init_l_Lake_BuiltinLint_run___boxed__const__2(void){
_start:
{
uint32_t v___x_5364_; lean_object* v___x_5365_; 
v___x_5364_ = 1;
v___x_5365_ = lean_box_uint32(v___x_5364_);
return v___x_5365_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuiltinLint_run(lean_object* v_args_5366_){
_start:
{
lean_object* v_mods_5368_; uint8_t v_mode_5369_; lean_object* v_checks_5370_; lean_object* v_srcSearchPath_5371_; lean_object* v___x_5372_; lean_object* v___x_5373_; uint8_t v_anyFailed_5374_; 
v_mods_5368_ = lean_ctor_get(v_args_5366_, 1);
lean_inc_ref(v_mods_5368_);
v_mode_5369_ = lean_ctor_get_uint8(v_args_5366_, sizeof(void*)*4 + 1);
v_checks_5370_ = lean_ctor_get(v_args_5366_, 2);
v_srcSearchPath_5371_ = lean_ctor_get(v_args_5366_, 3);
v___x_5372_ = lean_array_get_size(v_mods_5368_);
v___x_5373_ = lean_unsigned_to_nat(0u);
v_anyFailed_5374_ = lean_nat_dec_eq(v___x_5372_, v___x_5373_);
if (v_anyFailed_5374_ == 0)
{
size_t v_sz_5375_; size_t v___x_5376_; lean_object* v_checkImports_5377_; lean_object* v___x_5378_; 
v_sz_5375_ = lean_array_size(v_checks_5370_);
v___x_5376_ = ((size_t)0ULL);
lean_inc_ref(v_checks_5370_);
v_checkImports_5377_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_BuiltinLint_run_spec__1(v___x_5372_, v_sz_5375_, v___x_5376_, v_checks_5370_);
v___x_5378_ = l_Lean_getSrcSearchPath();
if (lean_ptr_tag(v___x_5378_) == 0)
{
lean_object* v_a_5379_; lean_object* v___x_5380_; lean_object* v___x_5381_; lean_object* v___x_5382_; lean_object* v___x_5383_; lean_object* v___x_5384_; lean_object* v___x_5385_; size_t v_sz_5386_; lean_object* v___x_5387_; 
v_a_5379_ = lean_ctor_get(v___x_5378_, 0);
lean_inc(v_a_5379_);
lean_dec_ref_known(v___x_5378_, 1);
lean_inc(v_srcSearchPath_5371_);
v___x_5380_ = l_List_appendTR___redArg(v_srcSearchPath_5371_, v_a_5379_);
v___x_5381_ = lean_obj_once(&l_Lake_BuiltinLint_run___closed__2, &l_Lake_BuiltinLint_run___closed__2_once, _init_l_Lake_BuiltinLint_run___closed__2);
v___x_5382_ = lean_box(v_anyFailed_5374_);
v___x_5383_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5383_, 0, v___x_5382_);
lean_ctor_set(v___x_5383_, 1, v___x_5381_);
v___x_5384_ = lean_box(v_anyFailed_5374_);
v___x_5385_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5385_, 0, v___x_5384_);
lean_ctor_set(v___x_5385_, 1, v___x_5383_);
v_sz_5386_ = lean_array_size(v_mods_5368_);
v___x_5387_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_BuiltinLint_run_spec__3(v___x_5372_, v_checkImports_5377_, v_args_5366_, v___x_5380_, v_mods_5368_, v_sz_5386_, v___x_5376_, v___x_5385_);
lean_dec_ref(v_mods_5368_);
lean_dec_ref(v_args_5366_);
lean_dec_ref(v_checkImports_5377_);
if (lean_ptr_tag(v___x_5387_) == 0)
{
lean_object* v_a_5388_; lean_object* v___x_5390_; uint8_t v_isShared_5391_; uint8_t v_isSharedCheck_5459_; 
v_a_5388_ = lean_ctor_get(v___x_5387_, 0);
v_isSharedCheck_5459_ = !lean_is_exclusive(v___x_5387_);
if (v_isSharedCheck_5459_ == 0)
{
v___x_5390_ = v___x_5387_;
v_isShared_5391_ = v_isSharedCheck_5459_;
goto v_resetjp_5389_;
}
else
{
lean_inc(v_a_5388_);
lean_dec(v___x_5387_);
v___x_5390_ = lean_box(0);
v_isShared_5391_ = v_isSharedCheck_5459_;
goto v_resetjp_5389_;
}
v_resetjp_5389_:
{
switch(v_mode_5369_)
{
case 0:
{
lean_object* v_fst_5392_; uint8_t v___x_5393_; 
v_fst_5392_ = lean_ctor_get(v_a_5388_, 0);
lean_inc(v_fst_5392_);
lean_dec(v_a_5388_);
v___x_5393_ = lean_unbox(v_fst_5392_);
lean_dec(v_fst_5392_);
if (v___x_5393_ == 0)
{
lean_object* v___x_5394_; lean_object* v___x_5396_; 
v___x_5394_ = l_Lake_BuiltinLint_run___boxed__const__1;
if (v_isShared_5391_ == 0)
{
lean_ctor_set(v___x_5390_, 0, v___x_5394_);
v___x_5396_ = v___x_5390_;
goto v_reusejp_5395_;
}
else
{
lean_object* v_reuseFailAlloc_5397_; 
v_reuseFailAlloc_5397_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5397_, 0, v___x_5394_);
v___x_5396_ = v_reuseFailAlloc_5397_;
goto v_reusejp_5395_;
}
v_reusejp_5395_:
{
return v___x_5396_;
}
}
else
{
lean_object* v___x_5398_; lean_object* v___x_5400_; 
v___x_5398_ = l_Lake_BuiltinLint_run___boxed__const__2;
if (v_isShared_5391_ == 0)
{
lean_ctor_set(v___x_5390_, 0, v___x_5398_);
v___x_5400_ = v___x_5390_;
goto v_reusejp_5399_;
}
else
{
lean_object* v_reuseFailAlloc_5401_; 
v_reuseFailAlloc_5401_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5401_, 0, v___x_5398_);
v___x_5400_ = v_reuseFailAlloc_5401_;
goto v_reusejp_5399_;
}
v_reusejp_5399_:
{
return v___x_5400_;
}
}
}
case 1:
{
lean_object* v_snd_5402_; lean_object* v_snd_5403_; lean_object* v_fst_5404_; lean_object* v_fst_5405_; lean_object* v___x_5406_; 
v_snd_5402_ = lean_ctor_get(v_a_5388_, 1);
lean_inc(v_snd_5402_);
lean_del_object(v___x_5390_);
lean_dec(v_a_5388_);
v_snd_5403_ = lean_ctor_get(v_snd_5402_, 1);
lean_inc(v_snd_5403_);
v_fst_5404_ = lean_ctor_get(v_snd_5402_, 0);
lean_inc(v_fst_5404_);
lean_dec(v_snd_5402_);
v_fst_5405_ = lean_ctor_get(v_snd_5403_, 0);
lean_inc(v_fst_5405_);
lean_dec(v_snd_5403_);
v___x_5406_ = l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles(v_fst_5405_);
lean_dec(v_fst_5405_);
if (lean_ptr_tag(v___x_5406_) == 0)
{
lean_object* v___x_5408_; uint8_t v_isShared_5409_; uint8_t v_isSharedCheck_5419_; 
v_isSharedCheck_5419_ = !lean_is_exclusive(v___x_5406_);
if (v_isSharedCheck_5419_ == 0)
{
lean_object* v_unused_5420_; 
v_unused_5420_ = lean_ctor_get(v___x_5406_, 0);
lean_dec(v_unused_5420_);
v___x_5408_ = v___x_5406_;
v_isShared_5409_ = v_isSharedCheck_5419_;
goto v_resetjp_5407_;
}
else
{
lean_dec(v___x_5406_);
v___x_5408_ = lean_box(0);
v_isShared_5409_ = v_isSharedCheck_5419_;
goto v_resetjp_5407_;
}
v_resetjp_5407_:
{
uint8_t v___x_5410_; 
v___x_5410_ = lean_unbox(v_fst_5404_);
lean_dec(v_fst_5404_);
if (v___x_5410_ == 0)
{
lean_object* v___x_5411_; lean_object* v___x_5413_; 
v___x_5411_ = l_Lake_BuiltinLint_run___boxed__const__1;
if (v_isShared_5409_ == 0)
{
lean_ctor_set(v___x_5408_, 0, v___x_5411_);
v___x_5413_ = v___x_5408_;
goto v_reusejp_5412_;
}
else
{
lean_object* v_reuseFailAlloc_5414_; 
v_reuseFailAlloc_5414_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5414_, 0, v___x_5411_);
v___x_5413_ = v_reuseFailAlloc_5414_;
goto v_reusejp_5412_;
}
v_reusejp_5412_:
{
return v___x_5413_;
}
}
else
{
lean_object* v___x_5415_; lean_object* v___x_5417_; 
v___x_5415_ = l_Lake_BuiltinLint_run___boxed__const__2;
if (v_isShared_5409_ == 0)
{
lean_ctor_set(v___x_5408_, 0, v___x_5415_);
v___x_5417_ = v___x_5408_;
goto v_reusejp_5416_;
}
else
{
lean_object* v_reuseFailAlloc_5418_; 
v_reuseFailAlloc_5418_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5418_, 0, v___x_5415_);
v___x_5417_ = v_reuseFailAlloc_5418_;
goto v_reusejp_5416_;
}
v_reusejp_5416_:
{
return v___x_5417_;
}
}
}
}
else
{
lean_object* v_a_5421_; lean_object* v___x_5423_; uint8_t v_isShared_5424_; uint8_t v_isSharedCheck_5428_; 
lean_dec(v_fst_5404_);
v_a_5421_ = lean_ctor_get(v___x_5406_, 0);
v_isSharedCheck_5428_ = !lean_is_exclusive(v___x_5406_);
if (v_isSharedCheck_5428_ == 0)
{
v___x_5423_ = v___x_5406_;
v_isShared_5424_ = v_isSharedCheck_5428_;
goto v_resetjp_5422_;
}
else
{
lean_inc(v_a_5421_);
lean_dec(v___x_5406_);
v___x_5423_ = lean_box(0);
v_isShared_5424_ = v_isSharedCheck_5428_;
goto v_resetjp_5422_;
}
v_resetjp_5422_:
{
lean_object* v___x_5426_; 
if (v_isShared_5424_ == 0)
{
v___x_5426_ = v___x_5423_;
goto v_reusejp_5425_;
}
else
{
lean_object* v_reuseFailAlloc_5427_; 
v_reuseFailAlloc_5427_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5427_, 0, v_a_5421_);
v___x_5426_ = v_reuseFailAlloc_5427_;
goto v_reusejp_5425_;
}
v_reusejp_5425_:
{
return v___x_5426_;
}
}
}
}
default: 
{
lean_object* v_snd_5429_; lean_object* v_snd_5430_; lean_object* v_snd_5431_; lean_object* v_fst_5432_; lean_object* v_fst_5433_; lean_object* v___x_5434_; size_t v_sz_5435_; lean_object* v___x_5436_; 
v_snd_5429_ = lean_ctor_get(v_a_5388_, 1);
lean_del_object(v___x_5390_);
v_snd_5430_ = lean_ctor_get(v_snd_5429_, 1);
v_snd_5431_ = lean_ctor_get(v_snd_5430_, 1);
lean_inc(v_snd_5431_);
v_fst_5432_ = lean_ctor_get(v_a_5388_, 0);
lean_inc(v_fst_5432_);
lean_dec(v_a_5388_);
v_fst_5433_ = lean_ctor_get(v_snd_5431_, 0);
lean_inc(v_fst_5433_);
lean_dec(v_snd_5431_);
v___x_5434_ = lean_box(0);
v_sz_5435_ = lean_array_size(v_fst_5433_);
v___x_5436_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_BuiltinLint_run_spec__5(v_fst_5433_, v_sz_5435_, v___x_5376_, v___x_5434_);
lean_dec(v_fst_5433_);
if (lean_ptr_tag(v___x_5436_) == 0)
{
lean_object* v___x_5438_; uint8_t v_isShared_5439_; uint8_t v_isSharedCheck_5449_; 
v_isSharedCheck_5449_ = !lean_is_exclusive(v___x_5436_);
if (v_isSharedCheck_5449_ == 0)
{
lean_object* v_unused_5450_; 
v_unused_5450_ = lean_ctor_get(v___x_5436_, 0);
lean_dec(v_unused_5450_);
v___x_5438_ = v___x_5436_;
v_isShared_5439_ = v_isSharedCheck_5449_;
goto v_resetjp_5437_;
}
else
{
lean_dec(v___x_5436_);
v___x_5438_ = lean_box(0);
v_isShared_5439_ = v_isSharedCheck_5449_;
goto v_resetjp_5437_;
}
v_resetjp_5437_:
{
uint8_t v___x_5440_; 
v___x_5440_ = lean_unbox(v_fst_5432_);
lean_dec(v_fst_5432_);
if (v___x_5440_ == 0)
{
lean_object* v___x_5441_; lean_object* v___x_5443_; 
v___x_5441_ = l_Lake_BuiltinLint_run___boxed__const__1;
if (v_isShared_5439_ == 0)
{
lean_ctor_set(v___x_5438_, 0, v___x_5441_);
v___x_5443_ = v___x_5438_;
goto v_reusejp_5442_;
}
else
{
lean_object* v_reuseFailAlloc_5444_; 
v_reuseFailAlloc_5444_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5444_, 0, v___x_5441_);
v___x_5443_ = v_reuseFailAlloc_5444_;
goto v_reusejp_5442_;
}
v_reusejp_5442_:
{
return v___x_5443_;
}
}
else
{
lean_object* v___x_5445_; lean_object* v___x_5447_; 
v___x_5445_ = l_Lake_BuiltinLint_run___boxed__const__2;
if (v_isShared_5439_ == 0)
{
lean_ctor_set(v___x_5438_, 0, v___x_5445_);
v___x_5447_ = v___x_5438_;
goto v_reusejp_5446_;
}
else
{
lean_object* v_reuseFailAlloc_5448_; 
v_reuseFailAlloc_5448_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5448_, 0, v___x_5445_);
v___x_5447_ = v_reuseFailAlloc_5448_;
goto v_reusejp_5446_;
}
v_reusejp_5446_:
{
return v___x_5447_;
}
}
}
}
else
{
lean_object* v_a_5451_; lean_object* v___x_5453_; uint8_t v_isShared_5454_; uint8_t v_isSharedCheck_5458_; 
lean_dec(v_fst_5432_);
v_a_5451_ = lean_ctor_get(v___x_5436_, 0);
v_isSharedCheck_5458_ = !lean_is_exclusive(v___x_5436_);
if (v_isSharedCheck_5458_ == 0)
{
v___x_5453_ = v___x_5436_;
v_isShared_5454_ = v_isSharedCheck_5458_;
goto v_resetjp_5452_;
}
else
{
lean_inc(v_a_5451_);
lean_dec(v___x_5436_);
v___x_5453_ = lean_box(0);
v_isShared_5454_ = v_isSharedCheck_5458_;
goto v_resetjp_5452_;
}
v_resetjp_5452_:
{
lean_object* v___x_5456_; 
if (v_isShared_5454_ == 0)
{
v___x_5456_ = v___x_5453_;
goto v_reusejp_5455_;
}
else
{
lean_object* v_reuseFailAlloc_5457_; 
v_reuseFailAlloc_5457_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5457_, 0, v_a_5451_);
v___x_5456_ = v_reuseFailAlloc_5457_;
goto v_reusejp_5455_;
}
v_reusejp_5455_:
{
return v___x_5456_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_5460_; lean_object* v___x_5462_; uint8_t v_isShared_5463_; uint8_t v_isSharedCheck_5467_; 
v_a_5460_ = lean_ctor_get(v___x_5387_, 0);
v_isSharedCheck_5467_ = !lean_is_exclusive(v___x_5387_);
if (v_isSharedCheck_5467_ == 0)
{
v___x_5462_ = v___x_5387_;
v_isShared_5463_ = v_isSharedCheck_5467_;
goto v_resetjp_5461_;
}
else
{
lean_inc(v_a_5460_);
lean_dec(v___x_5387_);
v___x_5462_ = lean_box(0);
v_isShared_5463_ = v_isSharedCheck_5467_;
goto v_resetjp_5461_;
}
v_resetjp_5461_:
{
lean_object* v___x_5465_; 
if (v_isShared_5463_ == 0)
{
v___x_5465_ = v___x_5462_;
goto v_reusejp_5464_;
}
else
{
lean_object* v_reuseFailAlloc_5466_; 
v_reuseFailAlloc_5466_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5466_, 0, v_a_5460_);
v___x_5465_ = v_reuseFailAlloc_5466_;
goto v_reusejp_5464_;
}
v_reusejp_5464_:
{
return v___x_5465_;
}
}
}
}
else
{
lean_object* v_a_5468_; lean_object* v___x_5470_; uint8_t v_isShared_5471_; uint8_t v_isSharedCheck_5475_; 
lean_dec_ref(v_checkImports_5377_);
lean_dec_ref(v_mods_5368_);
lean_dec_ref(v_args_5366_);
v_a_5468_ = lean_ctor_get(v___x_5378_, 0);
v_isSharedCheck_5475_ = !lean_is_exclusive(v___x_5378_);
if (v_isSharedCheck_5475_ == 0)
{
v___x_5470_ = v___x_5378_;
v_isShared_5471_ = v_isSharedCheck_5475_;
goto v_resetjp_5469_;
}
else
{
lean_inc(v_a_5468_);
lean_dec(v___x_5378_);
v___x_5470_ = lean_box(0);
v_isShared_5471_ = v_isSharedCheck_5475_;
goto v_resetjp_5469_;
}
v_resetjp_5469_:
{
lean_object* v___x_5473_; 
if (v_isShared_5471_ == 0)
{
v___x_5473_ = v___x_5470_;
goto v_reusejp_5472_;
}
else
{
lean_object* v_reuseFailAlloc_5474_; 
v_reuseFailAlloc_5474_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5474_, 0, v_a_5468_);
v___x_5473_ = v_reuseFailAlloc_5474_;
goto v_reusejp_5472_;
}
v_reusejp_5472_:
{
return v___x_5473_;
}
}
}
}
else
{
lean_object* v___x_5476_; lean_object* v___x_5477_; 
lean_dec_ref(v_mods_5368_);
lean_dec_ref(v_args_5366_);
v___x_5476_ = ((lean_object*)(l_Lake_BuiltinLint_run___closed__3));
v___x_5477_ = l_IO_eprintln___at___00__private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_recordExceptionsToFiles_spec__17(v___x_5476_);
if (lean_ptr_tag(v___x_5477_) == 0)
{
lean_object* v___x_5479_; uint8_t v_isShared_5480_; uint8_t v_isSharedCheck_5485_; 
v_isSharedCheck_5485_ = !lean_is_exclusive(v___x_5477_);
if (v_isSharedCheck_5485_ == 0)
{
lean_object* v_unused_5486_; 
v_unused_5486_ = lean_ctor_get(v___x_5477_, 0);
lean_dec(v_unused_5486_);
v___x_5479_ = v___x_5477_;
v_isShared_5480_ = v_isSharedCheck_5485_;
goto v_resetjp_5478_;
}
else
{
lean_dec(v___x_5477_);
v___x_5479_ = lean_box(0);
v_isShared_5480_ = v_isSharedCheck_5485_;
goto v_resetjp_5478_;
}
v_resetjp_5478_:
{
lean_object* v___x_5481_; lean_object* v___x_5483_; 
v___x_5481_ = l_Lake_BuiltinLint_run___boxed__const__2;
if (v_isShared_5480_ == 0)
{
lean_ctor_set(v___x_5479_, 0, v___x_5481_);
v___x_5483_ = v___x_5479_;
goto v_reusejp_5482_;
}
else
{
lean_object* v_reuseFailAlloc_5484_; 
v_reuseFailAlloc_5484_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5484_, 0, v___x_5481_);
v___x_5483_ = v_reuseFailAlloc_5484_;
goto v_reusejp_5482_;
}
v_reusejp_5482_:
{
return v___x_5483_;
}
}
}
else
{
lean_object* v_a_5487_; lean_object* v___x_5489_; uint8_t v_isShared_5490_; uint8_t v_isSharedCheck_5494_; 
v_a_5487_ = lean_ctor_get(v___x_5477_, 0);
v_isSharedCheck_5494_ = !lean_is_exclusive(v___x_5477_);
if (v_isSharedCheck_5494_ == 0)
{
v___x_5489_ = v___x_5477_;
v_isShared_5490_ = v_isSharedCheck_5494_;
goto v_resetjp_5488_;
}
else
{
lean_inc(v_a_5487_);
lean_dec(v___x_5477_);
v___x_5489_ = lean_box(0);
v_isShared_5490_ = v_isSharedCheck_5494_;
goto v_resetjp_5488_;
}
v_resetjp_5488_:
{
lean_object* v___x_5492_; 
if (v_isShared_5490_ == 0)
{
v___x_5492_ = v___x_5489_;
goto v_reusejp_5491_;
}
else
{
lean_object* v_reuseFailAlloc_5493_; 
v_reuseFailAlloc_5493_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5493_, 0, v_a_5487_);
v___x_5492_ = v_reuseFailAlloc_5493_;
goto v_reusejp_5491_;
}
v_reusejp_5491_:
{
return v___x_5492_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_BuiltinLint_run___boxed(lean_object* v_args_5495_, lean_object* v_a_5496_){
_start:
{
lean_object* v_res_5497_; 
v_res_5497_ = l_Lake_BuiltinLint_run(v_args_5495_);
return v_res_5497_;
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
