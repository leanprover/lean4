// Lean compiler output
// Module: LeanIR
// Imports: public import Init public meta import Init import Lean.CoreM import Lean.Util.ForEachExpr import all Lean.Util.Path import all Lean.Environment import Lean.Compiler.Options import Lean.Compiler.IR.CompilerM import Lean.Compiler.ModPkgExt import all Lean.Compiler.CSimpAttr import Lean.Compiler.LCNF.EmitC import Lean.Language.Lean import Lean.Compiler.LCNF.PhaseExt import Lean.Compiler.LCNF.Main import Lean.Meta.ExprDefEq import Lean.Meta.LevelDefEq import Lean.Meta.Match.MatchEqs import Lean.Elab.PreDefinition.Structural.Eqns import Lean.Parser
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
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_array_size(lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Compiler_LCNF_resumeCompilation(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_trace_profiler_output;
extern lean_object* l_Lean_trace_profiler_serve;
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
uint8_t l_Lean_PersistentArray_isEmpty___redArg(lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_get_size(lean_object*);
uint64_t l_String_instHashableRaw_hash(lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getTailPos_x3f(lean_object*, uint8_t);
lean_object* l_Lean_Syntax_getPos_x3f(lean_object*, uint8_t);
lean_object* l_Lean_Name_mkStr1(lean_object*);
extern lean_object* l_Lean_MessageData_nil;
lean_object* l_Lean_Elab_mkMessageCore(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_MessageLog_add(lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
uint8_t l_Lean_MessageData_hasTag(lean_object*, lean_object*);
lean_object* lean_usize_to_nat(size_t);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uswap(lean_object*, size_t, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
struct lean_results_1 l_Lean_Core_getAndEmptyMessageLog___redArg(lean_object*);
lean_object* l_Lean_Message_toString(lean_object*, uint8_t);
lean_object* lean_string_push(lean_object*, uint32_t);
lean_object* lean_get_stderr();
lean_object* lean_io_error_to_string(lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_instInhabited___redArg();
lean_object* lean_thunk_pure(lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_string_memcmp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_String_Slice_pos_x21(lean_object*, lean_object*);
lean_object* l_String_Slice_toName(lean_object*);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_getOptionDecls();
struct lean_results_1 l_Lean_Language_Lean_setOption(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* lean_string_append(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Name_isPrefixOf(lean_object*, lean_object*);
lean_object* lean_ir_export_entries(lean_object*);
struct lean_results_1 l_Lean_mkModuleData(lean_object*, uint8_t, lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* lean_get_ir_extra_const_names(lean_object*, uint8_t, uint8_t);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* lean_mk_io_user_error(lean_object*);
lean_object* lean_io_get_num_heartbeats();
lean_object* lean_st_mk_ref(lean_object*);
extern lean_object* l_Lean_maxRecDepth;
struct lean_results_1 l_Lean_Compiler_LCNF_emitC(lean_object*, lean_object*, lean_object*);
lean_object* lean_string_to_utf8(lean_object*);
lean_object* lean_io_prim_handle_write(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_toString(lean_object*);
struct lean_results_1 l_Lean_InternalExceptionId_getName(lean_object*);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
lean_object* l_Nat_reprFast(lean_object*);
extern lean_object* l_Lean_inheritedTraceOptions;
lean_object* l_Lean_Kernel_enableDiag(lean_object*, uint8_t);
uint8_t l_Lean_Kernel_isDiagnosticsEnabled(lean_object*);
uint16_t lean_uint16_land(uint16_t, uint16_t);
uint8_t lean_uint16_dec_eq(uint16_t, uint16_t);
lean_object* l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* l_Lean_FileMap_toPosition(lean_object*, lean_object*);
uint8_t l_Lean_instBEqMessageSeverity_beq(uint8_t, uint8_t);
extern lean_object* l_Lean_warningAsError;
uint8_t l_Lean_MessageData_hasSyntheticSorry(lean_object*);
extern lean_object* l_instInhabitedError;
lean_object* l_instInhabitedEIO___aux__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
uint8_t l_Lean_instOrdOLeanLevel_ord(uint8_t, uint8_t);
lean_object* l_Lean_instInhabitedPersistentEnvExtensionState___redArg(lean_object*);
lean_object* lean_get_stdout();
lean_object* l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___redArg();
extern lean_object* l_Lean_instInhabitedClassState_default;
extern lean_object* l_Lean_Meta_Match_Extension_instInhabitedState;
lean_object* l_Array_instInhabited___redArg();
struct lean_results_1 l_Lean_ModuleSetup_load(lean_object*);
lean_object* l_Lean_LeanOptions_toOptions(lean_object*);
extern lean_object* l_Lean_Compiler_compiler_inLeanIR;
extern lean_object* l_Lean_maxHeartbeats;
uint8_t l_Lean_MessageLog_hasErrors(lean_object*);
lean_object* l_System_FilePath_addExtension(lean_object*, lean_object*);
lean_object* l_Lean_Environment_mainModule(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
struct lean_results_1 l_Lean_saveModuleDataParts(lean_object*, lean_object*);
lean_object* lean_io_prim_handle_mk(lean_object*, uint8_t);
lean_object* l_Lean_Core_getMaxHeartbeats(lean_object*);
uint16_t l_Lean_OptionFlags_ofOptions(lean_object*);
struct lean_results_1 l_Lean_profileitIOUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_display_cumulative_profiling_times();
struct lean_results_1 l_Lean_Environment_displayStats(lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
lean_object* l_Lean_Exception_toMessageData(lean_object*);
lean_object* l_Lean_SimplePersistentEnvExtension_setState___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_init_search_path();
lean_object* lean_array_fget(lean_object*, lean_object*);
extern lean_object* l_Lean_Compiler_LCNF_postponedCompileDeclsExt;
lean_object* l_Lean_PersistentEnvExtension_getModuleEntries___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
extern lean_object* l_Lean_instInhabitedFileMap_default;
extern lean_object* l_Lean_firstFrontendMacroScope;
extern lean_object* l_Lean_Options_empty;
extern lean_object* l_Lean_NameSet_empty;
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite___redArg(lean_object*, lean_object*);
extern lean_object* l_Lean_IR_declMapExt;
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_isExtern(lean_object*, lean_object*);
lean_object* lean_thunk_get_own(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_mul(size_t, size_t);
lean_object* l_Lean_Compiler_LCNF_setDeclPublic(lean_object*, lean_object*);
extern lean_object* l_Lean_Compiler_LCNF_impureSigExt;
extern lean_object* l_Lean_Compiler_CSimp_ext;
extern lean_object* l_Lean_Meta_instanceExtension;
extern lean_object* l_Lean_classExtension;
extern lean_object* l_Lean_Meta_Match_Extension_extension;
lean_object* l_Lean_Environment_getModuleIdx_x3f(lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedImportState_default;
struct lean_results_1 l_Lean_importModulesCore(lean_object*, uint8_t, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*);
struct lean_results_1 l_Lean_finalizeImport(lean_object*, lean_object*, lean_object*, uint32_t, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t);
lean_object* l_Lean_withImporting___boxed(lean_object*, lean_object*, lean_object*);
extern lean_object* l___private_Lean_Compiler_ModPkgExt_0__Lean_modPkgExt;
lean_object* l_Lean_Environment_setMainModule(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_LeanIR_0__mkIRSigData(lean_object*);
LEAN_EXPORT lean_object* l___private_LeanIR_0__mkIRSigData___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_LeanIR_0__mkIRData_spec__1_spec__1(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_LeanIR_0__mkIRData_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_contains___at___00__private_LeanIR_0__mkIRData_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_contains___at___00__private_LeanIR_0__mkIRData_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_LeanIR_0__mkIRData_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_LeanIR_0__mkIRData_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_LeanIR_0__mkIRData_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_LeanIR_0__mkIRData_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_LeanIR_0__mkIRData___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_LeanIR_0__mkIRData___closed__0 = (const lean_object*)&l___private_LeanIR_0__mkIRData___closed__0_value;
static const lean_array_object l___private_LeanIR_0__mkIRData___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_LeanIR_0__mkIRData___closed__1 = (const lean_object*)&l___private_LeanIR_0__mkIRData___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_LeanIR_0__mkIRData(lean_object*);
LEAN_EXPORT lean_object* l___private_LeanIR_0__mkIRData___boxed(lean_object*, lean_object*);
static const lean_string_object l_String_dropPrefix_x3f___at___00__private_LeanIR_0__setConfigOption_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "-D"};
static const lean_object* l_String_dropPrefix_x3f___at___00__private_LeanIR_0__setConfigOption_spec__0___redArg___closed__0 = (const lean_object*)&l_String_dropPrefix_x3f___at___00__private_LeanIR_0__setConfigOption_spec__0___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00__private_LeanIR_0__setConfigOption_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00__private_LeanIR_0__setConfigOption_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00__private_LeanIR_0__setConfigOption_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_LeanIR_0__setConfigOption_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_LeanIR_0__setConfigOption_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_LeanIR_0__setConfigOption___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "unknown option '"};
static const lean_object* l___private_LeanIR_0__setConfigOption___closed__0 = (const lean_object*)&l___private_LeanIR_0__setConfigOption___closed__0_value;
static const lean_string_object l___private_LeanIR_0__setConfigOption___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l___private_LeanIR_0__setConfigOption___closed__1 = (const lean_object*)&l___private_LeanIR_0__setConfigOption___closed__1_value;
static const lean_string_object l___private_LeanIR_0__setConfigOption___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 48, .m_capacity = 48, .m_length = 47, .m_data = "invalid -D parameter, argument must contain '='"};
static const lean_object* l___private_LeanIR_0__setConfigOption___closed__2 = (const lean_object*)&l___private_LeanIR_0__setConfigOption___closed__2_value;
static const lean_ctor_object l___private_LeanIR_0__setConfigOption___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l___private_LeanIR_0__setConfigOption___closed__2_value)}};
static const lean_object* l___private_LeanIR_0__setConfigOption___closed__3 = (const lean_object*)&l___private_LeanIR_0__setConfigOption___closed__3_value;
static const lean_string_object l___private_LeanIR_0__setConfigOption___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "invalid trailing argument `"};
static const lean_object* l___private_LeanIR_0__setConfigOption___closed__4 = (const lean_object*)&l___private_LeanIR_0__setConfigOption___closed__4_value;
static const lean_string_object l___private_LeanIR_0__setConfigOption___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 45, .m_capacity = 45, .m_length = 44, .m_data = "`, expected argument of the form `-Dopt=val`"};
static const lean_object* l___private_LeanIR_0__setConfigOption___closed__5 = (const lean_object*)&l___private_LeanIR_0__setConfigOption___closed__5_value;
LEAN_EXPORT struct lean_results_1 l___private_LeanIR_0__setConfigOption(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanIR_0__setConfigOption___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_LeanIR_0__setConfigOption_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_LeanIR_0__setConfigOption_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_main___elam__0___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_main___elam__0___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_main___elam__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_main___elam__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_main___elam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_main___elam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00main_spec__7___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00main_spec__7___closed__0;
LEAN_EXPORT struct lean_results_1 l_panic___at___00main_spec__7(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00main_spec__7___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00main_spec__10(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00main_spec__10___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_main___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_modify___at___00Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00main_spec__6_spec__10(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00main_spec__6_spec__9___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00main_spec__6_spec__9___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00main_spec__6(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_main___lam__1(lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_main___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_main___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "internal exception "};
static const lean_object* l_main___lam__2___closed__0 = (const lean_object*)&l_main___lam__2___closed__0_value;
static const lean_string_object l_main___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "internal exception #"};
static const lean_object* l_main___lam__2___closed__1 = (const lean_object*)&l_main___lam__2___closed__1_value;
static const lean_string_object l_main___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = " (unknown)"};
static const lean_object* l_main___lam__2___closed__2 = (const lean_object*)&l_main___lam__2___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_main___lam__2(lean_object*, lean_object*, uint16_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_main___lam__2___boxed(lean_object**);
LEAN_EXPORT lean_object* l_main___lam__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_main___lam__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__21(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__3_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__3_spec__4___closed__0 = (const lean_object*)&l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__3_spec__4___closed__0_value;
static const lean_ctor_object l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__3_spec__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__3_spec__4___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__3_spec__4___closed__1 = (const lean_object*)&l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__3_spec__4___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__3_spec__4(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00main_spec__3(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00main_spec__3___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "--stat"};
static const lean_object* l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00main_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__4(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__16(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__52_spec__64___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__52___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__53___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__53___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00main_spec__17___redArg(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__18___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "_boxed"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__18___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__18___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__18(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__18___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__5_spec__7(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00main_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_eprint___at___00IO_eprintln___at___00main_spec__8_spec__13(lean_object*);
LEAN_EXPORT lean_object* l_IO_eprint___at___00IO_eprintln___at___00main_spec__8_spec__13___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_eprintln___at___00main_spec__8(lean_object*);
LEAN_EXPORT lean_object* l_IO_eprintln___at___00main_spec__8___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__19(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__19___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__20(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__20___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0___closed__0_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0___closed__1 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0___closed__1_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "unsolvedGoals"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0___closed__2 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0___closed__2_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "synthPlaceholder"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0___closed__3 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0___closed__3_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0___closed__4 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0___closed__4_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "inductionWithNoAlts"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0___closed__5 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0___closed__5_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "_namedError"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0___closed__6 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0___closed__6_value;
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__2;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__3;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__4;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logError___at___00main_spec__15(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logError___at___00main_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_print___at___00IO_println___at___00main_spec__1_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_IO_print___at___00IO_println___at___00main_spec__1_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_println___at___00main_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_IO_println___at___00main_spec__1___boxed(lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18_spec__33___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18_spec__33___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18_spec__33___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18_spec__33(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18_spec__33___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__17(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__17___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16_spec__20___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16_spec__20___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16_spec__20___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16_spec__20(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16_spec__20___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00main_spec__9(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00main_spec__9___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32_spec__44___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32_spec__44___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__42_spec__56___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__42_spec__56___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__42(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__42___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__41(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__41___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00main_spec__13(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00main_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__25___lam__0(uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__25___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__25(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__25___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22_spec__26___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22_spec__26___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__28___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__28___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29_spec__41_spec__51___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29_spec__41___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__30___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23___redArg(lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56___redArg(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__45(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__45___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33_spec__48___redArg(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33_spec__48___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_addTraceAsMessages___at___00main_spec__11___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___at___00main_spec__11___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__27(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__27___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__28(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__28___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get_x3f___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__19(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get_x3f___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__19___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26___redArg(lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_addTraceAsMessages___at___00main_spec__11___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_addTraceAsMessages___at___00main_spec__11___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_addTraceAsMessages___at___00main_spec__11___closed__0 = (const lean_object*)&l_Lean_addTraceAsMessages___at___00main_spec__11___closed__0_value;
static lean_once_cell_t l_Lean_addTraceAsMessages___at___00main_spec__11___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addTraceAsMessages___at___00main_spec__11___closed__1;
static lean_once_cell_t l_Lean_addTraceAsMessages___at___00main_spec__11___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addTraceAsMessages___at___00main_spec__11___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_addTraceAsMessages___at___00main_spec__11(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___at___00main_spec__11___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__12(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__14(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__20___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__20(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__20___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_main___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 74, .m_capacity = 74, .m_length = 73, .m_data = "usage: leanir <setup.json> <output.ir> <output.c> [--stat] <-Dopt=val>..."};
static const lean_object* l_main___closed__0 = (const lean_object*)&l_main___closed__0_value;
static lean_once_cell_t l_main___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_main___closed__1;
static lean_once_cell_t l_main___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_main___closed__2;
static lean_once_cell_t l_main___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_main___closed__3;
static lean_once_cell_t l_main___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_main___closed__4;
static lean_once_cell_t l_main___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_main___closed__5;
static lean_once_cell_t l_main___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_main___closed__6;
static lean_once_cell_t l_main___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_main___closed__7;
static lean_once_cell_t l_main___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_main___closed__8;
static lean_once_cell_t l_main___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_main___closed__9;
static lean_once_cell_t l_main___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_main___closed__10;
static lean_once_cell_t l_main___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_main___closed__11;
static lean_once_cell_t l_main___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_main___closed__12;
static const lean_string_object l_main___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "sig"};
static const lean_object* l_main___closed__13 = (const lean_object*)&l_main___closed__13_value;
static const lean_string_object l_main___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "ir"};
static const lean_object* l_main___closed__14 = (const lean_object*)&l_main___closed__14_value;
static const lean_ctor_object l_main___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_main___closed__14_value),LEAN_SCALAR_PTR_LITERAL(157, 0, 67, 166, 172, 92, 38, 85)}};
static const lean_object* l_main___closed__15 = (const lean_object*)&l_main___closed__15_value;
static const lean_string_object l_main___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "C code generation"};
static const lean_object* l_main___closed__16 = (const lean_object*)&l_main___closed__16_value;
static const lean_string_object l_main___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "failed to create '"};
static const lean_object* l_main___closed__17 = (const lean_object*)&l_main___closed__17_value;
static const lean_string_object l_main___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "LeanIR"};
static const lean_object* l_main___closed__18 = (const lean_object*)&l_main___closed__18_value;
static const lean_string_object l_main___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "main"};
static const lean_object* l_main___closed__19 = (const lean_object*)&l_main___closed__19_value;
static const lean_string_object l_main___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_main___closed__20 = (const lean_object*)&l_main___closed__20_value;
static lean_once_cell_t l_main___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_main___closed__21;
static const lean_string_object l_main___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "import"};
static const lean_object* l_main___closed__22 = (const lean_object*)&l_main___closed__22_value;
static lean_once_cell_t l_main___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_main___closed__23;
static lean_once_cell_t l_main___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_main___closed__24;
static const lean_string_object l_main___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "_uniq"};
static const lean_object* l_main___closed__25 = (const lean_object*)&l_main___closed__25_value;
static const lean_ctor_object l_main___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_main___closed__25_value),LEAN_SCALAR_PTR_LITERAL(237, 141, 162, 170, 202, 74, 55, 55)}};
static const lean_object* l_main___closed__26 = (const lean_object*)&l_main___closed__26_value;
static const lean_ctor_object l_main___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_main___closed__26_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_main___closed__27 = (const lean_object*)&l_main___closed__27_value;
static lean_once_cell_t l_main___closed__28_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_main___closed__28;
static lean_once_cell_t l_main___closed__29_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_main___closed__29;
static lean_once_cell_t l_main___closed__30_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_main___closed__30;
static const lean_array_object l_main___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_main___closed__31 = (const lean_object*)&l_main___closed__31_value;
static lean_once_cell_t l_main___closed__32_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_main___closed__32;
static lean_once_cell_t l_main___closed__33_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_main___closed__33;
static lean_once_cell_t l_main___closed__34_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_main___closed__34;
static const lean_array_object l_main___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_main___closed__35 = (const lean_object*)&l_main___closed__35_value;
static const lean_string_object l_main___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "module '"};
static const lean_object* l_main___closed__36 = (const lean_object*)&l_main___closed__36_value;
static const lean_string_object l_main___closed__37_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "' not found"};
static const lean_object* l_main___closed__37 = (const lean_object*)&l_main___closed__37_value;
static lean_once_cell_t l_main___closed__38_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t l_main___closed__38;
LEAN_EXPORT lean_object* l_main___boxed__const__1;
LEAN_EXPORT lean_object* l_main___boxed__const__2;
LEAN_EXPORT lean_object* _lean_main(lean_object*);
LEAN_EXPORT lean_object* l_main___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00main_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00main_spec__17(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00main_spec__6_spec__9(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00main_spec__6_spec__9___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26(lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22_spec__26(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22_spec__26___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__28(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__28___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__30(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32_spec__44(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32_spec__44___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__52(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__53(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__53___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29_spec__41(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33_spec__48(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33_spec__48___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__42_spec__56(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__42_spec__56___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__52_spec__64(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29_spec__41_spec__51(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_LeanIR_0__mkIRSigData(lean_object* v_env_1_){
_start:
{
uint8_t v___x_3_; lean_object* v___x_4_; lean_object* v___y_5_; uint8_t v___y_6_; 
v___x_3_ = 0;
v___x_4_ = lean_box(0);
lean_inc_ref(v_env_1_);
{
struct lean_results_1 _res = l_Lean_mkModuleData(v_env_1_, v___x_3_, v___x_4_);
v___y_5_ = _res.v0;
v___y_6_ = _res.v1;
}
if (v___y_6_ == 0)
{
uint8_t v_isModule_7_; lean_object* v_imports_8_; lean_object* v_constNames_9_; lean_object* v_constants_10_; lean_object* v_entries_11_; lean_object* v___x_13_; uint8_t v_isShared_14_; uint8_t v_isSharedCheck_21_; 
v_isModule_7_ = lean_ctor_get_uint8(v___y_5_, sizeof(void*)*7);
v_imports_8_ = lean_ctor_get(v___y_5_, 0);
v_constNames_9_ = lean_ctor_get(v___y_5_, 1);
v_constants_10_ = lean_ctor_get(v___y_5_, 2);
v_entries_11_ = lean_ctor_get(v___y_5_, 4);
v_isSharedCheck_21_ = !lean_is_exclusive(v___y_5_);
if (v_isSharedCheck_21_ == 0)
{
lean_object* v_unused_22_; lean_object* v_unused_23_; lean_object* v_unused_24_; 
v_unused_22_ = lean_ctor_get(v___y_5_, 6);
lean_dec(v_unused_22_);
v_unused_23_ = lean_ctor_get(v___y_5_, 5);
lean_dec(v_unused_23_);
v_unused_24_ = lean_ctor_get(v___y_5_, 3);
lean_dec(v_unused_24_);
v___x_13_ = v___y_5_;
v_isShared_14_ = v_isSharedCheck_21_;
goto v_resetjp_12_;
}
else
{
lean_inc(v_entries_11_);
lean_inc(v_constants_10_);
lean_inc(v_constNames_9_);
lean_inc(v_imports_8_);
lean_dec(v___y_5_);
v___x_13_ = lean_box(0);
v_isShared_14_ = v_isSharedCheck_21_;
goto v_resetjp_12_;
}
v_resetjp_12_:
{
uint8_t v___x_15_; lean_object* v___x_16_; lean_object* v___x_18_; 
v___x_15_ = 0;
v___x_16_ = lean_get_ir_extra_const_names(v_env_1_, v___x_3_, v___x_15_);
if (v_isShared_14_ == 0)
{
lean_ctor_set(v___x_13_, 6, v___x_4_);
lean_ctor_set(v___x_13_, 5, v___x_4_);
lean_ctor_set(v___x_13_, 3, v___x_16_);
v___x_18_ = v___x_13_;
goto v_reusejp_17_;
}
else
{
lean_object* v_reuseFailAlloc_20_; 
v_reuseFailAlloc_20_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_20_, 0, v_imports_8_);
lean_ctor_set(v_reuseFailAlloc_20_, 1, v_constNames_9_);
lean_ctor_set(v_reuseFailAlloc_20_, 2, v_constants_10_);
lean_ctor_set(v_reuseFailAlloc_20_, 3, v___x_16_);
lean_ctor_set(v_reuseFailAlloc_20_, 4, v_entries_11_);
lean_ctor_set(v_reuseFailAlloc_20_, 5, v___x_4_);
lean_ctor_set(v_reuseFailAlloc_20_, 6, v___x_4_);
lean_ctor_set_uint8(v_reuseFailAlloc_20_, sizeof(void*)*7, v_isModule_7_);
v___x_18_ = v_reuseFailAlloc_20_;
goto v_reusejp_17_;
}
v_reusejp_17_:
{
uint8_t v_tag_19_; 
v_tag_19_ = 0;
struct lean_results_1 _res = {v___x_18_, v_tag_19_};
return _res;
}
}
}
else
{
lean_dec_ref(v_env_1_);
struct lean_results_1 _res = {v___y_5_, v___y_6_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanIR_0__mkIRSigData___boxed(lean_object* v_env_25_, lean_object* v_a_26_){
_start:
{
lean_object* v_res_27_; 
{
struct lean_results_1 _res = l___private_LeanIR_0__mkIRSigData(v_env_25_);
v_res_27_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_27_, 0, _res.v0);
}
return v_res_27_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_LeanIR_0__mkIRData_spec__1_spec__1(lean_object* v_a_28_, lean_object* v_as_29_, size_t v_i_30_, size_t v_stop_31_){
_start:
{
uint8_t v___x_32_; 
v___x_32_ = lean_usize_dec_eq(v_i_30_, v_stop_31_);
if (v___x_32_ == 0)
{
lean_object* v___x_33_; uint8_t v___x_34_; 
v___x_33_ = lean_array_uget_borrowed(v_as_29_, v_i_30_);
v___x_34_ = lean_name_eq(v_a_28_, v___x_33_);
if (v___x_34_ == 0)
{
size_t v___x_35_; size_t v___x_36_; 
v___x_35_ = ((size_t)1ULL);
v___x_36_ = lean_usize_add(v_i_30_, v___x_35_);
v_i_30_ = v___x_36_;
goto _start;
}
else
{
return v___x_34_;
}
}
else
{
uint8_t v___x_38_; 
v___x_38_ = 0;
return v___x_38_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_LeanIR_0__mkIRData_spec__1_spec__1___boxed(lean_object* v_a_39_, lean_object* v_as_40_, lean_object* v_i_41_, lean_object* v_stop_42_){
_start:
{
size_t v_i_boxed_43_; size_t v_stop_boxed_44_; uint8_t v_res_45_; lean_object* v_r_46_; 
v_i_boxed_43_ = lean_unbox_usize(v_i_41_);
lean_dec(v_i_41_);
v_stop_boxed_44_ = lean_unbox_usize(v_stop_42_);
lean_dec(v_stop_42_);
v_res_45_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_LeanIR_0__mkIRData_spec__1_spec__1(v_a_39_, v_as_40_, v_i_boxed_43_, v_stop_boxed_44_);
lean_dec_ref(v_as_40_);
lean_dec(v_a_39_);
v_r_46_ = lean_box(v_res_45_);
return v_r_46_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00__private_LeanIR_0__mkIRData_spec__1(lean_object* v_as_47_, lean_object* v_a_48_){
_start:
{
lean_object* v___x_49_; lean_object* v___x_50_; uint8_t v___x_51_; 
v___x_49_ = lean_unsigned_to_nat(0u);
v___x_50_ = lean_array_get_size(v_as_47_);
v___x_51_ = lean_nat_dec_lt(v___x_49_, v___x_50_);
if (v___x_51_ == 0)
{
return v___x_51_;
}
else
{
size_t v___x_52_; size_t v___x_53_; uint8_t v___x_54_; 
v___x_52_ = ((size_t)0ULL);
v___x_53_ = lean_usize_of_nat(v___x_50_);
v___x_54_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_LeanIR_0__mkIRData_spec__1_spec__1(v_a_48_, v_as_47_, v___x_52_, v___x_53_);
return v___x_54_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00__private_LeanIR_0__mkIRData_spec__1___boxed(lean_object* v_as_55_, lean_object* v_a_56_){
_start:
{
uint8_t v_res_57_; lean_object* v_r_58_; 
v_res_57_ = l_Array_contains___at___00__private_LeanIR_0__mkIRData_spec__1(v_as_55_, v_a_56_);
lean_dec(v_a_56_);
lean_dec_ref(v_as_55_);
v_r_58_ = lean_box(v_res_57_);
return v_r_58_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_LeanIR_0__mkIRData_spec__2(lean_object* v_irExtNames_59_, lean_object* v_as_60_, size_t v_i_61_, size_t v_stop_62_, lean_object* v_b_63_){
_start:
{
lean_object* v___y_65_; uint8_t v___x_69_; 
v___x_69_ = lean_usize_dec_eq(v_i_61_, v_stop_62_);
if (v___x_69_ == 0)
{
lean_object* v___x_70_; lean_object* v_fst_71_; uint8_t v___x_72_; 
v___x_70_ = lean_array_uget_borrowed(v_as_60_, v_i_61_);
v_fst_71_ = lean_ctor_get(v___x_70_, 0);
v___x_72_ = l_Array_contains___at___00__private_LeanIR_0__mkIRData_spec__1(v_irExtNames_59_, v_fst_71_);
if (v___x_72_ == 0)
{
lean_object* v___x_73_; 
lean_inc(v___x_70_);
v___x_73_ = lean_array_push(v_b_63_, v___x_70_);
v___y_65_ = v___x_73_;
goto v___jp_64_;
}
else
{
v___y_65_ = v_b_63_;
goto v___jp_64_;
}
}
else
{
return v_b_63_;
}
v___jp_64_:
{
size_t v___x_66_; size_t v___x_67_; 
v___x_66_ = ((size_t)1ULL);
v___x_67_ = lean_usize_add(v_i_61_, v___x_66_);
v_i_61_ = v___x_67_;
v_b_63_ = v___y_65_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_LeanIR_0__mkIRData_spec__2___boxed(lean_object* v_irExtNames_74_, lean_object* v_as_75_, lean_object* v_i_76_, lean_object* v_stop_77_, lean_object* v_b_78_){
_start:
{
size_t v_i_boxed_79_; size_t v_stop_boxed_80_; lean_object* v_res_81_; 
v_i_boxed_79_ = lean_unbox_usize(v_i_76_);
lean_dec(v_i_76_);
v_stop_boxed_80_ = lean_unbox_usize(v_stop_77_);
lean_dec(v_stop_77_);
v_res_81_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_LeanIR_0__mkIRData_spec__2(v_irExtNames_74_, v_as_75_, v_i_boxed_79_, v_stop_boxed_80_, v_b_78_);
lean_dec_ref(v_as_75_);
lean_dec_ref(v_irExtNames_74_);
return v_res_81_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_LeanIR_0__mkIRData_spec__0(size_t v_sz_82_, size_t v_i_83_, lean_object* v_bs_84_){
_start:
{
uint8_t v___x_85_; 
v___x_85_ = lean_usize_dec_lt(v_i_83_, v_sz_82_);
if (v___x_85_ == 0)
{
return v_bs_84_;
}
else
{
lean_object* v_v_86_; lean_object* v_fst_87_; lean_object* v___x_88_; lean_object* v_bs_x27_89_; size_t v___x_90_; size_t v___x_91_; lean_object* v___x_92_; 
v_v_86_ = lean_array_uget_borrowed(v_bs_84_, v_i_83_);
v_fst_87_ = lean_ctor_get(v_v_86_, 0);
lean_inc(v_fst_87_);
v___x_88_ = lean_unsigned_to_nat(0u);
v_bs_x27_89_ = lean_array_uset(v_bs_84_, v_i_83_, v___x_88_);
v___x_90_ = ((size_t)1ULL);
v___x_91_ = lean_usize_add(v_i_83_, v___x_90_);
v___x_92_ = lean_array_uset(v_bs_x27_89_, v_i_83_, v_fst_87_);
v_i_83_ = v___x_91_;
v_bs_84_ = v___x_92_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_LeanIR_0__mkIRData_spec__0___boxed(lean_object* v_sz_94_, lean_object* v_i_95_, lean_object* v_bs_96_){
_start:
{
size_t v_sz_boxed_97_; size_t v_i_boxed_98_; lean_object* v_res_99_; 
v_sz_boxed_97_ = lean_unbox_usize(v_sz_94_);
lean_dec(v_sz_94_);
v_i_boxed_98_ = lean_unbox_usize(v_i_95_);
lean_dec(v_i_95_);
v_res_99_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_LeanIR_0__mkIRData_spec__0(v_sz_boxed_97_, v_i_boxed_98_, v_bs_96_);
return v_res_99_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_LeanIR_0__mkIRData(lean_object* v_env_104_){
_start:
{
lean_object* v_irEntries_106_; size_t v_sz_107_; size_t v___x_108_; lean_object* v_irExtNames_109_; uint8_t v___x_110_; lean_object* v___x_111_; lean_object* v___y_112_; uint8_t v___y_113_; 
lean_inc_ref_n(v_env_104_, 2);
v_irEntries_106_ = lean_ir_export_entries(v_env_104_);
v_sz_107_ = lean_array_size(v_irEntries_106_);
v___x_108_ = ((size_t)0ULL);
lean_inc_ref(v_irEntries_106_);
v_irExtNames_109_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_LeanIR_0__mkIRData_spec__0(v_sz_107_, v___x_108_, v_irEntries_106_);
v___x_110_ = 2;
v___x_111_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_mkModuleData(v_env_104_, v___x_110_, v___x_111_);
v___y_112_ = _res.v0;
v___y_113_ = _res.v1;
}
if (v___y_113_ == 0)
{
lean_object* v___y_115_; lean_object* v_entries_125_; lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v___x_128_; uint8_t v___x_129_; 
v_entries_125_ = lean_ctor_get(v___y_112_, 4);
lean_inc_ref(v_entries_125_);
lean_dec(v___y_112_);
v___x_126_ = lean_unsigned_to_nat(0u);
v___x_127_ = lean_array_get_size(v_entries_125_);
v___x_128_ = ((lean_object*)(l___private_LeanIR_0__mkIRData___closed__1));
v___x_129_ = lean_nat_dec_lt(v___x_126_, v___x_127_);
if (v___x_129_ == 0)
{
lean_dec_ref(v_entries_125_);
lean_dec_ref(v_irExtNames_109_);
v___y_115_ = v___x_128_;
goto v___jp_114_;
}
else
{
size_t v___x_130_; lean_object* v___x_131_; 
v___x_130_ = lean_usize_of_nat(v___x_127_);
v___x_131_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_LeanIR_0__mkIRData_spec__2(v_irExtNames_109_, v_entries_125_, v___x_108_, v___x_130_, v___x_128_);
lean_dec_ref(v_entries_125_);
lean_dec_ref(v_irExtNames_109_);
v___y_115_ = v___x_131_;
goto v___jp_114_;
}
v___jp_114_:
{
lean_object* v___x_116_; uint8_t v_isModule_117_; lean_object* v_imports_118_; lean_object* v___x_119_; uint8_t v___x_120_; lean_object* v___x_121_; lean_object* v___x_122_; lean_object* v___x_123_; uint8_t v_tag_124_; 
v___x_116_ = l_Lean_Environment_header(v_env_104_);
v_isModule_117_ = lean_ctor_get_uint8(v___x_116_, sizeof(void*)*8 + 4);
v_imports_118_ = lean_ctor_get(v___x_116_, 1);
lean_inc_ref(v_imports_118_);
lean_dec_ref(v___x_116_);
v___x_119_ = ((lean_object*)(l___private_LeanIR_0__mkIRData___closed__0));
v___x_120_ = 1;
v___x_121_ = lean_get_ir_extra_const_names(v_env_104_, v___x_110_, v___x_120_);
v___x_122_ = l_Array_append___redArg(v_irEntries_106_, v___y_115_);
lean_dec_ref(v___y_115_);
v___x_123_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v___x_123_, 0, v_imports_118_);
lean_ctor_set(v___x_123_, 1, v___x_119_);
lean_ctor_set(v___x_123_, 2, v___x_119_);
lean_ctor_set(v___x_123_, 3, v___x_121_);
lean_ctor_set(v___x_123_, 4, v___x_122_);
lean_ctor_set(v___x_123_, 5, v___x_111_);
lean_ctor_set(v___x_123_, 6, v___x_111_);
lean_ctor_set_uint8(v___x_123_, sizeof(void*)*7, v_isModule_117_);
v_tag_124_ = 0;
struct lean_results_1 _res = {v___x_123_, v_tag_124_};
return _res;
}
}
else
{
lean_dec_ref(v_irExtNames_109_);
lean_dec_ref(v_irEntries_106_);
lean_dec_ref(v_env_104_);
struct lean_results_1 _res = {v___y_112_, v___y_113_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanIR_0__mkIRData___boxed(lean_object* v_env_132_, lean_object* v_a_133_){
_start:
{
lean_object* v_res_134_; 
{
struct lean_results_1 _res = l___private_LeanIR_0__mkIRData(v_env_132_);
v_res_134_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_134_, 0, _res.v0);
}
return v_res_134_;
}
}
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00__private_LeanIR_0__setConfigOption_spec__0___redArg(lean_object* v_s_136_){
_start:
{
lean_object* v___x_137_; lean_object* v___x_138_; uint8_t v___x_139_; 
v___x_137_ = lean_string_utf8_byte_size(v_s_136_);
v___x_138_ = lean_unsigned_to_nat(2u);
v___x_139_ = lean_nat_dec_le(v___x_138_, v___x_137_);
if (v___x_139_ == 0)
{
lean_object* v___x_140_; 
lean_dec_ref(v_s_136_);
v___x_140_ = lean_box(0);
return v___x_140_;
}
else
{
lean_object* v___x_141_; lean_object* v___x_142_; uint8_t v___x_143_; 
v___x_141_ = ((lean_object*)(l_String_dropPrefix_x3f___at___00__private_LeanIR_0__setConfigOption_spec__0___redArg___closed__0));
v___x_142_ = lean_unsigned_to_nat(0u);
v___x_143_ = lean_string_memcmp(v_s_136_, v___x_141_, v___x_142_, v___x_142_, v___x_138_);
if (v___x_143_ == 0)
{
lean_object* v___x_144_; 
lean_dec_ref(v_s_136_);
v___x_144_ = lean_box(0);
return v___x_144_;
}
else
{
lean_object* v___x_145_; lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v___x_148_; 
lean_inc_ref(v_s_136_);
v___x_145_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_145_, 0, v_s_136_);
lean_ctor_set(v___x_145_, 1, v___x_142_);
lean_ctor_set(v___x_145_, 2, v___x_137_);
v___x_146_ = l_String_Slice_pos_x21(v___x_145_, v___x_138_);
lean_dec_ref_known(v___x_145_, 3);
v___x_147_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_147_, 0, v_s_136_);
lean_ctor_set(v___x_147_, 1, v___x_146_);
lean_ctor_set(v___x_147_, 2, v___x_137_);
v___x_148_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_148_, 0, v___x_147_);
return v___x_148_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00__private_LeanIR_0__setConfigOption_spec__0(lean_object* v_s_149_, lean_object* v_pat_150_){
_start:
{
lean_object* v___x_151_; 
v___x_151_ = l_String_dropPrefix_x3f___at___00__private_LeanIR_0__setConfigOption_spec__0___redArg(v_s_149_);
return v___x_151_;
}
}
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00__private_LeanIR_0__setConfigOption_spec__0___boxed(lean_object* v_s_152_, lean_object* v_pat_153_){
_start:
{
lean_object* v_res_154_; 
v_res_154_ = l_String_dropPrefix_x3f___at___00__private_LeanIR_0__setConfigOption_spec__0(v_s_152_, v_pat_153_);
lean_dec_ref(v_pat_153_);
return v_res_154_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_LeanIR_0__setConfigOption_spec__1___redArg(lean_object* v_val_155_, lean_object* v_a_156_, lean_object* v_b_157_){
_start:
{
lean_object* v_str_158_; lean_object* v_startInclusive_159_; lean_object* v_endExclusive_160_; lean_object* v___x_161_; uint8_t v_decide_162_; 
v_str_158_ = lean_ctor_get(v_val_155_, 0);
v_startInclusive_159_ = lean_ctor_get(v_val_155_, 1);
v_endExclusive_160_ = lean_ctor_get(v_val_155_, 2);
v___x_161_ = lean_nat_sub(v_endExclusive_160_, v_startInclusive_159_);
v_decide_162_ = lean_nat_dec_eq(v_a_156_, v___x_161_);
lean_dec(v___x_161_);
if (v_decide_162_ == 0)
{
lean_object* v___x_163_; uint32_t v___x_164_; uint32_t v___x_165_; uint8_t v___x_166_; 
v___x_163_ = lean_nat_add(v_startInclusive_159_, v_a_156_);
v___x_164_ = lean_string_utf8_get_fast(v_str_158_, v___x_163_);
v___x_165_ = 61;
v___x_166_ = lean_uint32_dec_eq(v___x_164_, v___x_165_);
if (v___x_166_ == 0)
{
lean_object* v___x_167_; lean_object* v___x_168_; lean_object* v___x_169_; 
lean_dec(v_a_156_);
v___x_167_ = lean_box(0);
v___x_168_ = lean_string_utf8_next_fast(v_str_158_, v___x_163_);
lean_dec(v___x_163_);
v___x_169_ = lean_nat_sub(v___x_168_, v_startInclusive_159_);
v_a_156_ = v___x_169_;
v_b_157_ = v___x_167_;
goto _start;
}
else
{
lean_object* v___x_171_; 
lean_dec(v___x_163_);
v___x_171_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_171_, 0, v_a_156_);
return v___x_171_;
}
}
else
{
lean_dec(v_a_156_);
lean_inc(v_b_157_);
return v_b_157_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_LeanIR_0__setConfigOption_spec__1___redArg___boxed(lean_object* v_val_172_, lean_object* v_a_173_, lean_object* v_b_174_){
_start:
{
lean_object* v_res_175_; 
v_res_175_ = l_WellFounded_opaqueFix_u2083___at___00__private_LeanIR_0__setConfigOption_spec__1___redArg(v_val_172_, v_a_173_, v_b_174_);
lean_dec(v_b_174_);
lean_dec_ref(v_val_172_);
return v_res_175_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_LeanIR_0__setConfigOption(lean_object* v_opts_183_, lean_object* v_arg_184_){
_start:
{
lean_object* v___x_186_; 
lean_inc_ref(v_arg_184_);
v___x_186_ = l_String_dropPrefix_x3f___at___00__private_LeanIR_0__setConfigOption_spec__0___redArg(v_arg_184_);
if (lean_obj_tag(v___x_186_) == 1)
{
lean_object* v_val_187_; lean_object* v___x_189_; uint8_t v_isShared_190_; uint8_t v_isSharedCheck_237_; 
lean_dec_ref(v_arg_184_);
v_val_187_ = lean_ctor_get(v___x_186_, 0);
v_isSharedCheck_237_ = !lean_is_exclusive(v___x_186_);
if (v_isSharedCheck_237_ == 0)
{
v___x_189_ = v___x_186_;
v_isShared_190_ = v_isSharedCheck_237_;
goto v_resetjp_188_;
}
else
{
lean_inc(v_val_187_);
lean_dec(v___x_186_);
v___x_189_ = lean_box(0);
v_isShared_190_ = v_isSharedCheck_237_;
goto v_resetjp_188_;
}
v_resetjp_188_:
{
lean_object* v___y_192_; lean_object* v_searcher_230_; lean_object* v___x_231_; lean_object* v___x_232_; 
v_searcher_230_ = lean_unsigned_to_nat(0u);
v___x_231_ = lean_box(0);
v___x_232_ = l_WellFounded_opaqueFix_u2083___at___00__private_LeanIR_0__setConfigOption_spec__1___redArg(v_val_187_, v_searcher_230_, v___x_231_);
if (!lean_is_scalar(v___x_232_))
{
lean_object* v_val_236_; 
v_val_236_ = lean_ctor_get(v___x_232_, 0);
lean_inc(v_val_236_);
lean_dec_ref_known(v___x_232_, 1);
v___y_192_ = v_val_236_;
goto v___jp_191_;
}
else
{
lean_object* v_startInclusive_233_; lean_object* v_endExclusive_234_; lean_object* v___x_235_; 
v_startInclusive_233_ = lean_ctor_get(v_val_187_, 1);
v_endExclusive_234_ = lean_ctor_get(v_val_187_, 2);
v___x_235_ = lean_nat_sub(v_endExclusive_234_, v_startInclusive_233_);
v___y_192_ = v___x_235_;
goto v___jp_191_;
}
v___jp_191_:
{
lean_object* v_str_193_; lean_object* v_startInclusive_194_; lean_object* v_endExclusive_195_; lean_object* v___x_197_; uint8_t v_isShared_198_; uint8_t v_isSharedCheck_229_; 
v_str_193_ = lean_ctor_get(v_val_187_, 0);
v_startInclusive_194_ = lean_ctor_get(v_val_187_, 1);
v_endExclusive_195_ = lean_ctor_get(v_val_187_, 2);
v_isSharedCheck_229_ = !lean_is_exclusive(v_val_187_);
if (v_isSharedCheck_229_ == 0)
{
v___x_197_ = v_val_187_;
v_isShared_198_ = v_isSharedCheck_229_;
goto v_resetjp_196_;
}
else
{
lean_inc(v_endExclusive_195_);
lean_inc(v_startInclusive_194_);
lean_inc(v_str_193_);
lean_dec(v_val_187_);
v___x_197_ = lean_box(0);
v_isShared_198_ = v_isSharedCheck_229_;
goto v_resetjp_196_;
}
v_resetjp_196_:
{
lean_object* v___x_199_; uint8_t v_decide_200_; 
v___x_199_ = lean_nat_sub(v_endExclusive_195_, v_startInclusive_194_);
v_decide_200_ = lean_nat_dec_eq(v___y_192_, v___x_199_);
lean_dec(v___x_199_);
if (v_decide_200_ == 0)
{
lean_object* v___x_201_; lean_object* v___x_203_; 
v___x_201_ = lean_nat_add(v_startInclusive_194_, v___y_192_);
lean_dec(v___y_192_);
lean_inc(v___x_201_);
lean_inc(v_startInclusive_194_);
lean_inc_ref(v_str_193_);
if (v_isShared_198_ == 0)
{
lean_ctor_set(v___x_197_, 2, v___x_201_);
v___x_203_ = v___x_197_;
goto v_reusejp_202_;
}
else
{
lean_object* v_reuseFailAlloc_226_; 
v_reuseFailAlloc_226_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_226_, 0, v_str_193_);
lean_ctor_set(v_reuseFailAlloc_226_, 1, v_startInclusive_194_);
lean_ctor_set(v_reuseFailAlloc_226_, 2, v___x_201_);
v___x_203_ = v_reuseFailAlloc_226_;
goto v_reusejp_202_;
}
v_reusejp_202_:
{
lean_object* v_name_204_; lean_object* v___x_205_; lean_object* v___x_206_; lean_object* v___x_207_; lean_object* v_val_208_; lean_object* v___y_209_; uint8_t v___y_210_; 
v_name_204_ = l_String_Slice_toName(v___x_203_);
lean_dec_ref(v___x_203_);
v___x_205_ = lean_string_utf8_next_fast(v_str_193_, v___x_201_);
lean_dec(v___x_201_);
v___x_206_ = lean_nat_sub(v___x_205_, v_startInclusive_194_);
v___x_207_ = lean_nat_add(v_startInclusive_194_, v___x_206_);
lean_dec(v___x_206_);
lean_dec(v_startInclusive_194_);
v_val_208_ = lean_string_utf8_extract_fast(v_str_193_, v___x_207_, v_endExclusive_195_);
lean_dec(v_endExclusive_195_);
lean_dec(v___x_207_);
lean_dec_ref(v_str_193_);
{
struct lean_results_1 _res = l_Lean_getOptionDecls();
v___y_209_ = _res.v0;
v___y_210_ = _res.v1;
}
if (v___y_210_ == 0)
{
lean_object* v___x_211_; 
v___x_211_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___y_209_, v_name_204_);
lean_dec(v___y_209_);
if (lean_obj_tag(v___x_211_) == 1)
{
lean_object* v_val_212_; 
lean_del_object(v___x_189_);
v_val_212_ = lean_ctor_get(v___x_211_, 0);
lean_inc(v_val_212_);
lean_dec_ref_known(v___x_211_, 1);
return l_Lean_Language_Lean_setOption(v_opts_183_, v_val_212_, v_name_204_, v_val_208_);
}
else
{
lean_object* v___x_215_; uint8_t v___x_216_; lean_object* v___x_217_; lean_object* v___x_218_; lean_object* v___x_219_; lean_object* v___x_220_; lean_object* v___x_222_; 
lean_dec(v___x_211_);
lean_dec_ref(v_val_208_);
lean_dec_ref(v_opts_183_);
v___x_215_ = ((lean_object*)(l___private_LeanIR_0__setConfigOption___closed__0));
v___x_216_ = 1;
v___x_217_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_204_, v___x_216_);
v___x_218_ = lean_string_append(v___x_215_, v___x_217_);
lean_dec_ref(v___x_217_);
v___x_219_ = ((lean_object*)(l___private_LeanIR_0__setConfigOption___closed__1));
v___x_220_ = lean_string_append(v___x_218_, v___x_219_);
if (v_isShared_190_ == 0)
{
lean_ctor_set_tag(v___x_189_, 18);
lean_ctor_set(v___x_189_, 0, v___x_220_);
v___x_222_ = v___x_189_;
goto v_reusejp_221_;
}
else
{
lean_object* v_reuseFailAlloc_224_; 
v_reuseFailAlloc_224_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_224_, 0, v___x_220_);
v___x_222_ = v_reuseFailAlloc_224_;
goto v_reusejp_221_;
}
v_reusejp_221_:
{
uint8_t v_tag_223_; 
v_tag_223_ = 1;
struct lean_results_1 _res = {v___x_222_, v_tag_223_};
return _res;
}
}
}
else
{
uint8_t v_tag_225_; 
lean_dec_ref(v_val_208_);
lean_dec(v_name_204_);
lean_del_object(v___x_189_);
lean_dec_ref(v_opts_183_);
v_tag_225_ = 1;
struct lean_results_1 _res = {v___y_209_, v_tag_225_};
return _res;
}
}
}
else
{
lean_object* v___x_227_; uint8_t v_tag_228_; 
lean_del_object(v___x_197_);
lean_dec(v_endExclusive_195_);
lean_dec(v_startInclusive_194_);
lean_dec_ref(v_str_193_);
lean_dec(v___y_192_);
lean_del_object(v___x_189_);
lean_dec_ref(v_opts_183_);
v___x_227_ = ((lean_object*)(l___private_LeanIR_0__setConfigOption___closed__3));
v_tag_228_ = 1;
struct lean_results_1 _res = {v___x_227_, v_tag_228_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_238_; lean_object* v___x_239_; lean_object* v___x_240_; lean_object* v___x_241_; lean_object* v___x_242_; uint8_t v_tag_243_; 
lean_dec(v___x_186_);
lean_dec_ref(v_opts_183_);
v___x_238_ = ((lean_object*)(l___private_LeanIR_0__setConfigOption___closed__4));
v___x_239_ = lean_string_append(v___x_238_, v_arg_184_);
lean_dec_ref(v_arg_184_);
v___x_240_ = ((lean_object*)(l___private_LeanIR_0__setConfigOption___closed__5));
v___x_241_ = lean_string_append(v___x_239_, v___x_240_);
v___x_242_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_242_, 0, v___x_241_);
v_tag_243_ = 1;
struct lean_results_1 _res = {v___x_242_, v_tag_243_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanIR_0__setConfigOption___boxed(lean_object* v_opts_244_, lean_object* v_arg_245_, lean_object* v_a_246_){
_start:
{
lean_object* v_res_247_; 
{
struct lean_results_1 _res = l___private_LeanIR_0__setConfigOption(v_opts_244_, v_arg_245_);
v_res_247_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_247_, 0, _res.v0);
}
return v_res_247_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_LeanIR_0__setConfigOption_spec__1(lean_object* v_val_248_, lean_object* v_inst_249_, lean_object* v_R_250_, lean_object* v_a_251_, lean_object* v_b_252_, lean_object* v_c_253_){
_start:
{
lean_object* v___x_254_; 
v___x_254_ = l_WellFounded_opaqueFix_u2083___at___00__private_LeanIR_0__setConfigOption_spec__1___redArg(v_val_248_, v_a_251_, v_b_252_);
return v___x_254_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_LeanIR_0__setConfigOption_spec__1___boxed(lean_object* v_val_255_, lean_object* v_inst_256_, lean_object* v_R_257_, lean_object* v_a_258_, lean_object* v_b_259_, lean_object* v_c_260_){
_start:
{
lean_object* v_res_261_; 
v_res_261_ = l_WellFounded_opaqueFix_u2083___at___00__private_LeanIR_0__setConfigOption_spec__1(v_val_255_, v_inst_256_, v_R_257_, v_a_258_, v_b_259_, v_c_260_);
lean_dec(v_b_259_);
lean_dec_ref(v_val_255_);
return v_res_261_;
}
}
LEAN_EXPORT lean_object* l_main___elam__0___redArg___lam__0(lean_object* v___x_262_, lean_object* v_x_263_){
_start:
{
lean_inc_ref(v___x_262_);
return v___x_262_;
}
}
LEAN_EXPORT lean_object* l_main___elam__0___redArg___lam__0___boxed(lean_object* v___x_264_, lean_object* v_x_265_){
_start:
{
lean_object* v_res_266_; 
v_res_266_ = l_main___elam__0___redArg___lam__0(v___x_264_, v_x_265_);
lean_dec_ref(v_x_265_);
lean_dec_ref(v___x_264_);
return v_res_266_;
}
}
LEAN_EXPORT struct lean_results_1 l_main___elam__0___redArg(lean_object* v___x_267_, uint8_t v___x_268_, lean_object* v_inst_269_, lean_object* v_ext_270_, lean_object* v_env_271_){
_start:
{
lean_object* v_toEnvExtension_273_; lean_object* v_addImportedFn_274_; lean_object* v_asyncMode_275_; lean_object* v___x_276_; lean_object* v___x_277_; lean_object* v_importedEntries_278_; lean_object* v___x_280_; uint8_t v_isShared_281_; uint8_t v_isSharedCheck_297_; 
v_toEnvExtension_273_ = lean_ctor_get(v_ext_270_, 0);
lean_inc_ref(v_toEnvExtension_273_);
v_addImportedFn_274_ = lean_ctor_get(v_ext_270_, 2);
lean_inc_ref(v_addImportedFn_274_);
lean_dec_ref(v_ext_270_);
v_asyncMode_275_ = lean_ctor_get(v_toEnvExtension_273_, 2);
v___x_276_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v_inst_269_);
v___x_277_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_276_, v_toEnvExtension_273_, v_env_271_, v_asyncMode_275_, v___x_267_, v___x_268_);
lean_dec_ref(v___x_276_);
v_importedEntries_278_ = lean_ctor_get(v___x_277_, 0);
v_isSharedCheck_297_ = !lean_is_exclusive(v___x_277_);
if (v_isSharedCheck_297_ == 0)
{
lean_object* v_unused_298_; 
v_unused_298_ = lean_ctor_get(v___x_277_, 1);
lean_dec(v_unused_298_);
v___x_280_ = v___x_277_;
v_isShared_281_ = v_isSharedCheck_297_;
goto v_resetjp_279_;
}
else
{
lean_inc(v_importedEntries_278_);
lean_dec(v___x_277_);
v___x_280_ = lean_box(0);
v_isShared_281_ = v_isSharedCheck_297_;
goto v_resetjp_279_;
}
v_resetjp_279_:
{
lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v___x_284_; 
v___x_282_ = l_Lean_Options_empty;
lean_inc_ref(v_env_271_);
v___x_283_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_283_, 0, v_env_271_);
lean_ctor_set(v___x_283_, 1, v___x_282_);
lean_inc_ref(v_importedEntries_278_);
v___x_284_ = lean_apply_3(v_addImportedFn_274_, v_importedEntries_278_, v___x_283_, lean_box(0));
if (lean_ptr_tag(v___x_284_) == 0)
{
lean_object* v_a_285_; lean_object* v___x_287_; 
v_a_285_ = lean_ctor_get(v___x_284_, 0);
lean_inc(v_a_285_);
lean_dec_ref_known(v___x_284_, 1);
if (v_isShared_281_ == 0)
{
lean_ctor_set(v___x_280_, 1, v_a_285_);
v___x_287_ = v___x_280_;
goto v_reusejp_286_;
}
else
{
lean_object* v_reuseFailAlloc_294_; 
v_reuseFailAlloc_294_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_294_, 0, v_importedEntries_278_);
lean_ctor_set(v_reuseFailAlloc_294_, 1, v_a_285_);
v___x_287_ = v_reuseFailAlloc_294_;
goto v_reusejp_286_;
}
v_reusejp_286_:
{
lean_object* v___f_288_; lean_object* v___x_289_; lean_object* v___x_290_; uint8_t v___x_291_; lean_object* v___x_292_; uint8_t v_tag_293_; 
v___f_288_ = lean_alloc_closure((void*)(l_main___elam__0___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_288_, 0, v___x_287_);
v___x_289_ = lean_box(0);
v___x_290_ = lean_box(0);
v___x_291_ = 1;
v___x_292_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore___redArg(v_toEnvExtension_273_, v_env_271_, v___f_288_, v___x_289_, v___x_290_, v___x_291_);
v_tag_293_ = 0;
struct lean_results_1 _res = {v___x_292_, v_tag_293_};
return _res;
}
}
else
{
lean_object* v_a_295_; uint8_t v_tag_296_; 
lean_del_object(v___x_280_);
lean_dec_ref(v_importedEntries_278_);
lean_dec_ref(v_toEnvExtension_273_);
lean_dec_ref(v_env_271_);
v_a_295_ = lean_ctor_get(v___x_284_, 0);
lean_inc(v_a_295_);
lean_dec_ref_known(v___x_284_, 1);
v_tag_296_ = 1;
struct lean_results_1 _res = {v_a_295_, v_tag_296_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_main___elam__0___redArg___boxed(lean_object* v___x_299_, lean_object* v___x_300_, lean_object* v_inst_301_, lean_object* v_ext_302_, lean_object* v_env_303_, lean_object* v___y_304_){
_start:
{
uint8_t v___x_34256__boxed_305_; lean_object* v_res_306_; 
v___x_34256__boxed_305_ = lean_unbox(v___x_300_);
{
struct lean_results_1 _res = l_main___elam__0___redArg(v___x_299_, v___x_34256__boxed_305_, v_inst_301_, v_ext_302_, v_env_303_);
v_res_306_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_306_, 0, _res.v0);
}
return v_res_306_;
}
}
LEAN_EXPORT struct lean_results_1 l_main___elam__0(lean_object* v___x_307_, uint8_t v___x_308_, lean_object* v_00_u03b1_309_, lean_object* v_00_u03b2_310_, lean_object* v_00_u03c3_311_, lean_object* v_inst_312_, lean_object* v_ext_313_, lean_object* v_env_314_){
_start:
{
return l_main___elam__0___redArg(v___x_307_, v___x_308_, v_inst_312_, v_ext_313_, v_env_314_);
}
}
LEAN_EXPORT lean_object* l_main___elam__0___boxed(lean_object* v___x_318_, lean_object* v___x_319_, lean_object* v_00_u03b1_320_, lean_object* v_00_u03b2_321_, lean_object* v_00_u03c3_322_, lean_object* v_inst_323_, lean_object* v_ext_324_, lean_object* v_env_325_, lean_object* v___y_326_){
_start:
{
uint8_t v___x_34314__boxed_327_; lean_object* v_res_328_; 
v___x_34314__boxed_327_ = lean_unbox(v___x_319_);
{
struct lean_results_1 _res = l_main___elam__0(v___x_318_, v___x_34314__boxed_327_, v_00_u03b1_320_, v_00_u03b2_321_, v_00_u03c3_322_, v_inst_323_, v_ext_324_, v_env_325_);
v_res_328_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_328_, 0, _res.v0);
}
return v_res_328_;
}
}
static lean_object* _init_l_panic___at___00main_spec__7___closed__0(void){
_start:
{
lean_object* v___x_329_; lean_object* v___x_330_; 
v___x_329_ = l_instInhabitedError;
v___x_330_ = lean_alloc_closure((void*)(l_instInhabitedEIO___aux__1___boxed), 4, 3);
lean_closure_set(v___x_330_, 0, lean_box(0));
lean_closure_set(v___x_330_, 1, lean_box(0));
lean_closure_set(v___x_330_, 2, v___x_329_);
return v___x_330_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00main_spec__7(lean_object* v_msg_331_){
_start:
{
lean_object* v___x_333_; lean_object* v___x_19785__overap_334_; lean_object* v___x_335_; 
v___x_333_ = lean_obj_once(&l_panic___at___00main_spec__7___closed__0, &l_panic___at___00main_spec__7___closed__0_once, _init_l_panic___at___00main_spec__7___closed__0);
v___x_19785__overap_334_ = lean_panic_fn_borrowed(v___x_333_, v_msg_331_);
v___x_335_ = lean_apply_1(v___x_19785__overap_334_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_335_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_335_);
lean_dec_ref(v___x_335_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00main_spec__7___boxed(lean_object* v_msg_336_, lean_object* v___y_337_){
_start:
{
lean_object* v_res_338_; 
{
struct lean_results_1 _res = l_panic___at___00main_spec__7(v_msg_336_);
v_res_338_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_338_, 0, _res.v0);
}
return v_res_338_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00main_spec__10(lean_object* v_opts_339_, lean_object* v_opt_340_){
_start:
{
lean_object* v_name_341_; lean_object* v_defValue_342_; lean_object* v_map_343_; lean_object* v___x_344_; 
v_name_341_ = lean_ctor_get(v_opt_340_, 0);
v_defValue_342_ = lean_ctor_get(v_opt_340_, 1);
v_map_343_ = lean_ctor_get(v_opts_339_, 0);
v___x_344_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_343_, v_name_341_);
if (!lean_is_scalar(v___x_344_))
{
lean_object* v_val_345_; 
v_val_345_ = lean_ctor_get(v___x_344_, 0);
lean_inc(v_val_345_);
lean_dec_ref_known(v___x_344_, 1);
if (lean_obj_tag(v_val_345_) == 3)
{
lean_object* v_v_346_; 
v_v_346_ = lean_ctor_get(v_val_345_, 0);
lean_inc(v_v_346_);
lean_dec_ref_known(v_val_345_, 1);
return v_v_346_;
}
else
{
lean_dec(v_val_345_);
lean_inc(v_defValue_342_);
return v_defValue_342_;
}
}
else
{
lean_inc(v_defValue_342_);
return v_defValue_342_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00main_spec__10___boxed(lean_object* v_opts_347_, lean_object* v_opt_348_){
_start:
{
lean_object* v_res_349_; 
v_res_349_ = l_Lean_Option_get___at___00main_spec__10(v_opts_347_, v_opt_348_);
lean_dec_ref(v_opt_348_);
lean_dec_ref(v_opts_347_);
return v_res_349_;
}
}
LEAN_EXPORT lean_object* l_main___lam__0(lean_object* v_package_x3f_350_, lean_object* v_ps_351_){
_start:
{
lean_object* v_importedEntries_352_; lean_object* v___x_354_; uint8_t v_isShared_355_; uint8_t v_isSharedCheck_359_; 
v_importedEntries_352_ = lean_ctor_get(v_ps_351_, 0);
v_isSharedCheck_359_ = !lean_is_exclusive(v_ps_351_);
if (v_isSharedCheck_359_ == 0)
{
lean_object* v_unused_360_; 
v_unused_360_ = lean_ctor_get(v_ps_351_, 1);
lean_dec(v_unused_360_);
v___x_354_ = v_ps_351_;
v_isShared_355_ = v_isSharedCheck_359_;
goto v_resetjp_353_;
}
else
{
lean_inc(v_importedEntries_352_);
lean_dec(v_ps_351_);
v___x_354_ = lean_box(0);
v_isShared_355_ = v_isSharedCheck_359_;
goto v_resetjp_353_;
}
v_resetjp_353_:
{
lean_object* v___x_357_; 
if (v_isShared_355_ == 0)
{
lean_ctor_set(v___x_354_, 1, v_package_x3f_350_);
v___x_357_ = v___x_354_;
goto v_reusejp_356_;
}
else
{
lean_object* v_reuseFailAlloc_358_; 
v_reuseFailAlloc_358_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_358_, 0, v_importedEntries_352_);
lean_ctor_set(v_reuseFailAlloc_358_, 1, v_package_x3f_350_);
v___x_357_ = v_reuseFailAlloc_358_;
goto v_reusejp_356_;
}
v_reusejp_356_:
{
return v___x_357_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_modify___at___00Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00main_spec__6_spec__10(lean_object* v_a_361_, lean_object* v_x_362_){
_start:
{
if (!lean_is_scalar(v_x_362_))
{
lean_object* v_key_363_; lean_object* v_value_364_; lean_object* v_tail_365_; lean_object* v___x_367_; uint8_t v_isShared_368_; uint8_t v_isSharedCheck_398_; 
v_key_363_ = lean_ctor_get(v_x_362_, 0);
v_value_364_ = lean_ctor_get(v_x_362_, 1);
v_tail_365_ = lean_ctor_get(v_x_362_, 2);
v_isSharedCheck_398_ = !lean_is_exclusive(v_x_362_);
if (v_isSharedCheck_398_ == 0)
{
v___x_367_ = v_x_362_;
v_isShared_368_ = v_isSharedCheck_398_;
goto v_resetjp_366_;
}
else
{
lean_inc(v_tail_365_);
lean_inc(v_value_364_);
lean_inc(v_key_363_);
lean_dec(v_x_362_);
v___x_367_ = lean_box(0);
v_isShared_368_ = v_isSharedCheck_398_;
goto v_resetjp_366_;
}
v_resetjp_366_:
{
uint8_t v___x_369_; 
v___x_369_ = lean_name_eq(v_key_363_, v_a_361_);
if (v___x_369_ == 0)
{
lean_object* v___x_370_; lean_object* v___x_372_; 
v___x_370_ = l_Std_DHashMap_Internal_AssocList_Const_modify___at___00Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00main_spec__6_spec__10(v_a_361_, v_tail_365_);
if (v_isShared_368_ == 0)
{
lean_ctor_set(v___x_367_, 2, v___x_370_);
v___x_372_ = v___x_367_;
goto v_reusejp_371_;
}
else
{
lean_object* v_reuseFailAlloc_373_; 
v_reuseFailAlloc_373_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_373_, 0, v_key_363_);
lean_ctor_set(v_reuseFailAlloc_373_, 1, v_value_364_);
lean_ctor_set(v_reuseFailAlloc_373_, 2, v___x_370_);
v___x_372_ = v_reuseFailAlloc_373_;
goto v_reusejp_371_;
}
v_reusejp_371_:
{
return v___x_372_;
}
}
else
{
lean_object* v_toEffectiveImport_374_; lean_object* v_parts_375_; lean_object* v_irParts_376_; uint8_t v_needsIRTrans_377_; lean_object* v___x_379_; uint8_t v_isShared_380_; uint8_t v_isSharedCheck_397_; 
lean_dec(v_key_363_);
v_toEffectiveImport_374_ = lean_ctor_get(v_value_364_, 0);
v_parts_375_ = lean_ctor_get(v_value_364_, 1);
v_irParts_376_ = lean_ctor_get(v_value_364_, 2);
v_needsIRTrans_377_ = lean_ctor_get_uint8(v_value_364_, sizeof(void*)*3);
v_isSharedCheck_397_ = !lean_is_exclusive(v_value_364_);
if (v_isSharedCheck_397_ == 0)
{
v___x_379_ = v_value_364_;
v_isShared_380_ = v_isSharedCheck_397_;
goto v_resetjp_378_;
}
else
{
lean_inc(v_irParts_376_);
lean_inc(v_parts_375_);
lean_inc(v_toEffectiveImport_374_);
lean_dec(v_value_364_);
v___x_379_ = lean_box(0);
v_isShared_380_ = v_isSharedCheck_397_;
goto v_resetjp_378_;
}
v_resetjp_378_:
{
lean_object* v_toImport_381_; uint8_t v_hasData_382_; lean_object* v___x_384_; uint8_t v_isShared_385_; uint8_t v_isSharedCheck_396_; 
v_toImport_381_ = lean_ctor_get(v_toEffectiveImport_374_, 0);
v_hasData_382_ = lean_ctor_get_uint8(v_toEffectiveImport_374_, sizeof(void*)*1 + 1);
v_isSharedCheck_396_ = !lean_is_exclusive(v_toEffectiveImport_374_);
if (v_isSharedCheck_396_ == 0)
{
v___x_384_ = v_toEffectiveImport_374_;
v_isShared_385_ = v_isSharedCheck_396_;
goto v_resetjp_383_;
}
else
{
lean_inc(v_toImport_381_);
lean_dec(v_toEffectiveImport_374_);
v___x_384_ = lean_box(0);
v_isShared_385_ = v_isSharedCheck_396_;
goto v_resetjp_383_;
}
v_resetjp_383_:
{
uint8_t v___x_386_; lean_object* v___x_388_; 
v___x_386_ = 0;
if (v_isShared_385_ == 0)
{
v___x_388_ = v___x_384_;
goto v_reusejp_387_;
}
else
{
lean_object* v_reuseFailAlloc_395_; 
v_reuseFailAlloc_395_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v_reuseFailAlloc_395_, 0, v_toImport_381_);
lean_ctor_set_uint8(v_reuseFailAlloc_395_, sizeof(void*)*1 + 1, v_hasData_382_);
v___x_388_ = v_reuseFailAlloc_395_;
goto v_reusejp_387_;
}
v_reusejp_387_:
{
lean_object* v___x_390_; 
lean_ctor_set_uint8(v___x_388_, sizeof(void*)*1, v___x_386_);
if (v_isShared_380_ == 0)
{
lean_ctor_set(v___x_379_, 0, v___x_388_);
v___x_390_ = v___x_379_;
goto v_reusejp_389_;
}
else
{
lean_object* v_reuseFailAlloc_394_; 
v_reuseFailAlloc_394_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_394_, 0, v___x_388_);
lean_ctor_set(v_reuseFailAlloc_394_, 1, v_parts_375_);
lean_ctor_set(v_reuseFailAlloc_394_, 2, v_irParts_376_);
lean_ctor_set_uint8(v_reuseFailAlloc_394_, sizeof(void*)*3, v_needsIRTrans_377_);
v___x_390_ = v_reuseFailAlloc_394_;
goto v_reusejp_389_;
}
v_reusejp_389_:
{
lean_object* v___x_392_; 
if (v_isShared_368_ == 0)
{
lean_ctor_set(v___x_367_, 1, v___x_390_);
lean_ctor_set(v___x_367_, 0, v_a_361_);
v___x_392_ = v___x_367_;
goto v_reusejp_391_;
}
else
{
lean_object* v_reuseFailAlloc_393_; 
v_reuseFailAlloc_393_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_393_, 0, v_a_361_);
lean_ctor_set(v_reuseFailAlloc_393_, 1, v___x_390_);
lean_ctor_set(v_reuseFailAlloc_393_, 2, v_tail_365_);
v___x_392_ = v_reuseFailAlloc_393_;
goto v_reusejp_391_;
}
v_reusejp_391_:
{
return v___x_392_;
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
lean_dec(v_a_361_);
return v_x_362_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00main_spec__6_spec__9___redArg(lean_object* v_a_399_, lean_object* v_x_400_){
_start:
{
if (!lean_is_scalar(v_x_400_))
{
lean_object* v_key_402_; lean_object* v_tail_403_; uint8_t v___x_404_; 
v_key_402_ = lean_ctor_get(v_x_400_, 0);
v_tail_403_ = lean_ctor_get(v_x_400_, 2);
v___x_404_ = lean_name_eq(v_key_402_, v_a_399_);
if (v___x_404_ == 0)
{
v_x_400_ = v_tail_403_;
goto _start;
}
else
{
return v___x_404_;
}
}
else
{
uint8_t v___x_401_; 
v___x_401_ = 0;
return v___x_401_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00main_spec__6_spec__9___redArg___boxed(lean_object* v_a_406_, lean_object* v_x_407_){
_start:
{
uint8_t v_res_408_; lean_object* v_r_409_; 
v_res_408_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00main_spec__6_spec__9___redArg(v_a_406_, v_x_407_);
lean_dec(v_x_407_);
lean_dec(v_a_406_);
v_r_409_ = lean_box(v_res_408_);
return v_r_409_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00main_spec__6(lean_object* v_m_410_, lean_object* v_a_411_){
_start:
{
lean_object* v_size_412_; lean_object* v_buckets_413_; lean_object* v___x_414_; uint64_t v___y_416_; 
v_size_412_ = lean_ctor_get(v_m_410_, 0);
v_buckets_413_ = lean_ctor_get(v_m_410_, 1);
v___x_414_ = lean_array_get_size(v_buckets_413_);
if (lean_obj_tag(v_a_411_) == 0)
{
uint64_t v___x_443_; 
v___x_443_ = 1723ULL;
v___y_416_ = v___x_443_;
goto v___jp_415_;
}
else
{
uint64_t v_hash_444_; 
v_hash_444_ = lean_ctor_get_uint64(v_a_411_, sizeof(void*)*2);
v___y_416_ = v_hash_444_;
goto v___jp_415_;
}
v___jp_415_:
{
uint64_t v___x_417_; uint64_t v___x_418_; uint64_t v_fold_419_; uint64_t v___x_420_; uint64_t v___x_421_; uint64_t v___x_422_; size_t v___x_423_; size_t v___x_424_; size_t v___x_425_; size_t v___x_426_; size_t v___x_427_; lean_object* v_bucket_428_; uint8_t v___x_429_; 
v___x_417_ = 32ULL;
v___x_418_ = lean_uint64_shift_right(v___y_416_, v___x_417_);
v_fold_419_ = lean_uint64_xor(v___y_416_, v___x_418_);
v___x_420_ = 16ULL;
v___x_421_ = lean_uint64_shift_right(v_fold_419_, v___x_420_);
v___x_422_ = lean_uint64_xor(v_fold_419_, v___x_421_);
v___x_423_ = lean_uint64_to_usize(v___x_422_);
v___x_424_ = lean_usize_of_nat(v___x_414_);
v___x_425_ = ((size_t)1ULL);
v___x_426_ = lean_usize_sub(v___x_424_, v___x_425_);
v___x_427_ = lean_usize_land(v___x_423_, v___x_426_);
v_bucket_428_ = lean_array_uget_borrowed(v_buckets_413_, v___x_427_);
v___x_429_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00main_spec__6_spec__9___redArg(v_a_411_, v_bucket_428_);
if (v___x_429_ == 0)
{
lean_dec(v_a_411_);
return v_m_410_;
}
else
{
lean_object* v___x_431_; uint8_t v_isShared_432_; uint8_t v_isSharedCheck_440_; 
lean_inc(v_bucket_428_);
lean_inc_ref(v_buckets_413_);
lean_inc(v_size_412_);
v_isSharedCheck_440_ = !lean_is_exclusive(v_m_410_);
if (v_isSharedCheck_440_ == 0)
{
lean_object* v_unused_441_; lean_object* v_unused_442_; 
v_unused_441_ = lean_ctor_get(v_m_410_, 1);
lean_dec(v_unused_441_);
v_unused_442_ = lean_ctor_get(v_m_410_, 0);
lean_dec(v_unused_442_);
v___x_431_ = v_m_410_;
v_isShared_432_ = v_isSharedCheck_440_;
goto v_resetjp_430_;
}
else
{
lean_dec(v_m_410_);
v___x_431_ = lean_box(0);
v_isShared_432_ = v_isSharedCheck_440_;
goto v_resetjp_430_;
}
v_resetjp_430_:
{
lean_object* v___x_433_; lean_object* v_buckets_434_; lean_object* v_bucket_435_; lean_object* v___x_436_; lean_object* v___x_438_; 
v___x_433_ = lean_box(0);
v_buckets_434_ = lean_array_uset(v_buckets_413_, v___x_427_, v___x_433_);
v_bucket_435_ = l_Std_DHashMap_Internal_AssocList_Const_modify___at___00Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00main_spec__6_spec__10(v_a_411_, v_bucket_428_);
v___x_436_ = lean_array_uset(v_buckets_434_, v___x_427_, v_bucket_435_);
if (v_isShared_432_ == 0)
{
lean_ctor_set(v___x_431_, 1, v___x_436_);
v___x_438_ = v___x_431_;
goto v_reusejp_437_;
}
else
{
lean_object* v_reuseFailAlloc_439_; 
v_reuseFailAlloc_439_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_439_, 0, v_size_412_);
lean_ctor_set(v_reuseFailAlloc_439_, 1, v___x_436_);
v___x_438_ = v_reuseFailAlloc_439_;
goto v_reusejp_437_;
}
v_reusejp_437_:
{
return v___x_438_;
}
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_main___lam__1(lean_object* v___x_445_, lean_object* v___x_446_, uint8_t v___x_447_, lean_object* v_importArts_448_, uint8_t v___y_449_, uint8_t v___x_450_, uint8_t v___x_451_, lean_object* v_name_452_, lean_object* v___x_453_){
_start:
{
lean_object* v___x_455_; lean_object* v___y_456_; uint8_t v___y_457_; 
v___x_455_ = lean_st_mk_ref(v___x_445_);
{
struct lean_results_1 _res = l_Lean_importModulesCore(v___x_446_, v___x_447_, v_importArts_448_, v___y_449_, v___x_450_, v___x_451_, v___x_455_);
v___y_456_ = _res.v0;
v___y_457_ = _res.v1;
}
if (v___y_457_ == 0)
{
lean_object* v___x_458_; lean_object* v_moduleNameMap_459_; lean_object* v_moduleNames_460_; lean_object* v___x_462_; uint8_t v_isShared_463_; uint8_t v_isSharedCheck_471_; 
lean_dec(v___y_456_);
v___x_458_ = lean_st_ref_get(v___x_455_);
lean_dec(v___x_455_);
v_moduleNameMap_459_ = lean_ctor_get(v___x_458_, 0);
v_moduleNames_460_ = lean_ctor_get(v___x_458_, 1);
v_isSharedCheck_471_ = !lean_is_exclusive(v___x_458_);
if (v_isSharedCheck_471_ == 0)
{
v___x_462_ = v___x_458_;
v_isShared_463_ = v_isSharedCheck_471_;
goto v_resetjp_461_;
}
else
{
lean_inc(v_moduleNames_460_);
lean_inc(v_moduleNameMap_459_);
lean_dec(v___x_458_);
v___x_462_ = lean_box(0);
v_isShared_463_ = v_isSharedCheck_471_;
goto v_resetjp_461_;
}
v_resetjp_461_:
{
lean_object* v___x_464_; lean_object* v___x_466_; 
v___x_464_ = l_Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00main_spec__6(v_moduleNameMap_459_, v_name_452_);
if (v_isShared_463_ == 0)
{
lean_ctor_set(v___x_462_, 0, v___x_464_);
v___x_466_ = v___x_462_;
goto v_reusejp_465_;
}
else
{
lean_object* v_reuseFailAlloc_470_; 
v_reuseFailAlloc_470_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_470_, 0, v___x_464_);
lean_ctor_set(v_reuseFailAlloc_470_, 1, v_moduleNames_460_);
v___x_466_ = v_reuseFailAlloc_470_;
goto v_reusejp_465_;
}
v_reusejp_465_:
{
uint32_t v___x_467_; 
v___x_467_ = 0;
return l_Lean_finalizeImport(v___x_466_, v___x_446_, v___x_453_, v___x_467_, v___x_450_, v___x_451_, v___x_447_, v___x_450_, v___x_450_, v___x_451_);
}
}
}
else
{
uint8_t v_tag_472_; 
lean_dec(v___x_455_);
lean_dec_ref(v___x_453_);
lean_dec(v_name_452_);
lean_dec_ref(v___x_446_);
v_tag_472_ = 1;
struct lean_results_1 _res = {v___y_456_, v_tag_472_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_main___lam__1___boxed(lean_object* v___x_473_, lean_object* v___x_474_, lean_object* v___x_475_, lean_object* v_importArts_476_, lean_object* v___y_477_, lean_object* v___x_478_, lean_object* v___x_479_, lean_object* v_name_480_, lean_object* v___x_481_, lean_object* v___y_482_){
_start:
{
uint8_t v___x_34503__boxed_483_; uint8_t v___y_34504__boxed_484_; uint8_t v___x_34505__boxed_485_; uint8_t v___x_34506__boxed_486_; lean_object* v_res_487_; 
v___x_34503__boxed_483_ = lean_unbox(v___x_475_);
v___y_34504__boxed_484_ = lean_unbox(v___y_477_);
v___x_34505__boxed_485_ = lean_unbox(v___x_478_);
v___x_34506__boxed_486_ = lean_unbox(v___x_479_);
{
struct lean_results_1 _res = l_main___lam__1(v___x_473_, v___x_474_, v___x_34503__boxed_483_, v_importArts_476_, v___y_34504__boxed_484_, v___x_34505__boxed_485_, v___x_34506__boxed_486_, v_name_480_, v___x_481_);
v_res_487_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_487_, 0, _res.v0);
}
return v_res_487_;
}
}
LEAN_EXPORT struct lean_results_1 l_main___lam__2(lean_object* v___x_491_, lean_object* v___x_492_, uint16_t v___x_493_, lean_object* v_name_494_, lean_object* v_a_495_, uint8_t v___x_496_, lean_object* v___x_497_, lean_object* v_head_498_, lean_object* v___x_499_, lean_object* v___x_500_, lean_object* v___x_501_, lean_object* v___x_502_, lean_object* v___x_503_, lean_object* v___x_504_, lean_object* v___x_505_, lean_object* v___x_506_, uint8_t v___x_507_, uint8_t v___x_508_, uint8_t v___x_509_){
_start:
{
lean_object* v_a_512_; lean_object* v___x_515_; lean_object* v___x_516_; lean_object* v_fileName_518_; lean_object* v_fileMap_519_; lean_object* v_currNamespace_520_; lean_object* v_openDecls_521_; lean_object* v_initHeartbeats_522_; lean_object* v_maxHeartbeats_523_; lean_object* v_quotContext_524_; lean_object* v_currMacroScope_525_; lean_object* v_cancelTk_x3f_526_; lean_object* v_inheritedTraceOptions_527_; lean_object* v_currRecDepth_528_; lean_object* v_ref_529_; uint8_t v_suppressElabErrors_530_; uint8_t v_checkDeprecated_531_; uint8_t v_isRecordingDeps_532_; lean_object* v___x_557_; lean_object* v___x_558_; lean_object* v___x_559_; uint8_t v___y_561_; lean_object* v_env_582_; uint8_t v___x_583_; uint16_t v___x_584_; uint16_t v___x_585_; uint16_t v___x_586_; uint8_t v___x_587_; 
v___x_515_ = lean_io_get_num_heartbeats();
v___x_516_ = lean_st_mk_ref(v___x_491_);
v___x_557_ = l_Lean_inheritedTraceOptions;
v___x_558_ = lean_st_ref_get(v___x_557_);
v___x_559_ = lean_st_ref_get(v___x_516_);
v_env_582_ = lean_ctor_get(v___x_559_, 0);
lean_inc_ref(v_env_582_);
lean_dec(v___x_559_);
v___x_583_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_582_);
lean_dec_ref(v_env_582_);
v___x_584_ = 512;
v___x_585_ = lean_uint16_land(v___x_493_, v___x_584_);
v___x_586_ = 0;
v___x_587_ = lean_uint16_dec_eq(v___x_585_, v___x_586_);
if (v___x_587_ == 0)
{
if (v___x_583_ == 0)
{
v___y_561_ = v___x_496_;
goto v___jp_560_;
}
else
{
lean_dec_ref(v___x_497_);
lean_inc(v___x_500_);
v_fileName_518_ = v_head_498_;
v_fileMap_519_ = v___x_499_;
v_currNamespace_520_ = v___x_500_;
v_openDecls_521_ = v___x_501_;
v_initHeartbeats_522_ = v___x_515_;
v_maxHeartbeats_523_ = v___x_502_;
v_quotContext_524_ = v___x_500_;
v_currMacroScope_525_ = v___x_503_;
v_cancelTk_x3f_526_ = v___x_504_;
v_inheritedTraceOptions_527_ = v___x_558_;
v_currRecDepth_528_ = v___x_505_;
v_ref_529_ = v___x_506_;
v_suppressElabErrors_530_ = v___x_507_;
v_checkDeprecated_531_ = v___x_508_;
v_isRecordingDeps_532_ = v___x_507_;
goto v___jp_517_;
}
}
else
{
if (v___x_583_ == 0)
{
lean_dec_ref(v___x_497_);
lean_inc(v___x_500_);
v_fileName_518_ = v_head_498_;
v_fileMap_519_ = v___x_499_;
v_currNamespace_520_ = v___x_500_;
v_openDecls_521_ = v___x_501_;
v_initHeartbeats_522_ = v___x_515_;
v_maxHeartbeats_523_ = v___x_502_;
v_quotContext_524_ = v___x_500_;
v_currMacroScope_525_ = v___x_503_;
v_cancelTk_x3f_526_ = v___x_504_;
v_inheritedTraceOptions_527_ = v___x_558_;
v_currRecDepth_528_ = v___x_505_;
v_ref_529_ = v___x_506_;
v_suppressElabErrors_530_ = v___x_507_;
v_checkDeprecated_531_ = v___x_508_;
v_isRecordingDeps_532_ = v___x_507_;
goto v___jp_517_;
}
else
{
v___y_561_ = v___x_509_;
goto v___jp_560_;
}
}
v___jp_511_:
{
lean_object* v___x_513_; uint8_t v_tag_514_; 
v___x_513_ = lean_mk_io_user_error(v_a_512_);
v_tag_514_ = 1;
struct lean_results_1 _res = {v___x_513_, v_tag_514_};
return _res;
}
v___jp_517_:
{
lean_object* v___x_533_; lean_object* v___x_534_; lean_object* v___x_535_; lean_object* v___x_536_; lean_object* v___y_537_; uint8_t v___y_538_; 
v___x_533_ = l_Lean_maxRecDepth;
v___x_534_ = l_Lean_Option_get___at___00main_spec__10(v___x_492_, v___x_533_);
v___x_535_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_535_, 0, v_fileName_518_);
lean_ctor_set(v___x_535_, 1, v_fileMap_519_);
lean_ctor_set(v___x_535_, 2, v___x_492_);
lean_ctor_set(v___x_535_, 3, v___x_534_);
lean_ctor_set(v___x_535_, 4, v_currNamespace_520_);
lean_ctor_set(v___x_535_, 5, v_openDecls_521_);
lean_ctor_set(v___x_535_, 6, v_initHeartbeats_522_);
lean_ctor_set(v___x_535_, 7, v_maxHeartbeats_523_);
lean_ctor_set(v___x_535_, 8, v_quotContext_524_);
lean_ctor_set(v___x_535_, 9, v_currMacroScope_525_);
lean_ctor_set(v___x_535_, 10, v_cancelTk_x3f_526_);
lean_ctor_set(v___x_535_, 11, v_inheritedTraceOptions_527_);
v___x_536_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_536_, 0, v___x_535_);
lean_ctor_set(v___x_536_, 1, v_currRecDepth_528_);
lean_ctor_set(v___x_536_, 2, v_ref_529_);
lean_ctor_set_uint16(v___x_536_, sizeof(void*)*3, v___x_493_);
lean_ctor_set_uint8(v___x_536_, sizeof(void*)*3 + 2, v_suppressElabErrors_530_);
lean_ctor_set_uint8(v___x_536_, sizeof(void*)*3 + 3, v_checkDeprecated_531_);
lean_ctor_set_uint8(v___x_536_, sizeof(void*)*3 + 4, v_isRecordingDeps_532_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_emitC(v_name_494_, v___x_536_, v___x_516_);
v___y_537_ = _res.v0;
v___y_538_ = _res.v1;
}
lean_dec_ref_known(v___x_536_, 3);
if (v___y_538_ == 0)
{
lean_object* v___x_539_; lean_object* v___x_540_; lean_object* v___x_541_; 
v___x_539_ = lean_st_ref_get(v___x_516_);
lean_dec(v___x_516_);
lean_dec(v___x_539_);
v___x_540_ = lean_string_to_utf8(v___y_537_);
v___x_541_ = lean_io_prim_handle_write(v_a_495_, v___x_540_);
lean_dec_ref(v___x_540_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_541_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_541_);
lean_dec_ref(v___x_541_);
return _res;
}
else
{
lean_dec(v___x_516_);
if (lean_obj_tag(v___y_537_) == 0)
{
lean_object* v_msg_542_; lean_object* v___x_543_; lean_object* v___x_544_; uint8_t v_tag_545_; 
v_msg_542_ = lean_ctor_get(v___y_537_, 1);
lean_inc_ref(v_msg_542_);
lean_dec_ref_known(v___y_537_, 2);
v___x_543_ = l_Lean_MessageData_toString(v_msg_542_);
v___x_544_ = lean_mk_io_user_error(v___x_543_);
v_tag_545_ = 1;
struct lean_results_1 _res = {v___x_544_, v_tag_545_};
return _res;
}
else
{
lean_object* v_id_546_; lean_object* v___y_547_; uint8_t v___y_548_; 
v_id_546_ = lean_ctor_get(v___y_537_, 0);
lean_inc(v_id_546_);
lean_dec_ref_known(v___y_537_, 2);
{
struct lean_results_1 _res = l_Lean_InternalExceptionId_getName(v_id_546_);
v___y_547_ = _res.v0;
v___y_548_ = _res.v1;
}
if (v___y_548_ == 0)
{
lean_object* v___x_549_; lean_object* v___x_550_; lean_object* v___x_551_; 
lean_dec(v_id_546_);
v___x_549_ = ((lean_object*)(l_main___lam__2___closed__0));
v___x_550_ = l_Lean_Name_toString(v___y_547_, v___x_496_);
v___x_551_ = lean_string_append(v___x_549_, v___x_550_);
lean_dec_ref(v___x_550_);
v_a_512_ = v___x_551_;
goto v___jp_511_;
}
else
{
lean_object* v___x_552_; lean_object* v___x_553_; lean_object* v___x_554_; lean_object* v___x_555_; lean_object* v___x_556_; 
lean_dec(v___y_547_);
v___x_552_ = ((lean_object*)(l_main___lam__2___closed__1));
v___x_553_ = l_Nat_reprFast(v_id_546_);
lean_dec(v_id_546_);
v___x_554_ = lean_string_append(v___x_552_, v___x_553_);
lean_dec_ref(v___x_553_);
v___x_555_ = ((lean_object*)(l_main___lam__2___closed__2));
v___x_556_ = lean_string_append(v___x_554_, v___x_555_);
v_a_512_ = v___x_556_;
goto v___jp_511_;
}
}
}
}
v___jp_560_:
{
lean_object* v___x_562_; lean_object* v_env_563_; lean_object* v_nextMacroScope_564_; lean_object* v_ngen_565_; lean_object* v_auxDeclNGen_566_; lean_object* v_traceState_567_; lean_object* v_recordedDeps_568_; lean_object* v_messages_569_; lean_object* v_infoState_570_; lean_object* v_snapshotTasks_571_; lean_object* v___x_573_; uint8_t v_isShared_574_; uint8_t v_isSharedCheck_580_; 
v___x_562_ = lean_st_ref_take(v___x_516_);
v_env_563_ = lean_ctor_get(v___x_562_, 0);
v_nextMacroScope_564_ = lean_ctor_get(v___x_562_, 1);
v_ngen_565_ = lean_ctor_get(v___x_562_, 2);
v_auxDeclNGen_566_ = lean_ctor_get(v___x_562_, 3);
v_traceState_567_ = lean_ctor_get(v___x_562_, 4);
v_recordedDeps_568_ = lean_ctor_get(v___x_562_, 6);
v_messages_569_ = lean_ctor_get(v___x_562_, 7);
v_infoState_570_ = lean_ctor_get(v___x_562_, 8);
v_snapshotTasks_571_ = lean_ctor_get(v___x_562_, 9);
v_isSharedCheck_580_ = !lean_is_exclusive(v___x_562_);
if (v_isSharedCheck_580_ == 0)
{
lean_object* v_unused_581_; 
v_unused_581_ = lean_ctor_get(v___x_562_, 5);
lean_dec(v_unused_581_);
v___x_573_ = v___x_562_;
v_isShared_574_ = v_isSharedCheck_580_;
goto v_resetjp_572_;
}
else
{
lean_inc(v_snapshotTasks_571_);
lean_inc(v_infoState_570_);
lean_inc(v_messages_569_);
lean_inc(v_recordedDeps_568_);
lean_inc(v_traceState_567_);
lean_inc(v_auxDeclNGen_566_);
lean_inc(v_ngen_565_);
lean_inc(v_nextMacroScope_564_);
lean_inc(v_env_563_);
lean_dec(v___x_562_);
v___x_573_ = lean_box(0);
v_isShared_574_ = v_isSharedCheck_580_;
goto v_resetjp_572_;
}
v_resetjp_572_:
{
lean_object* v___x_575_; lean_object* v___x_577_; 
v___x_575_ = l_Lean_Kernel_enableDiag(v_env_563_, v___y_561_);
if (v_isShared_574_ == 0)
{
lean_ctor_set(v___x_573_, 5, v___x_497_);
lean_ctor_set(v___x_573_, 0, v___x_575_);
v___x_577_ = v___x_573_;
goto v_reusejp_576_;
}
else
{
lean_object* v_reuseFailAlloc_579_; 
v_reuseFailAlloc_579_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_579_, 0, v___x_575_);
lean_ctor_set(v_reuseFailAlloc_579_, 1, v_nextMacroScope_564_);
lean_ctor_set(v_reuseFailAlloc_579_, 2, v_ngen_565_);
lean_ctor_set(v_reuseFailAlloc_579_, 3, v_auxDeclNGen_566_);
lean_ctor_set(v_reuseFailAlloc_579_, 4, v_traceState_567_);
lean_ctor_set(v_reuseFailAlloc_579_, 5, v___x_497_);
lean_ctor_set(v_reuseFailAlloc_579_, 6, v_recordedDeps_568_);
lean_ctor_set(v_reuseFailAlloc_579_, 7, v_messages_569_);
lean_ctor_set(v_reuseFailAlloc_579_, 8, v_infoState_570_);
lean_ctor_set(v_reuseFailAlloc_579_, 9, v_snapshotTasks_571_);
v___x_577_ = v_reuseFailAlloc_579_;
goto v_reusejp_576_;
}
v_reusejp_576_:
{
lean_object* v___x_578_; 
v___x_578_ = lean_st_ref_put(v___x_516_, v___x_577_);
lean_inc(v___x_500_);
v_fileName_518_ = v_head_498_;
v_fileMap_519_ = v___x_499_;
v_currNamespace_520_ = v___x_500_;
v_openDecls_521_ = v___x_501_;
v_initHeartbeats_522_ = v___x_515_;
v_maxHeartbeats_523_ = v___x_502_;
v_quotContext_524_ = v___x_500_;
v_currMacroScope_525_ = v___x_503_;
v_cancelTk_x3f_526_ = v___x_504_;
v_inheritedTraceOptions_527_ = v___x_558_;
v_currRecDepth_528_ = v___x_505_;
v_ref_529_ = v___x_506_;
v_suppressElabErrors_530_ = v___x_507_;
v_checkDeprecated_531_ = v___x_508_;
v_isRecordingDeps_532_ = v___x_507_;
goto v___jp_517_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_main___lam__2___boxed(lean_object** _args){
lean_object* v___x_588_ = _args[0];
lean_object* v___x_589_ = _args[1];
lean_object* v___x_590_ = _args[2];
lean_object* v_name_591_ = _args[3];
lean_object* v_a_592_ = _args[4];
lean_object* v___x_593_ = _args[5];
lean_object* v___x_594_ = _args[6];
lean_object* v_head_595_ = _args[7];
lean_object* v___x_596_ = _args[8];
lean_object* v___x_597_ = _args[9];
lean_object* v___x_598_ = _args[10];
lean_object* v___x_599_ = _args[11];
lean_object* v___x_600_ = _args[12];
lean_object* v___x_601_ = _args[13];
lean_object* v___x_602_ = _args[14];
lean_object* v___x_603_ = _args[15];
lean_object* v___x_604_ = _args[16];
lean_object* v___x_605_ = _args[17];
lean_object* v___x_606_ = _args[18];
lean_object* v___y_607_ = _args[19];
_start:
{
uint16_t v___x_34571__boxed_608_; uint8_t v___x_34573__boxed_609_; uint8_t v___x_34584__boxed_610_; uint8_t v___x_34585__boxed_611_; uint8_t v___x_34586__boxed_612_; lean_object* v_res_613_; 
v___x_34571__boxed_608_ = lean_unbox(v___x_590_);
v___x_34573__boxed_609_ = lean_unbox(v___x_593_);
v___x_34584__boxed_610_ = lean_unbox(v___x_604_);
v___x_34585__boxed_611_ = lean_unbox(v___x_605_);
v___x_34586__boxed_612_ = lean_unbox(v___x_606_);
{
struct lean_results_1 _res = l_main___lam__2(v___x_588_, v___x_589_, v___x_34571__boxed_608_, v_name_591_, v_a_592_, v___x_34573__boxed_609_, v___x_594_, v_head_595_, v___x_596_, v___x_597_, v___x_598_, v___x_599_, v___x_600_, v___x_601_, v___x_602_, v___x_603_, v___x_34584__boxed_610_, v___x_34585__boxed_611_, v___x_34586__boxed_612_);
v_res_613_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_613_, 0, _res.v0);
}
lean_dec(v_a_592_);
return v_res_613_;
}
}
LEAN_EXPORT lean_object* l_main___lam__3(lean_object* v___x_614_, lean_object* v_x_615_){
_start:
{
lean_inc_ref(v___x_614_);
return v___x_614_;
}
}
LEAN_EXPORT lean_object* l_main___lam__3___boxed(lean_object* v___x_616_, lean_object* v_x_617_){
_start:
{
lean_object* v_res_618_; 
v_res_618_ = l_main___lam__3(v___x_616_, v_x_617_);
lean_dec_ref(v_x_617_);
lean_dec_ref(v___x_616_);
return v_res_618_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__21(lean_object* v_a_619_, lean_object* v_as_620_, size_t v_i_621_, size_t v_stop_622_, lean_object* v_b_623_){
_start:
{
lean_object* v___y_625_; uint8_t v___x_629_; 
v___x_629_ = lean_usize_dec_eq(v_i_621_, v_stop_622_);
if (v___x_629_ == 0)
{
lean_object* v___x_630_; lean_object* v_name_631_; uint8_t v___x_632_; 
v___x_630_ = lean_array_uget_borrowed(v_as_620_, v_i_621_);
v_name_631_ = lean_ctor_get(v___x_630_, 0);
lean_inc(v_name_631_);
v___x_632_ = l_Lean_isExtern(v_a_619_, v_name_631_);
if (v___x_632_ == 0)
{
v___y_625_ = v_b_623_;
goto v___jp_624_;
}
else
{
lean_object* v___x_633_; 
lean_inc(v___x_630_);
v___x_633_ = lean_array_push(v_b_623_, v___x_630_);
v___y_625_ = v___x_633_;
goto v___jp_624_;
}
}
else
{
return v_b_623_;
}
v___jp_624_:
{
size_t v___x_626_; size_t v___x_627_; 
v___x_626_ = ((size_t)1ULL);
v___x_627_ = lean_usize_add(v_i_621_, v___x_626_);
v_i_621_ = v___x_627_;
v_b_623_ = v___y_625_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__21___boxed(lean_object* v_a_634_, lean_object* v_as_635_, lean_object* v_i_636_, lean_object* v_stop_637_, lean_object* v_b_638_){
_start:
{
size_t v_i_boxed_639_; size_t v_stop_boxed_640_; lean_object* v_res_641_; 
v_i_boxed_639_ = lean_unbox_usize(v_i_636_);
lean_dec(v_i_636_);
v_stop_boxed_640_ = lean_unbox_usize(v_stop_637_);
lean_dec(v_stop_637_);
v_res_641_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__21(v_a_634_, v_as_635_, v_i_boxed_639_, v_stop_boxed_640_, v_b_638_);
lean_dec_ref(v_as_635_);
lean_dec_ref(v_a_634_);
return v_res_641_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__3_spec__4(lean_object* v_o_645_, lean_object* v_k_646_, uint8_t v_v_647_){
_start:
{
lean_object* v_map_648_; uint8_t v_hasTrace_649_; lean_object* v___x_651_; uint8_t v_isShared_652_; uint8_t v_isSharedCheck_663_; 
v_map_648_ = lean_ctor_get(v_o_645_, 0);
v_hasTrace_649_ = lean_ctor_get_uint8(v_o_645_, sizeof(void*)*1);
v_isSharedCheck_663_ = !lean_is_exclusive(v_o_645_);
if (v_isSharedCheck_663_ == 0)
{
v___x_651_ = v_o_645_;
v_isShared_652_ = v_isSharedCheck_663_;
goto v_resetjp_650_;
}
else
{
lean_inc(v_map_648_);
lean_dec(v_o_645_);
v___x_651_ = lean_box(0);
v_isShared_652_ = v_isSharedCheck_663_;
goto v_resetjp_650_;
}
v_resetjp_650_:
{
lean_object* v___x_653_; lean_object* v___x_654_; 
v___x_653_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_653_, 0, v_v_647_);
lean_inc(v_k_646_);
v___x_654_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_646_, v___x_653_, v_map_648_);
if (v_hasTrace_649_ == 0)
{
lean_object* v___x_655_; uint8_t v___x_656_; lean_object* v___x_658_; 
v___x_655_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__3_spec__4___closed__1));
v___x_656_ = l_Lean_Name_isPrefixOf(v___x_655_, v_k_646_);
lean_dec(v_k_646_);
if (v_isShared_652_ == 0)
{
lean_ctor_set(v___x_651_, 0, v___x_654_);
v___x_658_ = v___x_651_;
goto v_reusejp_657_;
}
else
{
lean_object* v_reuseFailAlloc_659_; 
v_reuseFailAlloc_659_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_659_, 0, v___x_654_);
v___x_658_ = v_reuseFailAlloc_659_;
goto v_reusejp_657_;
}
v_reusejp_657_:
{
lean_ctor_set_uint8(v___x_658_, sizeof(void*)*1, v___x_656_);
return v___x_658_;
}
}
else
{
lean_object* v___x_661_; 
lean_dec(v_k_646_);
if (v_isShared_652_ == 0)
{
lean_ctor_set(v___x_651_, 0, v___x_654_);
v___x_661_ = v___x_651_;
goto v_reusejp_660_;
}
else
{
lean_object* v_reuseFailAlloc_662_; 
v_reuseFailAlloc_662_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_662_, 0, v___x_654_);
lean_ctor_set_uint8(v_reuseFailAlloc_662_, sizeof(void*)*1, v_hasTrace_649_);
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
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__3_spec__4___boxed(lean_object* v_o_664_, lean_object* v_k_665_, lean_object* v_v_666_){
_start:
{
uint8_t v_v_boxed_667_; lean_object* v_res_668_; 
v_v_boxed_667_ = lean_unbox(v_v_666_);
v_res_668_ = l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__3_spec__4(v_o_664_, v_k_665_, v_v_boxed_667_);
return v_res_668_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00main_spec__3(lean_object* v_opts_669_, lean_object* v_opt_670_, uint8_t v_val_671_){
_start:
{
lean_object* v_name_672_; lean_object* v___x_673_; 
v_name_672_ = lean_ctor_get(v_opt_670_, 0);
lean_inc(v_name_672_);
lean_dec_ref(v_opt_670_);
v___x_673_ = l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__3_spec__4(v_opts_669_, v_name_672_, v_val_671_);
return v___x_673_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00main_spec__3___boxed(lean_object* v_opts_674_, lean_object* v_opt_675_, lean_object* v_val_676_){
_start:
{
uint8_t v_val_boxed_677_; lean_object* v_res_678_; 
v_val_boxed_677_ = lean_unbox(v_val_676_);
v_res_678_ = l_Lean_Option_set___at___00main_spec__3(v_opts_674_, v_opt_675_, v_val_boxed_677_);
return v_res_678_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00main_spec__2___redArg(lean_object* v_as_x27_680_, lean_object* v_b_681_){
_start:
{
if (!lean_is_scalar(v_as_x27_680_))
{
lean_object* v_head_684_; lean_object* v_tail_685_; lean_object* v_fst_686_; lean_object* v_snd_687_; lean_object* v___x_689_; uint8_t v_isShared_690_; uint8_t v_isSharedCheck_707_; 
v_head_684_ = lean_ctor_get(v_as_x27_680_, 0);
v_tail_685_ = lean_ctor_get(v_as_x27_680_, 1);
v_fst_686_ = lean_ctor_get(v_b_681_, 0);
v_snd_687_ = lean_ctor_get(v_b_681_, 1);
v_isSharedCheck_707_ = !lean_is_exclusive(v_b_681_);
if (v_isSharedCheck_707_ == 0)
{
v___x_689_ = v_b_681_;
v_isShared_690_ = v_isSharedCheck_707_;
goto v_resetjp_688_;
}
else
{
lean_inc(v_snd_687_);
lean_inc(v_fst_686_);
lean_dec(v_b_681_);
v___x_689_ = lean_box(0);
v_isShared_690_ = v_isSharedCheck_707_;
goto v_resetjp_688_;
}
v_resetjp_688_:
{
lean_object* v___x_691_; uint8_t v___x_692_; 
v___x_691_ = ((lean_object*)(l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__0));
v___x_692_ = lean_string_dec_eq(v_head_684_, v___x_691_);
if (v___x_692_ == 0)
{
lean_object* v___y_693_; uint8_t v___y_694_; 
lean_inc(v_head_684_);
{
struct lean_results_1 _res = l___private_LeanIR_0__setConfigOption(v_snd_687_, v_head_684_);
v___y_693_ = _res.v0;
v___y_694_ = _res.v1;
}
if (v___y_694_ == 0)
{
lean_object* v___x_696_; 
if (v_isShared_690_ == 0)
{
lean_ctor_set(v___x_689_, 1, v___y_693_);
v___x_696_ = v___x_689_;
goto v_reusejp_695_;
}
else
{
lean_object* v_reuseFailAlloc_699_; 
v_reuseFailAlloc_699_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_699_, 0, v_fst_686_);
lean_ctor_set(v_reuseFailAlloc_699_, 1, v___y_693_);
v___x_696_ = v_reuseFailAlloc_699_;
goto v_reusejp_695_;
}
v_reusejp_695_:
{
v_as_x27_680_ = v_tail_685_;
v_b_681_ = v___x_696_;
goto _start;
}
}
else
{
uint8_t v_tag_700_; 
lean_del_object(v___x_689_);
lean_dec(v_fst_686_);
v_tag_700_ = 1;
struct lean_results_1 _res = {v___y_693_, v_tag_700_};
return _res;
}
}
else
{
lean_object* v___x_701_; lean_object* v___x_703_; 
lean_dec(v_fst_686_);
v___x_701_ = lean_box(v___x_692_);
if (v_isShared_690_ == 0)
{
lean_ctor_set(v___x_689_, 0, v___x_701_);
v___x_703_ = v___x_689_;
goto v_reusejp_702_;
}
else
{
lean_object* v_reuseFailAlloc_706_; 
v_reuseFailAlloc_706_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_706_, 0, v___x_701_);
lean_ctor_set(v_reuseFailAlloc_706_, 1, v_snd_687_);
v___x_703_ = v_reuseFailAlloc_706_;
goto v_reusejp_702_;
}
v_reusejp_702_:
{
v_as_x27_680_ = v_tail_685_;
v_b_681_ = v___x_703_;
goto _start;
}
}
}
}
else
{
uint8_t v_tag_683_; 
v_tag_683_ = 0;
struct lean_results_1 _res = {v_b_681_, v_tag_683_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__2___redArg___boxed(lean_object* v_as_x27_708_, lean_object* v_b_709_, lean_object* v___y_710_){
_start:
{
lean_object* v_res_711_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00main_spec__2___redArg(v_as_x27_708_, v_b_709_);
v_res_711_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_711_, 0, _res.v0);
}
lean_dec(v_as_x27_708_);
return v_res_711_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__4(lean_object* v_x2_712_, lean_object* v_as_713_, size_t v_i_714_, size_t v_stop_715_, lean_object* v_b_716_){
_start:
{
uint8_t v___x_717_; 
v___x_717_ = lean_usize_dec_eq(v_i_714_, v_stop_715_);
if (v___x_717_ == 0)
{
lean_object* v___x_718_; lean_object* v___x_719_; size_t v___x_720_; size_t v___x_721_; 
v___x_718_ = lean_array_uget_borrowed(v_as_713_, v_i_714_);
lean_inc_ref(v_x2_712_);
lean_inc(v___x_718_);
v___x_719_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v___x_718_, v_x2_712_, v_b_716_);
v___x_720_ = ((size_t)1ULL);
v___x_721_ = lean_usize_add(v_i_714_, v___x_720_);
v_i_714_ = v___x_721_;
v_b_716_ = v___x_719_;
goto _start;
}
else
{
lean_dec_ref(v_x2_712_);
return v_b_716_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__4___boxed(lean_object* v_x2_723_, lean_object* v_as_724_, lean_object* v_i_725_, lean_object* v_stop_726_, lean_object* v_b_727_){
_start:
{
size_t v_i_boxed_728_; size_t v_stop_boxed_729_; lean_object* v_res_730_; 
v_i_boxed_728_ = lean_unbox_usize(v_i_725_);
lean_dec(v_i_725_);
v_stop_boxed_729_ = lean_unbox_usize(v_stop_726_);
lean_dec(v_stop_726_);
v_res_730_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__4(v_x2_723_, v_as_724_, v_i_boxed_728_, v_stop_boxed_729_, v_b_727_);
lean_dec_ref(v_as_724_);
return v_res_730_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__16(lean_object* v_as_731_, size_t v_i_732_, size_t v_stop_733_, lean_object* v_b_734_){
_start:
{
lean_object* v___y_736_; uint8_t v___x_740_; 
v___x_740_ = lean_usize_dec_eq(v_i_732_, v_stop_733_);
if (v___x_740_ == 0)
{
lean_object* v___x_741_; lean_object* v_declNames_742_; lean_object* v___x_743_; lean_object* v___x_744_; uint8_t v___x_745_; 
v___x_741_ = lean_array_uget_borrowed(v_as_731_, v_i_732_);
v_declNames_742_ = lean_ctor_get(v___x_741_, 0);
v___x_743_ = lean_unsigned_to_nat(0u);
v___x_744_ = lean_array_get_size(v_declNames_742_);
v___x_745_ = lean_nat_dec_lt(v___x_743_, v___x_744_);
if (v___x_745_ == 0)
{
v___y_736_ = v_b_734_;
goto v___jp_735_;
}
else
{
size_t v___x_746_; size_t v___x_747_; lean_object* v___x_748_; 
v___x_746_ = ((size_t)0ULL);
v___x_747_ = lean_usize_of_nat(v___x_744_);
lean_inc(v___x_741_);
v___x_748_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__4(v___x_741_, v_declNames_742_, v___x_746_, v___x_747_, v_b_734_);
v___y_736_ = v___x_748_;
goto v___jp_735_;
}
}
else
{
return v_b_734_;
}
v___jp_735_:
{
size_t v___x_737_; size_t v___x_738_; 
v___x_737_ = ((size_t)1ULL);
v___x_738_ = lean_usize_add(v_i_732_, v___x_737_);
v_i_732_ = v___x_738_;
v_b_734_ = v___y_736_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__16___boxed(lean_object* v_as_749_, lean_object* v_i_750_, lean_object* v_stop_751_, lean_object* v_b_752_){
_start:
{
size_t v_i_boxed_753_; size_t v_stop_boxed_754_; lean_object* v_res_755_; 
v_i_boxed_753_ = lean_unbox_usize(v_i_750_);
lean_dec(v_i_750_);
v_stop_boxed_754_ = lean_unbox_usize(v_stop_751_);
lean_dec(v_stop_751_);
v_res_755_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__16(v_as_749_, v_i_boxed_753_, v_stop_boxed_754_, v_b_752_);
lean_dec_ref(v_as_749_);
return v_res_755_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__52_spec__64___redArg(lean_object* v_x_756_, lean_object* v_x_757_, lean_object* v_x_758_, lean_object* v_x_759_){
_start:
{
lean_object* v_ks_760_; lean_object* v_vs_761_; lean_object* v___x_763_; uint8_t v_isShared_764_; uint8_t v_isSharedCheck_785_; 
v_ks_760_ = lean_ctor_get(v_x_756_, 0);
v_vs_761_ = lean_ctor_get(v_x_756_, 1);
v_isSharedCheck_785_ = !lean_is_exclusive(v_x_756_);
if (v_isSharedCheck_785_ == 0)
{
v___x_763_ = v_x_756_;
v_isShared_764_ = v_isSharedCheck_785_;
goto v_resetjp_762_;
}
else
{
lean_inc(v_vs_761_);
lean_inc(v_ks_760_);
lean_dec(v_x_756_);
v___x_763_ = lean_box(0);
v_isShared_764_ = v_isSharedCheck_785_;
goto v_resetjp_762_;
}
v_resetjp_762_:
{
lean_object* v___x_765_; uint8_t v___x_766_; 
v___x_765_ = lean_array_get_size(v_ks_760_);
v___x_766_ = lean_nat_dec_lt(v_x_757_, v___x_765_);
if (v___x_766_ == 0)
{
lean_object* v___x_767_; lean_object* v___x_768_; lean_object* v___x_770_; 
lean_dec(v_x_757_);
v___x_767_ = lean_array_push(v_ks_760_, v_x_758_);
v___x_768_ = lean_array_push(v_vs_761_, v_x_759_);
if (v_isShared_764_ == 0)
{
lean_ctor_set(v___x_763_, 1, v___x_768_);
lean_ctor_set(v___x_763_, 0, v___x_767_);
v___x_770_ = v___x_763_;
goto v_reusejp_769_;
}
else
{
lean_object* v_reuseFailAlloc_771_; 
v_reuseFailAlloc_771_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_771_, 0, v___x_767_);
lean_ctor_set(v_reuseFailAlloc_771_, 1, v___x_768_);
v___x_770_ = v_reuseFailAlloc_771_;
goto v_reusejp_769_;
}
v_reusejp_769_:
{
return v___x_770_;
}
}
else
{
lean_object* v_k_x27_772_; uint8_t v___x_773_; 
v_k_x27_772_ = lean_array_fget_borrowed(v_ks_760_, v_x_757_);
v___x_773_ = lean_name_eq(v_x_758_, v_k_x27_772_);
if (v___x_773_ == 0)
{
lean_object* v___x_775_; 
if (v_isShared_764_ == 0)
{
v___x_775_ = v___x_763_;
goto v_reusejp_774_;
}
else
{
lean_object* v_reuseFailAlloc_779_; 
v_reuseFailAlloc_779_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_779_, 0, v_ks_760_);
lean_ctor_set(v_reuseFailAlloc_779_, 1, v_vs_761_);
v___x_775_ = v_reuseFailAlloc_779_;
goto v_reusejp_774_;
}
v_reusejp_774_:
{
lean_object* v___x_776_; lean_object* v___x_777_; 
v___x_776_ = lean_unsigned_to_nat(1u);
v___x_777_ = lean_nat_add(v_x_757_, v___x_776_);
lean_dec(v_x_757_);
v_x_756_ = v___x_775_;
v_x_757_ = v___x_777_;
goto _start;
}
}
else
{
lean_object* v___x_780_; lean_object* v___x_781_; lean_object* v___x_783_; 
v___x_780_ = lean_array_fset(v_ks_760_, v_x_757_, v_x_758_);
v___x_781_ = lean_array_fset(v_vs_761_, v_x_757_, v_x_759_);
lean_dec(v_x_757_);
if (v_isShared_764_ == 0)
{
lean_ctor_set(v___x_763_, 1, v___x_781_);
lean_ctor_set(v___x_763_, 0, v___x_780_);
v___x_783_ = v___x_763_;
goto v_reusejp_782_;
}
else
{
lean_object* v_reuseFailAlloc_784_; 
v_reuseFailAlloc_784_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_784_, 0, v___x_780_);
lean_ctor_set(v_reuseFailAlloc_784_, 1, v___x_781_);
v___x_783_ = v_reuseFailAlloc_784_;
goto v_reusejp_782_;
}
v_reusejp_782_:
{
return v___x_783_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__52___redArg(lean_object* v_n_786_, lean_object* v_k_787_, lean_object* v_v_788_){
_start:
{
lean_object* v___x_789_; lean_object* v___x_790_; 
v___x_789_ = lean_unsigned_to_nat(0u);
v___x_790_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__52_spec__64___redArg(v_n_786_, v___x_789_, v_k_787_, v_v_788_);
return v___x_790_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38___redArg___closed__0(void){
_start:
{
lean_object* v___x_791_; 
v___x_791_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_791_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38___redArg(lean_object* v_x_792_, size_t v_x_793_, size_t v_x_794_, lean_object* v_x_795_, lean_object* v_x_796_){
_start:
{
if (lean_ptr_tag(v_x_792_) == 0)
{
lean_object* v_es_797_; size_t v___x_798_; size_t v___x_799_; lean_object* v_j_800_; lean_object* v___x_801_; uint8_t v___x_802_; 
v_es_797_ = lean_ctor_get(v_x_792_, 0);
v___x_798_ = ((size_t)31ULL);
v___x_799_ = lean_usize_land(v_x_793_, v___x_798_);
v_j_800_ = lean_usize_to_nat(v___x_799_);
v___x_801_ = lean_array_get_size(v_es_797_);
v___x_802_ = lean_nat_dec_lt(v_j_800_, v___x_801_);
if (v___x_802_ == 0)
{
lean_dec(v_j_800_);
lean_dec(v_x_796_);
lean_dec(v_x_795_);
return v_x_792_;
}
else
{
lean_object* v___x_804_; uint8_t v_isShared_805_; uint8_t v_isSharedCheck_842_; 
lean_inc_ref(v_es_797_);
v_isSharedCheck_842_ = !lean_is_exclusive(v_x_792_);
if (v_isSharedCheck_842_ == 0)
{
lean_object* v_unused_843_; 
v_unused_843_ = lean_ctor_get(v_x_792_, 0);
lean_dec(v_unused_843_);
v___x_804_ = v_x_792_;
v_isShared_805_ = v_isSharedCheck_842_;
goto v_resetjp_803_;
}
else
{
lean_dec(v_x_792_);
v___x_804_ = lean_box(0);
v_isShared_805_ = v_isSharedCheck_842_;
goto v_resetjp_803_;
}
v_resetjp_803_:
{
lean_object* v_xs_806_; lean_object* v_v_807_; lean_object* v___x_808_; lean_object* v_xs_x27_809_; lean_object* v___y_811_; 
v_xs_806_ = lean_ensure_exclusive_array(v_es_797_);
v_v_807_ = lean_array_fget_borrowed(v_xs_806_, v_j_800_);
v___x_808_ = lean_box(0);
v_xs_x27_809_ = lean_array_fset_exclusive_no_dec(v_xs_806_, v_j_800_, v___x_808_);
switch(lean_obj_tag(v_v_807_))
{
case 0:
{
lean_object* v_key_816_; lean_object* v_val_817_; lean_object* v___x_819_; uint8_t v_isShared_820_; uint8_t v_isSharedCheck_827_; 
v_key_816_ = lean_ctor_get(v_v_807_, 0);
v_val_817_ = lean_ctor_get(v_v_807_, 1);
v_isSharedCheck_827_ = !lean_is_exclusive(v_v_807_);
if (v_isSharedCheck_827_ == 0)
{
v___x_819_ = v_v_807_;
v_isShared_820_ = v_isSharedCheck_827_;
goto v_resetjp_818_;
}
else
{
lean_inc(v_val_817_);
lean_inc(v_key_816_);
lean_dec(v_v_807_);
v___x_819_ = lean_box(0);
v_isShared_820_ = v_isSharedCheck_827_;
goto v_resetjp_818_;
}
v_resetjp_818_:
{
uint8_t v___x_821_; 
v___x_821_ = lean_name_eq(v_x_795_, v_key_816_);
if (v___x_821_ == 0)
{
lean_object* v___x_822_; lean_object* v___x_823_; 
lean_del_object(v___x_819_);
v___x_822_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_816_, v_val_817_, v_x_795_, v_x_796_);
v___x_823_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_823_, 0, v___x_822_);
v___y_811_ = v___x_823_;
goto v___jp_810_;
}
else
{
lean_object* v___x_825_; 
lean_dec(v_val_817_);
lean_dec(v_key_816_);
if (v_isShared_820_ == 0)
{
lean_ctor_set(v___x_819_, 1, v_x_796_);
lean_ctor_set(v___x_819_, 0, v_x_795_);
v___x_825_ = v___x_819_;
goto v_reusejp_824_;
}
else
{
lean_object* v_reuseFailAlloc_826_; 
v_reuseFailAlloc_826_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_826_, 0, v_x_795_);
lean_ctor_set(v_reuseFailAlloc_826_, 1, v_x_796_);
v___x_825_ = v_reuseFailAlloc_826_;
goto v_reusejp_824_;
}
v_reusejp_824_:
{
v___y_811_ = v___x_825_;
goto v___jp_810_;
}
}
}
}
case 1:
{
lean_object* v_node_828_; lean_object* v___x_830_; uint8_t v_isShared_831_; uint8_t v_isSharedCheck_840_; 
v_node_828_ = lean_ctor_get(v_v_807_, 0);
v_isSharedCheck_840_ = !lean_is_exclusive(v_v_807_);
if (v_isSharedCheck_840_ == 0)
{
v___x_830_ = v_v_807_;
v_isShared_831_ = v_isSharedCheck_840_;
goto v_resetjp_829_;
}
else
{
lean_inc(v_node_828_);
lean_dec(v_v_807_);
v___x_830_ = lean_box(0);
v_isShared_831_ = v_isSharedCheck_840_;
goto v_resetjp_829_;
}
v_resetjp_829_:
{
size_t v___x_832_; size_t v___x_833_; size_t v___x_834_; size_t v___x_835_; lean_object* v___x_836_; lean_object* v___x_838_; 
v___x_832_ = ((size_t)5ULL);
v___x_833_ = lean_usize_shift_right(v_x_793_, v___x_832_);
v___x_834_ = ((size_t)1ULL);
v___x_835_ = lean_usize_add(v_x_794_, v___x_834_);
v___x_836_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38___redArg(v_node_828_, v___x_833_, v___x_835_, v_x_795_, v_x_796_);
if (v_isShared_831_ == 0)
{
lean_ctor_set(v___x_830_, 0, v___x_836_);
v___x_838_ = v___x_830_;
goto v_reusejp_837_;
}
else
{
lean_object* v_reuseFailAlloc_839_; 
v_reuseFailAlloc_839_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_839_, 0, v___x_836_);
v___x_838_ = v_reuseFailAlloc_839_;
goto v_reusejp_837_;
}
v_reusejp_837_:
{
v___y_811_ = v___x_838_;
goto v___jp_810_;
}
}
}
case 2:
{
lean_object* v___x_841_; 
v___x_841_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_841_, 0, v_x_795_);
lean_ctor_set(v___x_841_, 1, v_x_796_);
v___y_811_ = v___x_841_;
goto v___jp_810_;
}
default: LEAN_UNREACHABLE();
}
v___jp_810_:
{
lean_object* v___x_812_; lean_object* v___x_814_; 
v___x_812_ = lean_array_fset(v_xs_x27_809_, v_j_800_, v___y_811_);
lean_dec(v_j_800_);
if (v_isShared_805_ == 0)
{
lean_ctor_set(v___x_804_, 0, v___x_812_);
v___x_814_ = v___x_804_;
goto v_reusejp_813_;
}
else
{
lean_object* v_reuseFailAlloc_815_; 
v_reuseFailAlloc_815_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_815_, 0, v___x_812_);
v___x_814_ = v_reuseFailAlloc_815_;
goto v_reusejp_813_;
}
v_reusejp_813_:
{
return v___x_814_;
}
}
}
}
}
else
{
lean_object* v_ks_844_; lean_object* v_vs_845_; lean_object* v___x_847_; uint8_t v_isShared_848_; uint8_t v_isSharedCheck_863_; 
v_ks_844_ = lean_ctor_get(v_x_792_, 0);
v_vs_845_ = lean_ctor_get(v_x_792_, 1);
v_isSharedCheck_863_ = !lean_is_exclusive(v_x_792_);
if (v_isSharedCheck_863_ == 0)
{
v___x_847_ = v_x_792_;
v_isShared_848_ = v_isSharedCheck_863_;
goto v_resetjp_846_;
}
else
{
lean_inc(v_vs_845_);
lean_inc(v_ks_844_);
lean_dec(v_x_792_);
v___x_847_ = lean_box(0);
v_isShared_848_ = v_isSharedCheck_863_;
goto v_resetjp_846_;
}
v_resetjp_846_:
{
lean_object* v___x_850_; 
if (v_isShared_848_ == 0)
{
v___x_850_ = v___x_847_;
goto v_reusejp_849_;
}
else
{
lean_object* v_reuseFailAlloc_862_; 
v_reuseFailAlloc_862_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_862_, 0, v_ks_844_);
lean_ctor_set(v_reuseFailAlloc_862_, 1, v_vs_845_);
v___x_850_ = v_reuseFailAlloc_862_;
goto v_reusejp_849_;
}
v_reusejp_849_:
{
lean_object* v_newNode_851_; size_t v___x_852_; uint8_t v___x_853_; 
v_newNode_851_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__52___redArg(v___x_850_, v_x_795_, v_x_796_);
v___x_852_ = ((size_t)7ULL);
v___x_853_ = lean_usize_dec_le(v___x_852_, v_x_794_);
if (v___x_853_ == 0)
{
lean_object* v___x_854_; lean_object* v___x_855_; uint8_t v___x_856_; 
v___x_854_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_851_);
v___x_855_ = lean_unsigned_to_nat(4u);
v___x_856_ = lean_nat_dec_lt(v___x_854_, v___x_855_);
lean_dec(v___x_854_);
if (v___x_856_ == 0)
{
lean_object* v_ks_857_; lean_object* v_vs_858_; lean_object* v___x_859_; lean_object* v___x_860_; lean_object* v___x_861_; 
v_ks_857_ = lean_ctor_get(v_newNode_851_, 0);
lean_inc_ref(v_ks_857_);
v_vs_858_ = lean_ctor_get(v_newNode_851_, 1);
lean_inc_ref(v_vs_858_);
lean_dec_ref(v_newNode_851_);
v___x_859_ = lean_unsigned_to_nat(0u);
v___x_860_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38___redArg___closed__0);
v___x_861_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__53___redArg(v_x_794_, v_ks_857_, v_vs_858_, v___x_859_, v___x_860_);
lean_dec_ref(v_vs_858_);
lean_dec_ref(v_ks_857_);
return v___x_861_;
}
else
{
return v_newNode_851_;
}
}
else
{
return v_newNode_851_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__53___redArg(size_t v_depth_864_, lean_object* v_keys_865_, lean_object* v_vals_866_, lean_object* v_i_867_, lean_object* v_entries_868_){
_start:
{
lean_object* v___x_869_; uint8_t v___x_870_; 
v___x_869_ = lean_array_get_size(v_keys_865_);
v___x_870_ = lean_nat_dec_lt(v_i_867_, v___x_869_);
if (v___x_870_ == 0)
{
lean_dec(v_i_867_);
return v_entries_868_;
}
else
{
lean_object* v_k_871_; lean_object* v_v_872_; uint64_t v___y_874_; 
v_k_871_ = lean_array_fget_borrowed(v_keys_865_, v_i_867_);
v_v_872_ = lean_array_fget_borrowed(v_vals_866_, v_i_867_);
if (lean_obj_tag(v_k_871_) == 0)
{
uint64_t v___x_885_; 
v___x_885_ = 1723ULL;
v___y_874_ = v___x_885_;
goto v___jp_873_;
}
else
{
uint64_t v_hash_886_; 
v_hash_886_ = lean_ctor_get_uint64(v_k_871_, sizeof(void*)*2);
v___y_874_ = v_hash_886_;
goto v___jp_873_;
}
v___jp_873_:
{
size_t v_h_875_; size_t v___x_876_; lean_object* v___x_877_; size_t v___x_878_; size_t v___x_879_; size_t v___x_880_; size_t v_h_881_; lean_object* v___x_882_; lean_object* v___x_883_; 
v_h_875_ = lean_uint64_to_usize(v___y_874_);
v___x_876_ = ((size_t)5ULL);
v___x_877_ = lean_unsigned_to_nat(1u);
v___x_878_ = ((size_t)1ULL);
v___x_879_ = lean_usize_sub(v_depth_864_, v___x_878_);
v___x_880_ = lean_usize_mul(v___x_876_, v___x_879_);
v_h_881_ = lean_usize_shift_right(v_h_875_, v___x_880_);
v___x_882_ = lean_nat_add(v_i_867_, v___x_877_);
lean_dec(v_i_867_);
lean_inc(v_v_872_);
lean_inc(v_k_871_);
v___x_883_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38___redArg(v_entries_868_, v_h_881_, v_depth_864_, v_k_871_, v_v_872_);
v_i_867_ = v___x_882_;
v_entries_868_ = v___x_883_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__53___redArg___boxed(lean_object* v_depth_887_, lean_object* v_keys_888_, lean_object* v_vals_889_, lean_object* v_i_890_, lean_object* v_entries_891_){
_start:
{
size_t v_depth_boxed_892_; lean_object* v_res_893_; 
v_depth_boxed_892_ = lean_unbox_usize(v_depth_887_);
lean_dec(v_depth_887_);
v_res_893_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__53___redArg(v_depth_boxed_892_, v_keys_888_, v_vals_889_, v_i_890_, v_entries_891_);
lean_dec_ref(v_vals_889_);
lean_dec_ref(v_keys_888_);
return v_res_893_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38___redArg___boxed(lean_object* v_x_894_, lean_object* v_x_895_, lean_object* v_x_896_, lean_object* v_x_897_, lean_object* v_x_898_){
_start:
{
size_t v_x_34981__boxed_899_; size_t v_x_34982__boxed_900_; lean_object* v_res_901_; 
v_x_34981__boxed_899_ = lean_unbox_usize(v_x_895_);
lean_dec(v_x_895_);
v_x_34982__boxed_900_ = lean_unbox_usize(v_x_896_);
lean_dec(v_x_896_);
v_res_901_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38___redArg(v_x_894_, v_x_34981__boxed_899_, v_x_34982__boxed_900_, v_x_897_, v_x_898_);
return v_res_901_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00main_spec__17___redArg(lean_object* v_x_902_, lean_object* v_x_903_, lean_object* v_x_904_){
_start:
{
uint64_t v___y_906_; 
if (lean_obj_tag(v_x_903_) == 0)
{
uint64_t v___x_910_; 
v___x_910_ = 1723ULL;
v___y_906_ = v___x_910_;
goto v___jp_905_;
}
else
{
uint64_t v_hash_911_; 
v_hash_911_ = lean_ctor_get_uint64(v_x_903_, sizeof(void*)*2);
v___y_906_ = v_hash_911_;
goto v___jp_905_;
}
v___jp_905_:
{
size_t v___x_907_; size_t v___x_908_; lean_object* v___x_909_; 
v___x_907_ = lean_uint64_to_usize(v___y_906_);
v___x_908_ = ((size_t)1ULL);
v___x_909_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38___redArg(v_x_902_, v___x_907_, v___x_908_, v_x_903_, v_x_904_);
return v___x_909_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__18(lean_object* v___y_913_, lean_object* v_as_914_, size_t v_i_915_, size_t v_stop_916_, lean_object* v_b_917_){
_start:
{
lean_object* v___y_919_; uint8_t v___x_923_; 
v___x_923_ = lean_usize_dec_eq(v_i_915_, v_stop_916_);
if (v___x_923_ == 0)
{
lean_object* v_fst_924_; lean_object* v_snd_925_; lean_object* v___x_926_; lean_object* v___y_928_; lean_object* v___y_929_; lean_object* v___y_945_; lean_object* v_f_950_; 
v_fst_924_ = lean_ctor_get(v_b_917_, 0);
v_snd_925_ = lean_ctor_get(v_b_917_, 1);
v___x_926_ = lean_array_uget_borrowed(v_as_914_, v_i_915_);
v_f_950_ = lean_ctor_get(v___x_926_, 0);
lean_inc(v_f_950_);
v___y_945_ = v_f_950_;
goto v___jp_944_;
v___jp_927_:
{
uint8_t v___x_930_; 
v___x_930_ = l_Lean_isExtern(v___y_913_, v___y_929_);
if (v___x_930_ == 0)
{
lean_dec(v___y_928_);
v___y_919_ = v_b_917_;
goto v___jp_918_;
}
else
{
lean_object* v___x_932_; uint8_t v_isShared_933_; uint8_t v_isSharedCheck_941_; 
lean_inc(v_snd_925_);
lean_inc(v_fst_924_);
v_isSharedCheck_941_ = !lean_is_exclusive(v_b_917_);
if (v_isSharedCheck_941_ == 0)
{
lean_object* v_unused_942_; lean_object* v_unused_943_; 
v_unused_942_ = lean_ctor_get(v_b_917_, 1);
lean_dec(v_unused_942_);
v_unused_943_ = lean_ctor_get(v_b_917_, 0);
lean_dec(v_unused_943_);
v___x_932_ = v_b_917_;
v_isShared_933_ = v_isSharedCheck_941_;
goto v_resetjp_931_;
}
else
{
lean_dec(v_b_917_);
v___x_932_ = lean_box(0);
v_isShared_933_ = v_isSharedCheck_941_;
goto v_resetjp_931_;
}
v_resetjp_931_:
{
lean_object* v___x_934_; lean_object* v___x_935_; lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___x_939_; 
lean_inc_n(v___x_926_, 2);
v___x_934_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_934_, 0, v___x_926_);
lean_ctor_set(v___x_934_, 1, v_fst_924_);
v___x_935_ = lean_thunk_get_own(v_snd_925_);
lean_dec(v_snd_925_);
v___x_936_ = l_Lean_PersistentHashMap_insert___at___00main_spec__17___redArg(v___x_935_, v___y_928_, v___x_926_);
v___x_937_ = lean_thunk_pure(v___x_936_);
if (v_isShared_933_ == 0)
{
lean_ctor_set(v___x_932_, 1, v___x_937_);
lean_ctor_set(v___x_932_, 0, v___x_934_);
v___x_939_ = v___x_932_;
goto v_reusejp_938_;
}
else
{
lean_object* v_reuseFailAlloc_940_; 
v_reuseFailAlloc_940_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_940_, 0, v___x_934_);
lean_ctor_set(v_reuseFailAlloc_940_, 1, v___x_937_);
v___x_939_ = v_reuseFailAlloc_940_;
goto v_reusejp_938_;
}
v_reusejp_938_:
{
v___y_919_ = v___x_939_;
goto v___jp_918_;
}
}
}
}
v___jp_944_:
{
if (lean_obj_tag(v___y_945_) == 1)
{
lean_object* v_pre_946_; lean_object* v_str_947_; lean_object* v___x_948_; uint8_t v___x_949_; 
v_pre_946_ = lean_ctor_get(v___y_945_, 0);
v_str_947_ = lean_ctor_get(v___y_945_, 1);
v___x_948_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__18___closed__0));
v___x_949_ = lean_string_dec_eq(v_str_947_, v___x_948_);
if (v___x_949_ == 0)
{
lean_inc_ref(v___y_945_);
v___y_928_ = v___y_945_;
v___y_929_ = v___y_945_;
goto v___jp_927_;
}
else
{
lean_inc(v_pre_946_);
v___y_928_ = v___y_945_;
v___y_929_ = v_pre_946_;
goto v___jp_927_;
}
}
else
{
lean_inc(v___y_945_);
v___y_928_ = v___y_945_;
v___y_929_ = v___y_945_;
goto v___jp_927_;
}
}
}
else
{
return v_b_917_;
}
v___jp_918_:
{
size_t v___x_920_; size_t v___x_921_; 
v___x_920_ = ((size_t)1ULL);
v___x_921_ = lean_usize_add(v_i_915_, v___x_920_);
v_i_915_ = v___x_921_;
v_b_917_ = v___y_919_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__18___boxed(lean_object* v___y_951_, lean_object* v_as_952_, lean_object* v_i_953_, lean_object* v_stop_954_, lean_object* v_b_955_){
_start:
{
size_t v_i_boxed_956_; size_t v_stop_boxed_957_; lean_object* v_res_958_; 
v_i_boxed_956_ = lean_unbox_usize(v_i_953_);
lean_dec(v_i_953_);
v_stop_boxed_957_ = lean_unbox_usize(v_stop_954_);
lean_dec(v_stop_954_);
v_res_958_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__18(v___y_951_, v_as_952_, v_i_boxed_956_, v_stop_boxed_957_, v_b_955_);
lean_dec_ref(v_as_952_);
lean_dec_ref(v___y_951_);
return v_res_958_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__5_spec__7(lean_object* v_o_959_, lean_object* v_k_960_, lean_object* v_v_961_){
_start:
{
lean_object* v_map_962_; uint8_t v_hasTrace_963_; lean_object* v___x_965_; uint8_t v_isShared_966_; uint8_t v_isSharedCheck_977_; 
v_map_962_ = lean_ctor_get(v_o_959_, 0);
v_hasTrace_963_ = lean_ctor_get_uint8(v_o_959_, sizeof(void*)*1);
v_isSharedCheck_977_ = !lean_is_exclusive(v_o_959_);
if (v_isSharedCheck_977_ == 0)
{
v___x_965_ = v_o_959_;
v_isShared_966_ = v_isSharedCheck_977_;
goto v_resetjp_964_;
}
else
{
lean_inc(v_map_962_);
lean_dec(v_o_959_);
v___x_965_ = lean_box(0);
v_isShared_966_ = v_isSharedCheck_977_;
goto v_resetjp_964_;
}
v_resetjp_964_:
{
lean_object* v___x_967_; lean_object* v___x_968_; 
v___x_967_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_967_, 0, v_v_961_);
lean_inc(v_k_960_);
v___x_968_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_960_, v___x_967_, v_map_962_);
if (v_hasTrace_963_ == 0)
{
lean_object* v___x_969_; uint8_t v___x_970_; lean_object* v___x_972_; 
v___x_969_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__3_spec__4___closed__1));
v___x_970_ = l_Lean_Name_isPrefixOf(v___x_969_, v_k_960_);
lean_dec(v_k_960_);
if (v_isShared_966_ == 0)
{
lean_ctor_set(v___x_965_, 0, v___x_968_);
v___x_972_ = v___x_965_;
goto v_reusejp_971_;
}
else
{
lean_object* v_reuseFailAlloc_973_; 
v_reuseFailAlloc_973_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_973_, 0, v___x_968_);
v___x_972_ = v_reuseFailAlloc_973_;
goto v_reusejp_971_;
}
v_reusejp_971_:
{
lean_ctor_set_uint8(v___x_972_, sizeof(void*)*1, v___x_970_);
return v___x_972_;
}
}
else
{
lean_object* v___x_975_; 
lean_dec(v_k_960_);
if (v_isShared_966_ == 0)
{
lean_ctor_set(v___x_965_, 0, v___x_968_);
v___x_975_ = v___x_965_;
goto v_reusejp_974_;
}
else
{
lean_object* v_reuseFailAlloc_976_; 
v_reuseFailAlloc_976_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_976_, 0, v___x_968_);
lean_ctor_set_uint8(v_reuseFailAlloc_976_, sizeof(void*)*1, v_hasTrace_963_);
v___x_975_ = v_reuseFailAlloc_976_;
goto v_reusejp_974_;
}
v_reusejp_974_:
{
return v___x_975_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00main_spec__5(lean_object* v_opts_978_, lean_object* v_opt_979_, lean_object* v_val_980_){
_start:
{
lean_object* v_name_981_; lean_object* v___x_982_; 
v_name_981_ = lean_ctor_get(v_opt_979_, 0);
lean_inc(v_name_981_);
lean_dec_ref(v_opt_979_);
v___x_982_ = l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__5_spec__7(v_opts_978_, v_name_981_, v_val_980_);
return v___x_982_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_eprint___at___00IO_eprintln___at___00main_spec__8_spec__13(lean_object* v_s_983_){
_start:
{
lean_object* v___x_985_; lean_object* v_putStr_986_; lean_object* v___x_987_; 
v___x_985_ = lean_get_stderr();
v_putStr_986_ = lean_ctor_get(v___x_985_, 4);
lean_inc_ref(v_putStr_986_);
lean_dec_ref(v___x_985_);
v___x_987_ = lean_apply_2(v_putStr_986_, v_s_983_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_987_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_987_);
lean_dec_ref(v___x_987_);
return _res;
}
}
LEAN_EXPORT lean_object* l_IO_eprint___at___00IO_eprintln___at___00main_spec__8_spec__13___boxed(lean_object* v_s_988_, lean_object* v_a_989_){
_start:
{
lean_object* v_res_990_; 
{
struct lean_results_1 _res = l_IO_eprint___at___00IO_eprintln___at___00main_spec__8_spec__13(v_s_988_);
v_res_990_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_990_, 0, _res.v0);
}
return v_res_990_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_eprintln___at___00main_spec__8(lean_object* v_s_991_){
_start:
{
uint32_t v___x_993_; lean_object* v___x_994_; 
v___x_993_ = 10;
v___x_994_ = lean_string_push(v_s_991_, v___x_993_);
return l_IO_eprint___at___00IO_eprintln___at___00main_spec__8_spec__13(v___x_994_);
}
}
LEAN_EXPORT lean_object* l_IO_eprintln___at___00main_spec__8___boxed(lean_object* v_s_997_, lean_object* v_a_998_){
_start:
{
lean_object* v_res_999_; 
{
struct lean_results_1 _res = l_IO_eprintln___at___00main_spec__8(v_s_997_);
v_res_999_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_999_, 0, _res.v0);
}
return v_res_999_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__19(lean_object* v_as_1000_, size_t v_i_1001_, size_t v_stop_1002_, lean_object* v_b_1003_){
_start:
{
uint8_t v___x_1004_; 
v___x_1004_ = lean_usize_dec_eq(v_i_1001_, v_stop_1002_);
if (v___x_1004_ == 0)
{
lean_object* v___x_1005_; lean_object* v_name_1006_; lean_object* v___x_1007_; size_t v___x_1008_; size_t v___x_1009_; 
v___x_1005_ = lean_array_uget_borrowed(v_as_1000_, v_i_1001_);
v_name_1006_ = lean_ctor_get(v___x_1005_, 0);
lean_inc(v_name_1006_);
v___x_1007_ = l_Lean_Compiler_LCNF_setDeclPublic(v_b_1003_, v_name_1006_);
v___x_1008_ = ((size_t)1ULL);
v___x_1009_ = lean_usize_add(v_i_1001_, v___x_1008_);
v_i_1001_ = v___x_1009_;
v_b_1003_ = v___x_1007_;
goto _start;
}
else
{
return v_b_1003_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__19___boxed(lean_object* v_as_1011_, lean_object* v_i_1012_, lean_object* v_stop_1013_, lean_object* v_b_1014_){
_start:
{
size_t v_i_boxed_1015_; size_t v_stop_boxed_1016_; lean_object* v_res_1017_; 
v_i_boxed_1015_ = lean_unbox_usize(v_i_1012_);
lean_dec(v_i_1012_);
v_stop_boxed_1016_ = lean_unbox_usize(v_stop_1013_);
lean_dec(v_stop_1013_);
v_res_1017_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__19(v_as_1011_, v_i_boxed_1015_, v_stop_boxed_1016_, v_b_1014_);
lean_dec_ref(v_as_1011_);
return v_res_1017_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__20(lean_object* v_opts_1018_, lean_object* v_opt_1019_){
_start:
{
lean_object* v_name_1020_; lean_object* v_defValue_1021_; lean_object* v_map_1022_; lean_object* v___x_1023_; 
v_name_1020_ = lean_ctor_get(v_opt_1019_, 0);
v_defValue_1021_ = lean_ctor_get(v_opt_1019_, 1);
v_map_1022_ = lean_ctor_get(v_opts_1018_, 0);
v___x_1023_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1022_, v_name_1020_);
if (!lean_is_scalar(v___x_1023_))
{
lean_object* v_val_1025_; 
v_val_1025_ = lean_ctor_get(v___x_1023_, 0);
lean_inc(v_val_1025_);
lean_dec_ref_known(v___x_1023_, 1);
if (lean_obj_tag(v_val_1025_) == 1)
{
uint8_t v_v_1026_; 
v_v_1026_ = lean_ctor_get_uint8(v_val_1025_, 0);
lean_dec_ref_known(v_val_1025_, 0);
return v_v_1026_;
}
else
{
uint8_t v___x_1027_; 
lean_dec(v_val_1025_);
v___x_1027_ = lean_unbox(v_defValue_1021_);
return v___x_1027_;
}
}
else
{
uint8_t v___x_1024_; 
v___x_1024_ = lean_unbox(v_defValue_1021_);
return v___x_1024_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__20___boxed(lean_object* v_opts_1028_, lean_object* v_opt_1029_){
_start:
{
uint8_t v_res_1030_; lean_object* v_r_1031_; 
v_res_1030_ = l_Lean_Option_get___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__20(v_opts_1028_, v_opt_1029_);
lean_dec_ref(v_opt_1029_);
lean_dec_ref(v_opts_1028_);
v_r_1031_ = lean_box(v_res_1030_);
return v_r_1031_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0(uint8_t v_suppressElabErrors_1039_, lean_object* v_x_1040_){
_start:
{
if (lean_obj_tag(v_x_1040_) == 1)
{
lean_object* v_pre_1041_; 
v_pre_1041_ = lean_ctor_get(v_x_1040_, 0);
switch(lean_obj_tag(v_pre_1041_))
{
case 1:
{
lean_object* v_pre_1042_; 
v_pre_1042_ = lean_ctor_get(v_pre_1041_, 0);
switch(lean_obj_tag(v_pre_1042_))
{
case 0:
{
lean_object* v_str_1043_; lean_object* v_str_1044_; lean_object* v___x_1045_; uint8_t v___x_1046_; 
v_str_1043_ = lean_ctor_get(v_x_1040_, 1);
v_str_1044_ = lean_ctor_get(v_pre_1041_, 1);
v___x_1045_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0___closed__0));
v___x_1046_ = lean_string_dec_eq(v_str_1044_, v___x_1045_);
if (v___x_1046_ == 0)
{
lean_object* v___x_1047_; uint8_t v___x_1048_; 
v___x_1047_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0___closed__1));
v___x_1048_ = lean_string_dec_eq(v_str_1044_, v___x_1047_);
if (v___x_1048_ == 0)
{
return v___x_1048_;
}
else
{
lean_object* v___x_1049_; uint8_t v___x_1050_; 
v___x_1049_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0___closed__2));
v___x_1050_ = lean_string_dec_eq(v_str_1043_, v___x_1049_);
if (v___x_1050_ == 0)
{
return v___x_1050_;
}
else
{
return v_suppressElabErrors_1039_;
}
}
}
else
{
lean_object* v___x_1051_; uint8_t v___x_1052_; 
v___x_1051_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0___closed__3));
v___x_1052_ = lean_string_dec_eq(v_str_1043_, v___x_1051_);
if (v___x_1052_ == 0)
{
return v___x_1052_;
}
else
{
return v_suppressElabErrors_1039_;
}
}
}
case 1:
{
lean_object* v_pre_1053_; 
v_pre_1053_ = lean_ctor_get(v_pre_1042_, 0);
if (lean_obj_tag(v_pre_1053_) == 0)
{
lean_object* v_str_1054_; lean_object* v_str_1055_; lean_object* v_str_1056_; lean_object* v___x_1057_; uint8_t v___x_1058_; 
v_str_1054_ = lean_ctor_get(v_x_1040_, 1);
v_str_1055_ = lean_ctor_get(v_pre_1041_, 1);
v_str_1056_ = lean_ctor_get(v_pre_1042_, 1);
v___x_1057_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0___closed__4));
v___x_1058_ = lean_string_dec_eq(v_str_1056_, v___x_1057_);
if (v___x_1058_ == 0)
{
return v___x_1058_;
}
else
{
lean_object* v___x_1059_; uint8_t v___x_1060_; 
v___x_1059_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0___closed__5));
v___x_1060_ = lean_string_dec_eq(v_str_1055_, v___x_1059_);
if (v___x_1060_ == 0)
{
return v___x_1060_;
}
else
{
lean_object* v___x_1061_; uint8_t v___x_1062_; 
v___x_1061_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0___closed__6));
v___x_1062_ = lean_string_dec_eq(v_str_1054_, v___x_1061_);
if (v___x_1062_ == 0)
{
return v___x_1062_;
}
else
{
return v_suppressElabErrors_1039_;
}
}
}
}
else
{
uint8_t v___x_1063_; 
v___x_1063_ = 0;
return v___x_1063_;
}
}
default: 
{
uint8_t v___x_1064_; 
v___x_1064_ = 0;
return v___x_1064_;
}
}
}
case 0:
{
lean_object* v_str_1065_; lean_object* v___x_1066_; uint8_t v___x_1067_; 
v_str_1065_ = lean_ctor_get(v_x_1040_, 1);
v___x_1066_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__3_spec__4___closed__0));
v___x_1067_ = lean_string_dec_eq(v_str_1065_, v___x_1066_);
if (v___x_1067_ == 0)
{
return v___x_1067_;
}
else
{
return v_suppressElabErrors_1039_;
}
}
default: 
{
uint8_t v___x_1068_; 
v___x_1068_ = 0;
return v___x_1068_;
}
}
}
else
{
uint8_t v___x_1069_; 
v___x_1069_ = 0;
return v___x_1069_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0___boxed(lean_object* v_suppressElabErrors_1070_, lean_object* v_x_1071_){
_start:
{
uint8_t v_suppressElabErrors_boxed_1072_; uint8_t v_res_1073_; lean_object* v_r_1074_; 
v_suppressElabErrors_boxed_1072_ = lean_unbox(v_suppressElabErrors_1070_);
v_res_1073_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0(v_suppressElabErrors_boxed_1072_, v_x_1071_);
lean_dec(v_x_1071_);
v_r_1074_ = lean_box(v_res_1073_);
return v_r_1074_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__0(void){
_start:
{
lean_object* v___x_1075_; 
v___x_1075_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1075_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__1(void){
_start:
{
lean_object* v___x_1076_; lean_object* v___x_1077_; 
v___x_1076_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__0);
v___x_1077_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1077_, 0, v___x_1076_);
return v___x_1077_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__2(void){
_start:
{
lean_object* v___x_1078_; lean_object* v___x_1079_; lean_object* v___x_1080_; 
v___x_1078_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__1);
v___x_1079_ = lean_unsigned_to_nat(0u);
v___x_1080_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_1080_, 0, v___x_1079_);
lean_ctor_set(v___x_1080_, 1, v___x_1079_);
lean_ctor_set(v___x_1080_, 2, v___x_1079_);
lean_ctor_set(v___x_1080_, 3, v___x_1079_);
lean_ctor_set(v___x_1080_, 4, v___x_1078_);
lean_ctor_set(v___x_1080_, 5, v___x_1078_);
lean_ctor_set(v___x_1080_, 6, v___x_1078_);
lean_ctor_set(v___x_1080_, 7, v___x_1078_);
lean_ctor_set(v___x_1080_, 8, v___x_1078_);
lean_ctor_set(v___x_1080_, 9, v___x_1078_);
lean_ctor_set(v___x_1080_, 10, v___x_1078_);
return v___x_1080_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__3(void){
_start:
{
lean_object* v___x_1081_; lean_object* v___x_1082_; lean_object* v___x_1083_; 
v___x_1081_ = lean_unsigned_to_nat(32u);
v___x_1082_ = lean_mk_empty_array_with_capacity(v___x_1081_);
v___x_1083_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1083_, 0, v___x_1082_);
return v___x_1083_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__4(void){
_start:
{
size_t v___x_1084_; lean_object* v___x_1085_; lean_object* v___x_1086_; lean_object* v___x_1087_; lean_object* v___x_1088_; lean_object* v___x_1089_; 
v___x_1084_ = ((size_t)5ULL);
v___x_1085_ = lean_unsigned_to_nat(0u);
v___x_1086_ = lean_unsigned_to_nat(32u);
v___x_1087_ = lean_mk_empty_array_with_capacity(v___x_1086_);
v___x_1088_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__3);
v___x_1089_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1089_, 0, v___x_1088_);
lean_ctor_set(v___x_1089_, 1, v___x_1087_);
lean_ctor_set(v___x_1089_, 2, v___x_1085_);
lean_ctor_set(v___x_1089_, 3, v___x_1085_);
lean_ctor_set_usize(v___x_1089_, 4, v___x_1084_);
return v___x_1089_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__5(void){
_start:
{
lean_object* v___x_1090_; lean_object* v___x_1091_; lean_object* v___x_1092_; lean_object* v___x_1093_; 
v___x_1090_ = lean_box(1);
v___x_1091_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__4);
v___x_1092_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__1);
v___x_1093_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1093_, 0, v___x_1092_);
lean_ctor_set(v___x_1093_, 1, v___x_1091_);
lean_ctor_set(v___x_1093_, 2, v___x_1090_);
return v___x_1093_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61(lean_object* v_msgData_1094_, lean_object* v___y_1095_, lean_object* v___y_1096_){
_start:
{
lean_object* v___x_1098_; lean_object* v_toCold_1099_; lean_object* v_env_1100_; lean_object* v_options_1101_; uint8_t v___x_1102_; lean_object* v_env_1103_; lean_object* v___x_1104_; lean_object* v___x_1105_; lean_object* v___x_1106_; lean_object* v___x_1107_; uint8_t v_tag_1108_; 
v___x_1098_ = lean_st_ref_get(v___y_1096_);
v_toCold_1099_ = lean_ctor_get(v___y_1095_, 0);
v_env_1100_ = lean_ctor_get(v___x_1098_, 0);
lean_inc_ref(v_env_1100_);
lean_dec(v___x_1098_);
v_options_1101_ = lean_ctor_get(v_toCold_1099_, 2);
v___x_1102_ = 0;
v_env_1103_ = l_Lean_Environment_setRecordingDeps(v_env_1100_, v___x_1102_);
v___x_1104_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__2);
v___x_1105_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__5, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__5);
lean_inc_ref(v_options_1101_);
v___x_1106_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1106_, 0, v_env_1103_);
lean_ctor_set(v___x_1106_, 1, v___x_1104_);
lean_ctor_set(v___x_1106_, 2, v___x_1105_);
lean_ctor_set(v___x_1106_, 3, v_options_1101_);
v___x_1107_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1107_, 0, v___x_1106_);
lean_ctor_set(v___x_1107_, 1, v_msgData_1094_);
v_tag_1108_ = 0;
struct lean_results_1 _res = {v___x_1107_, v_tag_1108_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___boxed(lean_object* v_msgData_1109_, lean_object* v___y_1110_, lean_object* v___y_1111_, lean_object* v___y_1112_){
_start:
{
lean_object* v_res_1113_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61(v_msgData_1109_, v___y_1110_, v___y_1111_);
v_res_1113_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1113_, 0, _res.v0);
}
lean_dec(v___y_1111_);
lean_dec_ref(v___y_1110_);
return v_res_1113_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48(lean_object* v_ref_1115_, lean_object* v_msgData_1116_, uint8_t v_severity_1117_, uint8_t v_isSilent_1118_, lean_object* v___y_1119_, lean_object* v___y_1120_){
_start:
{
lean_object* v___y_1123_; lean_object* v___y_1124_; uint8_t v___y_1125_; lean_object* v___y_1126_; lean_object* v___y_1127_; lean_object* v___y_1128_; uint8_t v___y_1129_; lean_object* v_toCold_1130_; lean_object* v___y_1131_; lean_object* v___y_1160_; lean_object* v___y_1161_; uint8_t v___y_1162_; lean_object* v___y_1163_; uint8_t v___y_1164_; lean_object* v___y_1165_; uint8_t v___y_1166_; lean_object* v___y_1167_; uint8_t v___y_1181_; lean_object* v___y_1182_; lean_object* v___y_1183_; lean_object* v___y_1184_; uint8_t v___y_1185_; uint8_t v___y_1186_; lean_object* v___y_1187_; uint8_t v___y_1191_; uint8_t v___y_1192_; uint8_t v___x_1202_; uint8_t v___y_1204_; uint8_t v___x_1210_; 
v___x_1202_ = 2;
v___x_1210_ = l_Lean_instBEqMessageSeverity_beq(v_severity_1117_, v___x_1202_);
if (v___x_1210_ == 0)
{
v___y_1204_ = v___x_1210_;
goto v___jp_1203_;
}
else
{
uint8_t v___x_1211_; 
lean_inc_ref(v_msgData_1116_);
v___x_1211_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_1116_);
if (v___x_1211_ == 0)
{
v___y_1204_ = v___x_1211_;
goto v___jp_1203_;
}
else
{
lean_object* v___x_1212_; uint8_t v_tag_1213_; 
lean_dec_ref(v_msgData_1116_);
v___x_1212_ = lean_box(0);
v_tag_1213_ = 0;
struct lean_results_1 _res = {v___x_1212_, v_tag_1213_};
return _res;
}
}
v___jp_1122_:
{
lean_object* v_currNamespace_1132_; lean_object* v_openDecls_1133_; lean_object* v___x_1134_; lean_object* v___x_1135_; lean_object* v___x_1136_; lean_object* v___x_1137_; lean_object* v_env_1138_; lean_object* v_nextMacroScope_1139_; lean_object* v_ngen_1140_; lean_object* v_auxDeclNGen_1141_; lean_object* v_traceState_1142_; lean_object* v_cache_1143_; lean_object* v_recordedDeps_1144_; lean_object* v_messages_1145_; lean_object* v_infoState_1146_; lean_object* v_snapshotTasks_1147_; lean_object* v___x_1149_; uint8_t v_isShared_1150_; uint8_t v_isSharedCheck_1158_; 
v_currNamespace_1132_ = lean_ctor_get(v_toCold_1130_, 4);
v_openDecls_1133_ = lean_ctor_get(v_toCold_1130_, 5);
lean_inc(v_openDecls_1133_);
lean_inc(v_currNamespace_1132_);
v___x_1134_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1134_, 0, v_currNamespace_1132_);
lean_ctor_set(v___x_1134_, 1, v_openDecls_1133_);
v___x_1135_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1135_, 0, v___x_1134_);
lean_ctor_set(v___x_1135_, 1, v___y_1124_);
lean_inc_ref(v___y_1127_);
lean_inc_ref(v___y_1126_);
v___x_1136_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_1136_, 0, v___y_1126_);
lean_ctor_set(v___x_1136_, 1, v___y_1128_);
lean_ctor_set(v___x_1136_, 2, v___y_1123_);
lean_ctor_set(v___x_1136_, 3, v___y_1127_);
lean_ctor_set(v___x_1136_, 4, v___x_1135_);
lean_ctor_set_uint8(v___x_1136_, sizeof(void*)*5, v___y_1125_);
lean_ctor_set_uint8(v___x_1136_, sizeof(void*)*5 + 1, v___y_1129_);
lean_ctor_set_uint8(v___x_1136_, sizeof(void*)*5 + 2, v_isSilent_1118_);
v___x_1137_ = lean_st_ref_take(v___y_1131_);
v_env_1138_ = lean_ctor_get(v___x_1137_, 0);
v_nextMacroScope_1139_ = lean_ctor_get(v___x_1137_, 1);
v_ngen_1140_ = lean_ctor_get(v___x_1137_, 2);
v_auxDeclNGen_1141_ = lean_ctor_get(v___x_1137_, 3);
v_traceState_1142_ = lean_ctor_get(v___x_1137_, 4);
v_cache_1143_ = lean_ctor_get(v___x_1137_, 5);
v_recordedDeps_1144_ = lean_ctor_get(v___x_1137_, 6);
v_messages_1145_ = lean_ctor_get(v___x_1137_, 7);
v_infoState_1146_ = lean_ctor_get(v___x_1137_, 8);
v_snapshotTasks_1147_ = lean_ctor_get(v___x_1137_, 9);
v_isSharedCheck_1158_ = !lean_is_exclusive(v___x_1137_);
if (v_isSharedCheck_1158_ == 0)
{
v___x_1149_ = v___x_1137_;
v_isShared_1150_ = v_isSharedCheck_1158_;
goto v_resetjp_1148_;
}
else
{
lean_inc(v_snapshotTasks_1147_);
lean_inc(v_infoState_1146_);
lean_inc(v_messages_1145_);
lean_inc(v_recordedDeps_1144_);
lean_inc(v_cache_1143_);
lean_inc(v_traceState_1142_);
lean_inc(v_auxDeclNGen_1141_);
lean_inc(v_ngen_1140_);
lean_inc(v_nextMacroScope_1139_);
lean_inc(v_env_1138_);
lean_dec(v___x_1137_);
v___x_1149_ = lean_box(0);
v_isShared_1150_ = v_isSharedCheck_1158_;
goto v_resetjp_1148_;
}
v_resetjp_1148_:
{
lean_object* v___x_1151_; lean_object* v___x_1152_; lean_object* v___x_1154_; 
v___x_1151_ = lean_box(0);
v___x_1152_ = l_Lean_MessageLog_add(v___x_1136_, v_messages_1145_);
if (v_isShared_1150_ == 0)
{
lean_ctor_set(v___x_1149_, 7, v___x_1152_);
v___x_1154_ = v___x_1149_;
goto v_reusejp_1153_;
}
else
{
lean_object* v_reuseFailAlloc_1157_; 
v_reuseFailAlloc_1157_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1157_, 0, v_env_1138_);
lean_ctor_set(v_reuseFailAlloc_1157_, 1, v_nextMacroScope_1139_);
lean_ctor_set(v_reuseFailAlloc_1157_, 2, v_ngen_1140_);
lean_ctor_set(v_reuseFailAlloc_1157_, 3, v_auxDeclNGen_1141_);
lean_ctor_set(v_reuseFailAlloc_1157_, 4, v_traceState_1142_);
lean_ctor_set(v_reuseFailAlloc_1157_, 5, v_cache_1143_);
lean_ctor_set(v_reuseFailAlloc_1157_, 6, v_recordedDeps_1144_);
lean_ctor_set(v_reuseFailAlloc_1157_, 7, v___x_1152_);
lean_ctor_set(v_reuseFailAlloc_1157_, 8, v_infoState_1146_);
lean_ctor_set(v_reuseFailAlloc_1157_, 9, v_snapshotTasks_1147_);
v___x_1154_ = v_reuseFailAlloc_1157_;
goto v_reusejp_1153_;
}
v_reusejp_1153_:
{
lean_object* v___x_1155_; uint8_t v_tag_1156_; 
v___x_1155_ = lean_st_ref_put(v___y_1131_, v___x_1154_);
v_tag_1156_ = 0;
struct lean_results_1 _res = {v___x_1151_, v_tag_1156_};
return _res;
}
}
}
v___jp_1159_:
{
lean_object* v_fileName_1168_; lean_object* v_fileMap_1169_; lean_object* v___x_1170_; lean_object* v___y_1171_; uint8_t v___y_1172_; lean_object* v___x_1173_; lean_object* v___x_1174_; lean_object* v___x_1175_; lean_object* v___x_1176_; 
v_fileName_1168_ = lean_ctor_get(v___y_1165_, 0);
v_fileMap_1169_ = lean_ctor_get(v___y_1165_, 1);
v___x_1170_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_1116_);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61(v___x_1170_, v___y_1119_, v___y_1120_);
v___y_1171_ = _res.v0;
v___y_1172_ = _res.v1;
}
lean_inc_ref_n(v_fileMap_1169_, 2);
v___x_1173_ = l_Lean_FileMap_toPosition(v_fileMap_1169_, v___y_1163_);
lean_dec(v___y_1163_);
v___x_1174_ = l_Lean_FileMap_toPosition(v_fileMap_1169_, v___y_1167_);
lean_dec(v___y_1167_);
v___x_1175_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1175_, 0, v___x_1174_);
v___x_1176_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___closed__0));
if (v___y_1162_ == 0)
{
lean_dec_ref(v___y_1160_);
v___y_1123_ = v___x_1175_;
v___y_1124_ = v___y_1171_;
v___y_1125_ = v___y_1164_;
v___y_1126_ = v_fileName_1168_;
v___y_1127_ = v___x_1176_;
v___y_1128_ = v___x_1173_;
v___y_1129_ = v___y_1166_;
v_toCold_1130_ = v___y_1161_;
v___y_1131_ = v___y_1120_;
goto v___jp_1122_;
}
else
{
uint8_t v___x_1177_; 
lean_inc(v___y_1171_);
v___x_1177_ = l_Lean_MessageData_hasTag(v___y_1160_, v___y_1171_);
if (v___x_1177_ == 0)
{
lean_object* v___x_1178_; uint8_t v_tag_1179_; 
lean_dec_ref_known(v___x_1175_, 1);
lean_dec_ref(v___x_1173_);
lean_dec(v___y_1171_);
v___x_1178_ = lean_box(0);
v_tag_1179_ = 0;
struct lean_results_1 _res = {v___x_1178_, v_tag_1179_};
return _res;
}
else
{
v___y_1123_ = v___x_1175_;
v___y_1124_ = v___y_1171_;
v___y_1125_ = v___y_1164_;
v___y_1126_ = v_fileName_1168_;
v___y_1127_ = v___x_1176_;
v___y_1128_ = v___x_1173_;
v___y_1129_ = v___y_1166_;
v_toCold_1130_ = v___y_1161_;
v___y_1131_ = v___y_1120_;
goto v___jp_1122_;
}
}
}
v___jp_1180_:
{
lean_object* v___x_1188_; 
v___x_1188_ = l_Lean_Syntax_getTailPos_x3f(v___y_1184_, v___y_1185_);
lean_dec(v___y_1184_);
if (!lean_is_scalar(v___x_1188_))
{
lean_object* v_val_1189_; 
v_val_1189_ = lean_ctor_get(v___x_1188_, 0);
lean_inc(v_val_1189_);
lean_dec_ref_known(v___x_1188_, 1);
v___y_1160_ = v___y_1182_;
v___y_1161_ = v___y_1183_;
v___y_1162_ = v___y_1181_;
v___y_1163_ = v___y_1187_;
v___y_1164_ = v___y_1185_;
v___y_1165_ = v___y_1183_;
v___y_1166_ = v___y_1186_;
v___y_1167_ = v_val_1189_;
goto v___jp_1159_;
}
else
{
lean_inc(v___y_1187_);
v___y_1160_ = v___y_1182_;
v___y_1161_ = v___y_1183_;
v___y_1162_ = v___y_1181_;
v___y_1163_ = v___y_1187_;
v___y_1164_ = v___y_1185_;
v___y_1165_ = v___y_1183_;
v___y_1166_ = v___y_1186_;
v___y_1167_ = v___y_1187_;
goto v___jp_1159_;
}
}
v___jp_1190_:
{
lean_object* v_toCold_1193_; lean_object* v_ref_1194_; uint8_t v_suppressElabErrors_1195_; lean_object* v___x_1196_; lean_object* v___f_1197_; lean_object* v_ref_1198_; lean_object* v___x_1199_; 
v_toCold_1193_ = lean_ctor_get(v___y_1119_, 0);
v_ref_1194_ = lean_ctor_get(v___y_1119_, 2);
v_suppressElabErrors_1195_ = lean_ctor_get_uint8(v___y_1119_, sizeof(void*)*3 + 2);
v___x_1196_ = lean_box(v_suppressElabErrors_1195_);
v___f_1197_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1197_, 0, v___x_1196_);
v_ref_1198_ = l_Lean_replaceRef(v_ref_1115_, v_ref_1194_);
v___x_1199_ = l_Lean_Syntax_getPos_x3f(v_ref_1198_, v___y_1191_);
if (!lean_is_scalar(v___x_1199_))
{
lean_object* v_val_1201_; 
v_val_1201_ = lean_ctor_get(v___x_1199_, 0);
lean_inc(v_val_1201_);
lean_dec_ref_known(v___x_1199_, 1);
v___y_1181_ = v_suppressElabErrors_1195_;
v___y_1182_ = v___f_1197_;
v___y_1183_ = v_toCold_1193_;
v___y_1184_ = v_ref_1198_;
v___y_1185_ = v___y_1191_;
v___y_1186_ = v___y_1192_;
v___y_1187_ = v_val_1201_;
goto v___jp_1180_;
}
else
{
lean_object* v___x_1200_; 
v___x_1200_ = lean_unsigned_to_nat(0u);
v___y_1181_ = v_suppressElabErrors_1195_;
v___y_1182_ = v___f_1197_;
v___y_1183_ = v_toCold_1193_;
v___y_1184_ = v_ref_1198_;
v___y_1185_ = v___y_1191_;
v___y_1186_ = v___y_1192_;
v___y_1187_ = v___x_1200_;
goto v___jp_1180_;
}
}
v___jp_1203_:
{
uint8_t v___x_1205_; uint8_t v___x_1206_; 
v___x_1205_ = 1;
v___x_1206_ = l_Lean_instBEqMessageSeverity_beq(v_severity_1117_, v___x_1205_);
if (v___x_1206_ == 0)
{
v___y_1191_ = v___y_1204_;
v___y_1192_ = v_severity_1117_;
goto v___jp_1190_;
}
else
{
lean_object* v___x_1207_; lean_object* v___x_1208_; uint8_t v___x_1209_; 
v___x_1207_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1119_);
v___x_1208_ = l_Lean_warningAsError;
v___x_1209_ = l_Lean_Option_get___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__20(v___x_1207_, v___x_1208_);
lean_dec_ref(v___x_1207_);
if (v___x_1209_ == 0)
{
v___y_1191_ = v___y_1204_;
v___y_1192_ = v_severity_1117_;
goto v___jp_1190_;
}
else
{
v___y_1191_ = v___y_1204_;
v___y_1192_ = v___x_1202_;
goto v___jp_1190_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___boxed(lean_object* v_ref_1214_, lean_object* v_msgData_1215_, lean_object* v_severity_1216_, lean_object* v_isSilent_1217_, lean_object* v___y_1218_, lean_object* v___y_1219_, lean_object* v___y_1220_){
_start:
{
uint8_t v_severity_boxed_1221_; uint8_t v_isSilent_boxed_1222_; lean_object* v_res_1223_; 
v_severity_boxed_1221_ = lean_unbox(v_severity_1216_);
v_isSilent_boxed_1222_ = lean_unbox(v_isSilent_1217_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48(v_ref_1214_, v_msgData_1215_, v_severity_boxed_1221_, v_isSilent_boxed_1222_, v___y_1218_, v___y_1219_);
v_res_1223_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1223_, 0, _res.v0);
}
lean_dec(v___y_1219_);
lean_dec_ref(v___y_1218_);
lean_dec(v_ref_1214_);
return v_res_1223_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35(lean_object* v_msgData_1224_, uint8_t v_severity_1225_, uint8_t v_isSilent_1226_, lean_object* v___y_1227_, lean_object* v___y_1228_){
_start:
{
lean_object* v_ref_1230_; 
v_ref_1230_ = lean_ctor_get(v___y_1227_, 2);
return l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48(v_ref_1230_, v_msgData_1224_, v_severity_1225_, v_isSilent_1226_, v___y_1227_, v___y_1228_);
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35___boxed(lean_object* v_msgData_1233_, lean_object* v_severity_1234_, lean_object* v_isSilent_1235_, lean_object* v___y_1236_, lean_object* v___y_1237_, lean_object* v___y_1238_){
_start:
{
uint8_t v_severity_boxed_1239_; uint8_t v_isSilent_boxed_1240_; lean_object* v_res_1241_; 
v_severity_boxed_1239_ = lean_unbox(v_severity_1234_);
v_isSilent_boxed_1240_ = lean_unbox(v_isSilent_1235_);
{
struct lean_results_1 _res = l_Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35(v_msgData_1233_, v_severity_boxed_1239_, v_isSilent_boxed_1240_, v___y_1236_, v___y_1237_);
v_res_1241_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1241_, 0, _res.v0);
}
lean_dec(v___y_1237_);
lean_dec_ref(v___y_1236_);
return v_res_1241_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logError___at___00main_spec__15(lean_object* v_msgData_1242_, lean_object* v___y_1243_, lean_object* v___y_1244_){
_start:
{
uint8_t v___x_1246_; uint8_t v___x_1247_; 
v___x_1246_ = 2;
v___x_1247_ = 0;
return l_Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35(v_msgData_1242_, v___x_1246_, v___x_1247_, v___y_1243_, v___y_1244_);
}
}
LEAN_EXPORT lean_object* l_Lean_logError___at___00main_spec__15___boxed(lean_object* v_msgData_1250_, lean_object* v___y_1251_, lean_object* v___y_1252_, lean_object* v___y_1253_){
_start:
{
lean_object* v_res_1254_; 
{
struct lean_results_1 _res = l_Lean_logError___at___00main_spec__15(v_msgData_1250_, v___y_1251_, v___y_1252_);
v_res_1254_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1254_, 0, _res.v0);
}
lean_dec(v___y_1252_);
lean_dec_ref(v___y_1251_);
return v_res_1254_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_print___at___00IO_println___at___00main_spec__1_spec__1(lean_object* v_s_1255_){
_start:
{
lean_object* v___x_1257_; lean_object* v_putStr_1258_; lean_object* v___x_1259_; 
v___x_1257_ = lean_get_stdout();
v_putStr_1258_ = lean_ctor_get(v___x_1257_, 4);
lean_inc_ref(v_putStr_1258_);
lean_dec_ref(v___x_1257_);
v___x_1259_ = lean_apply_2(v_putStr_1258_, v_s_1255_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1259_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1259_);
lean_dec_ref(v___x_1259_);
return _res;
}
}
LEAN_EXPORT lean_object* l_IO_print___at___00IO_println___at___00main_spec__1_spec__1___boxed(lean_object* v_s_1260_, lean_object* v_a_1261_){
_start:
{
lean_object* v_res_1262_; 
{
struct lean_results_1 _res = l_IO_print___at___00IO_println___at___00main_spec__1_spec__1(v_s_1260_);
v_res_1262_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1262_, 0, _res.v0);
}
return v_res_1262_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_println___at___00main_spec__1(lean_object* v_s_1263_){
_start:
{
uint32_t v___x_1265_; lean_object* v___x_1266_; 
v___x_1265_ = 10;
v___x_1266_ = lean_string_push(v_s_1263_, v___x_1265_);
return l_IO_print___at___00IO_println___at___00main_spec__1_spec__1(v___x_1266_);
}
}
LEAN_EXPORT lean_object* l_IO_println___at___00main_spec__1___boxed(lean_object* v_s_1269_, lean_object* v_a_1270_){
_start:
{
lean_object* v_res_1271_; 
{
struct lean_results_1 _res = l_IO_println___at___00main_spec__1(v_s_1269_);
v_res_1271_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1271_, 0, _res.v0);
}
return v_res_1271_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18_spec__33(lean_object* v_as_1275_, size_t v_sz_1276_, size_t v_i_1277_, lean_object* v_b_1278_){
_start:
{
uint8_t v___x_1280_; 
v___x_1280_ = lean_usize_dec_lt(v_i_1277_, v_sz_1276_);
if (v___x_1280_ == 0)
{
uint8_t v_tag_1281_; 
v_tag_1281_ = 0;
struct lean_results_1 _res = {v_b_1278_, v_tag_1281_};
return _res;
}
else
{
uint8_t v___x_1282_; lean_object* v_a_1283_; lean_object* v___x_1284_; lean_object* v___y_1285_; uint8_t v___y_1286_; 
lean_dec_ref(v_b_1278_);
v___x_1282_ = 0;
v_a_1283_ = lean_array_uget_borrowed(v_as_1275_, v_i_1277_);
lean_inc(v_a_1283_);
v___x_1284_ = l_Lean_Message_toString(v_a_1283_, v___x_1282_);
{
struct lean_results_1 _res = l_IO_eprintln___at___00main_spec__8(v___x_1284_);
v___y_1285_ = _res.v0;
v___y_1286_ = _res.v1;
}
if (v___y_1286_ == 0)
{
lean_object* v___x_1287_; size_t v___x_1288_; size_t v___x_1289_; 
lean_dec(v___y_1285_);
v___x_1287_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18_spec__33___closed__0));
v___x_1288_ = ((size_t)1ULL);
v___x_1289_ = lean_usize_add(v_i_1277_, v___x_1288_);
v_i_1277_ = v___x_1289_;
v_b_1278_ = v___x_1287_;
goto _start;
}
else
{
uint8_t v_tag_1292_; 
v_tag_1292_ = 1;
struct lean_results_1 _res = {v___y_1285_, v_tag_1292_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18_spec__33___boxed(lean_object* v_as_1293_, lean_object* v_sz_1294_, lean_object* v_i_1295_, lean_object* v_b_1296_, lean_object* v___y_1297_){
_start:
{
size_t v_sz_boxed_1298_; size_t v_i_boxed_1299_; lean_object* v_res_1300_; 
v_sz_boxed_1298_ = lean_unbox_usize(v_sz_1294_);
lean_dec(v_sz_1294_);
v_i_boxed_1299_ = lean_unbox_usize(v_i_1295_);
lean_dec(v_i_1295_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18_spec__33(v_as_1293_, v_sz_boxed_1298_, v_i_boxed_1299_, v_b_1296_);
v_res_1300_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1300_, 0, _res.v0);
}
lean_dec_ref(v_as_1293_);
return v_res_1300_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18(lean_object* v_as_1301_, size_t v_sz_1302_, size_t v_i_1303_, lean_object* v_b_1304_){
_start:
{
uint8_t v___x_1306_; 
v___x_1306_ = lean_usize_dec_lt(v_i_1303_, v_sz_1302_);
if (v___x_1306_ == 0)
{
uint8_t v_tag_1307_; 
v_tag_1307_ = 0;
struct lean_results_1 _res = {v_b_1304_, v_tag_1307_};
return _res;
}
else
{
uint8_t v___x_1308_; lean_object* v_a_1309_; lean_object* v___x_1310_; lean_object* v___y_1311_; uint8_t v___y_1312_; 
lean_dec_ref(v_b_1304_);
v___x_1308_ = 0;
v_a_1309_ = lean_array_uget_borrowed(v_as_1301_, v_i_1303_);
lean_inc(v_a_1309_);
v___x_1310_ = l_Lean_Message_toString(v_a_1309_, v___x_1308_);
{
struct lean_results_1 _res = l_IO_eprintln___at___00main_spec__8(v___x_1310_);
v___y_1311_ = _res.v0;
v___y_1312_ = _res.v1;
}
if (v___y_1312_ == 0)
{
lean_object* v___x_1313_; size_t v___x_1314_; size_t v___x_1315_; 
lean_dec(v___y_1311_);
v___x_1313_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18_spec__33___closed__0));
v___x_1314_ = ((size_t)1ULL);
v___x_1315_ = lean_usize_add(v_i_1303_, v___x_1314_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18_spec__33(v_as_1301_, v_sz_1302_, v___x_1315_, v___x_1313_);
}
else
{
uint8_t v_tag_1318_; 
v_tag_1318_ = 1;
struct lean_results_1 _res = {v___y_1311_, v_tag_1318_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18___boxed(lean_object* v_as_1319_, lean_object* v_sz_1320_, lean_object* v_i_1321_, lean_object* v_b_1322_, lean_object* v___y_1323_){
_start:
{
size_t v_sz_boxed_1324_; size_t v_i_boxed_1325_; lean_object* v_res_1326_; 
v_sz_boxed_1324_ = lean_unbox_usize(v_sz_1320_);
lean_dec(v_sz_1320_);
v_i_boxed_1325_ = lean_unbox_usize(v_i_1321_);
lean_dec(v_i_1321_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18(v_as_1319_, v_sz_boxed_1324_, v_i_boxed_1325_, v_b_1322_);
v_res_1326_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1326_, 0, _res.v0);
}
lean_dec_ref(v_as_1319_);
return v_res_1326_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15(lean_object* v_init_1327_, lean_object* v_n_1328_, lean_object* v_b_1329_){
_start:
{
if (lean_ptr_tag(v_n_1328_) == 0)
{
lean_object* v_cs_1331_; lean_object* v___x_1332_; lean_object* v___x_1333_; size_t v_sz_1334_; size_t v___x_1335_; lean_object* v___y_1336_; uint8_t v___y_1337_; 
v_cs_1331_ = lean_ctor_get(v_n_1328_, 0);
v___x_1332_ = lean_box(0);
v___x_1333_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1333_, 0, v___x_1332_);
lean_ctor_set(v___x_1333_, 1, v_b_1329_);
v_sz_1334_ = lean_array_size(v_cs_1331_);
v___x_1335_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__17(v_init_1327_, v_cs_1331_, v_sz_1334_, v___x_1335_, v___x_1333_);
v___y_1336_ = _res.v0;
v___y_1337_ = _res.v1;
}
if (v___y_1337_ == 0)
{
lean_object* v_fst_1338_; 
v_fst_1338_ = lean_ctor_get(v___y_1336_, 0);
if (!lean_is_scalar(v_fst_1338_))
{
lean_object* v_val_1342_; uint8_t v_tag_1343_; 
lean_inc_ref(v_fst_1338_);
lean_dec(v___y_1336_);
v_val_1342_ = lean_ctor_get(v_fst_1338_, 0);
lean_inc(v_val_1342_);
lean_dec_ref_known(v_fst_1338_, 1);
v_tag_1343_ = 0;
struct lean_results_1 _res = {v_val_1342_, v_tag_1343_};
return _res;
}
else
{
lean_object* v_snd_1339_; lean_object* v___x_1340_; uint8_t v_tag_1341_; 
v_snd_1339_ = lean_ctor_get(v___y_1336_, 1);
lean_inc(v_snd_1339_);
lean_dec(v___y_1336_);
v___x_1340_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1340_, 0, v_snd_1339_);
v_tag_1341_ = 0;
struct lean_results_1 _res = {v___x_1340_, v_tag_1341_};
return _res;
}
}
else
{
uint8_t v_tag_1344_; 
v_tag_1344_ = 1;
struct lean_results_1 _res = {v___y_1336_, v_tag_1344_};
return _res;
}
}
else
{
lean_object* v_vs_1345_; lean_object* v___x_1346_; lean_object* v___x_1347_; size_t v_sz_1348_; size_t v___x_1349_; lean_object* v___y_1350_; uint8_t v___y_1351_; 
v_vs_1345_ = lean_ctor_get(v_n_1328_, 0);
v___x_1346_ = lean_box(0);
v___x_1347_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1347_, 0, v___x_1346_);
lean_ctor_set(v___x_1347_, 1, v_b_1329_);
v_sz_1348_ = lean_array_size(v_vs_1345_);
v___x_1349_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18(v_vs_1345_, v_sz_1348_, v___x_1349_, v___x_1347_);
v___y_1350_ = _res.v0;
v___y_1351_ = _res.v1;
}
if (v___y_1351_ == 0)
{
lean_object* v_fst_1352_; 
v_fst_1352_ = lean_ctor_get(v___y_1350_, 0);
if (!lean_is_scalar(v_fst_1352_))
{
lean_object* v_val_1356_; uint8_t v_tag_1357_; 
lean_inc_ref(v_fst_1352_);
lean_dec(v___y_1350_);
v_val_1356_ = lean_ctor_get(v_fst_1352_, 0);
lean_inc(v_val_1356_);
lean_dec_ref_known(v_fst_1352_, 1);
v_tag_1357_ = 0;
struct lean_results_1 _res = {v_val_1356_, v_tag_1357_};
return _res;
}
else
{
lean_object* v_snd_1353_; lean_object* v___x_1354_; uint8_t v_tag_1355_; 
v_snd_1353_ = lean_ctor_get(v___y_1350_, 1);
lean_inc(v_snd_1353_);
lean_dec(v___y_1350_);
v___x_1354_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1354_, 0, v_snd_1353_);
v_tag_1355_ = 0;
struct lean_results_1 _res = {v___x_1354_, v_tag_1355_};
return _res;
}
}
else
{
uint8_t v_tag_1358_; 
v_tag_1358_ = 1;
struct lean_results_1 _res = {v___y_1350_, v_tag_1358_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__17(lean_object* v_init_1359_, lean_object* v_as_1360_, size_t v_sz_1361_, size_t v_i_1362_, lean_object* v_b_1363_){
_start:
{
uint8_t v___x_1365_; 
v___x_1365_ = lean_usize_dec_lt(v_i_1362_, v_sz_1361_);
if (v___x_1365_ == 0)
{
uint8_t v_tag_1366_; 
v_tag_1366_ = 0;
struct lean_results_1 _res = {v_b_1363_, v_tag_1366_};
return _res;
}
else
{
lean_object* v_snd_1367_; lean_object* v___x_1369_; uint8_t v_isShared_1370_; uint8_t v_isSharedCheck_1389_; 
v_snd_1367_ = lean_ctor_get(v_b_1363_, 1);
v_isSharedCheck_1389_ = !lean_is_exclusive(v_b_1363_);
if (v_isSharedCheck_1389_ == 0)
{
lean_object* v_unused_1390_; 
v_unused_1390_ = lean_ctor_get(v_b_1363_, 0);
lean_dec(v_unused_1390_);
v___x_1369_ = v_b_1363_;
v_isShared_1370_ = v_isSharedCheck_1389_;
goto v_resetjp_1368_;
}
else
{
lean_inc(v_snd_1367_);
lean_dec(v_b_1363_);
v___x_1369_ = lean_box(0);
v_isShared_1370_ = v_isSharedCheck_1389_;
goto v_resetjp_1368_;
}
v_resetjp_1368_:
{
lean_object* v___x_1371_; lean_object* v_a_1372_; lean_object* v___y_1373_; uint8_t v___y_1374_; 
v___x_1371_ = lean_box(0);
v_a_1372_ = lean_array_uget_borrowed(v_as_1360_, v_i_1362_);
lean_inc(v_snd_1367_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15(v_init_1359_, v_a_1372_, v_snd_1367_);
v___y_1373_ = _res.v0;
v___y_1374_ = _res.v1;
}
if (v___y_1374_ == 0)
{
if (lean_obj_tag(v___y_1373_) == 0)
{
lean_object* v___x_1375_; lean_object* v___x_1377_; 
v___x_1375_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1375_, 0, v___y_1373_);
if (v_isShared_1370_ == 0)
{
lean_ctor_set(v___x_1369_, 0, v___x_1375_);
v___x_1377_ = v___x_1369_;
goto v_reusejp_1376_;
}
else
{
lean_object* v_reuseFailAlloc_1379_; 
v_reuseFailAlloc_1379_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1379_, 0, v___x_1375_);
lean_ctor_set(v_reuseFailAlloc_1379_, 1, v_snd_1367_);
v___x_1377_ = v_reuseFailAlloc_1379_;
goto v_reusejp_1376_;
}
v_reusejp_1376_:
{
uint8_t v_tag_1378_; 
v_tag_1378_ = 0;
struct lean_results_1 _res = {v___x_1377_, v_tag_1378_};
return _res;
}
}
else
{
lean_object* v_a_1380_; lean_object* v___x_1382_; 
lean_dec(v_snd_1367_);
v_a_1380_ = lean_ctor_get(v___y_1373_, 0);
lean_inc(v_a_1380_);
lean_dec_ref_known(v___y_1373_, 1);
if (v_isShared_1370_ == 0)
{
lean_ctor_set(v___x_1369_, 1, v_a_1380_);
lean_ctor_set(v___x_1369_, 0, v___x_1371_);
v___x_1382_ = v___x_1369_;
goto v_reusejp_1381_;
}
else
{
lean_object* v_reuseFailAlloc_1387_; 
v_reuseFailAlloc_1387_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1387_, 0, v___x_1371_);
lean_ctor_set(v_reuseFailAlloc_1387_, 1, v_a_1380_);
v___x_1382_ = v_reuseFailAlloc_1387_;
goto v_reusejp_1381_;
}
v_reusejp_1381_:
{
size_t v___x_1383_; size_t v___x_1384_; 
v___x_1383_ = ((size_t)1ULL);
v___x_1384_ = lean_usize_add(v_i_1362_, v___x_1383_);
v_i_1362_ = v___x_1384_;
v_b_1363_ = v___x_1382_;
goto _start;
}
}
}
else
{
uint8_t v_tag_1388_; 
lean_del_object(v___x_1369_);
lean_dec(v_snd_1367_);
v_tag_1388_ = 1;
struct lean_results_1 _res = {v___y_1373_, v_tag_1388_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__17___boxed(lean_object* v_init_1391_, lean_object* v_as_1392_, lean_object* v_sz_1393_, lean_object* v_i_1394_, lean_object* v_b_1395_, lean_object* v___y_1396_){
_start:
{
size_t v_sz_boxed_1397_; size_t v_i_boxed_1398_; lean_object* v_res_1399_; 
v_sz_boxed_1397_ = lean_unbox_usize(v_sz_1393_);
lean_dec(v_sz_1393_);
v_i_boxed_1398_ = lean_unbox_usize(v_i_1394_);
lean_dec(v_i_1394_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__17(v_init_1391_, v_as_1392_, v_sz_boxed_1397_, v_i_boxed_1398_, v_b_1395_);
v_res_1399_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1399_, 0, _res.v0);
}
lean_dec_ref(v_as_1392_);
return v_res_1399_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15___boxed(lean_object* v_init_1400_, lean_object* v_n_1401_, lean_object* v_b_1402_, lean_object* v___y_1403_){
_start:
{
lean_object* v_res_1404_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15(v_init_1400_, v_n_1401_, v_b_1402_);
v_res_1404_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1404_, 0, _res.v0);
}
lean_dec_ref(v_n_1401_);
return v_res_1404_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16_spec__20(lean_object* v_as_1408_, size_t v_sz_1409_, size_t v_i_1410_, lean_object* v_b_1411_){
_start:
{
uint8_t v___x_1413_; 
v___x_1413_ = lean_usize_dec_lt(v_i_1410_, v_sz_1409_);
if (v___x_1413_ == 0)
{
uint8_t v_tag_1414_; 
v_tag_1414_ = 0;
struct lean_results_1 _res = {v_b_1411_, v_tag_1414_};
return _res;
}
else
{
uint8_t v___x_1415_; lean_object* v_a_1416_; lean_object* v___x_1417_; lean_object* v___y_1418_; uint8_t v___y_1419_; 
lean_dec_ref(v_b_1411_);
v___x_1415_ = 0;
v_a_1416_ = lean_array_uget_borrowed(v_as_1408_, v_i_1410_);
lean_inc(v_a_1416_);
v___x_1417_ = l_Lean_Message_toString(v_a_1416_, v___x_1415_);
{
struct lean_results_1 _res = l_IO_eprintln___at___00main_spec__8(v___x_1417_);
v___y_1418_ = _res.v0;
v___y_1419_ = _res.v1;
}
if (v___y_1419_ == 0)
{
lean_object* v___x_1420_; size_t v___x_1421_; size_t v___x_1422_; 
lean_dec(v___y_1418_);
v___x_1420_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16_spec__20___closed__0));
v___x_1421_ = ((size_t)1ULL);
v___x_1422_ = lean_usize_add(v_i_1410_, v___x_1421_);
v_i_1410_ = v___x_1422_;
v_b_1411_ = v___x_1420_;
goto _start;
}
else
{
uint8_t v_tag_1425_; 
v_tag_1425_ = 1;
struct lean_results_1 _res = {v___y_1418_, v_tag_1425_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16_spec__20___boxed(lean_object* v_as_1426_, lean_object* v_sz_1427_, lean_object* v_i_1428_, lean_object* v_b_1429_, lean_object* v___y_1430_){
_start:
{
size_t v_sz_boxed_1431_; size_t v_i_boxed_1432_; lean_object* v_res_1433_; 
v_sz_boxed_1431_ = lean_unbox_usize(v_sz_1427_);
lean_dec(v_sz_1427_);
v_i_boxed_1432_ = lean_unbox_usize(v_i_1428_);
lean_dec(v_i_1428_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16_spec__20(v_as_1426_, v_sz_boxed_1431_, v_i_boxed_1432_, v_b_1429_);
v_res_1433_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1433_, 0, _res.v0);
}
lean_dec_ref(v_as_1426_);
return v_res_1433_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16(lean_object* v_as_1434_, size_t v_sz_1435_, size_t v_i_1436_, lean_object* v_b_1437_){
_start:
{
uint8_t v___x_1439_; 
v___x_1439_ = lean_usize_dec_lt(v_i_1436_, v_sz_1435_);
if (v___x_1439_ == 0)
{
uint8_t v_tag_1440_; 
v_tag_1440_ = 0;
struct lean_results_1 _res = {v_b_1437_, v_tag_1440_};
return _res;
}
else
{
uint8_t v___x_1441_; lean_object* v_a_1442_; lean_object* v___x_1443_; lean_object* v___y_1444_; uint8_t v___y_1445_; 
lean_dec_ref(v_b_1437_);
v___x_1441_ = 0;
v_a_1442_ = lean_array_uget_borrowed(v_as_1434_, v_i_1436_);
lean_inc(v_a_1442_);
v___x_1443_ = l_Lean_Message_toString(v_a_1442_, v___x_1441_);
{
struct lean_results_1 _res = l_IO_eprintln___at___00main_spec__8(v___x_1443_);
v___y_1444_ = _res.v0;
v___y_1445_ = _res.v1;
}
if (v___y_1445_ == 0)
{
lean_object* v___x_1446_; size_t v___x_1447_; size_t v___x_1448_; 
lean_dec(v___y_1444_);
v___x_1446_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16_spec__20___closed__0));
v___x_1447_ = ((size_t)1ULL);
v___x_1448_ = lean_usize_add(v_i_1436_, v___x_1447_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16_spec__20(v_as_1434_, v_sz_1435_, v___x_1448_, v___x_1446_);
}
else
{
uint8_t v_tag_1451_; 
v_tag_1451_ = 1;
struct lean_results_1 _res = {v___y_1444_, v_tag_1451_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16___boxed(lean_object* v_as_1452_, lean_object* v_sz_1453_, lean_object* v_i_1454_, lean_object* v_b_1455_, lean_object* v___y_1456_){
_start:
{
size_t v_sz_boxed_1457_; size_t v_i_boxed_1458_; lean_object* v_res_1459_; 
v_sz_boxed_1457_ = lean_unbox_usize(v_sz_1453_);
lean_dec(v_sz_1453_);
v_i_boxed_1458_ = lean_unbox_usize(v_i_1454_);
lean_dec(v_i_1454_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16(v_as_1452_, v_sz_boxed_1457_, v_i_boxed_1458_, v_b_1455_);
v_res_1459_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1459_, 0, _res.v0);
}
lean_dec_ref(v_as_1452_);
return v_res_1459_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00main_spec__9(lean_object* v_t_1460_, lean_object* v_init_1461_){
_start:
{
lean_object* v_root_1463_; lean_object* v_tail_1464_; lean_object* v___y_1465_; uint8_t v___y_1466_; 
v_root_1463_ = lean_ctor_get(v_t_1460_, 0);
v_tail_1464_ = lean_ctor_get(v_t_1460_, 1);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15(v_init_1461_, v_root_1463_, v_init_1461_);
v___y_1465_ = _res.v0;
v___y_1466_ = _res.v1;
}
if (v___y_1466_ == 0)
{
if (lean_obj_tag(v___y_1465_) == 0)
{
lean_object* v_a_1467_; uint8_t v_tag_1468_; 
v_a_1467_ = lean_ctor_get(v___y_1465_, 0);
lean_inc(v_a_1467_);
lean_dec_ref_known(v___y_1465_, 1);
v_tag_1468_ = 0;
struct lean_results_1 _res = {v_a_1467_, v_tag_1468_};
return _res;
}
else
{
lean_object* v_a_1469_; lean_object* v___x_1470_; lean_object* v___x_1471_; size_t v_sz_1472_; size_t v___x_1473_; lean_object* v___y_1474_; uint8_t v___y_1475_; 
v_a_1469_ = lean_ctor_get(v___y_1465_, 0);
lean_inc(v_a_1469_);
lean_dec_ref_known(v___y_1465_, 1);
v___x_1470_ = lean_box(0);
v___x_1471_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1471_, 0, v___x_1470_);
lean_ctor_set(v___x_1471_, 1, v_a_1469_);
v_sz_1472_ = lean_array_size(v_tail_1464_);
v___x_1473_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16(v_tail_1464_, v_sz_1472_, v___x_1473_, v___x_1471_);
v___y_1474_ = _res.v0;
v___y_1475_ = _res.v1;
}
if (v___y_1475_ == 0)
{
lean_object* v_fst_1476_; 
v_fst_1476_ = lean_ctor_get(v___y_1474_, 0);
if (!lean_is_scalar(v_fst_1476_))
{
lean_object* v_val_1479_; uint8_t v_tag_1480_; 
lean_inc_ref(v_fst_1476_);
lean_dec(v___y_1474_);
v_val_1479_ = lean_ctor_get(v_fst_1476_, 0);
lean_inc(v_val_1479_);
lean_dec_ref_known(v_fst_1476_, 1);
v_tag_1480_ = 0;
struct lean_results_1 _res = {v_val_1479_, v_tag_1480_};
return _res;
}
else
{
lean_object* v_snd_1477_; uint8_t v_tag_1478_; 
v_snd_1477_ = lean_ctor_get(v___y_1474_, 1);
lean_inc(v_snd_1477_);
lean_dec(v___y_1474_);
v_tag_1478_ = 0;
struct lean_results_1 _res = {v_snd_1477_, v_tag_1478_};
return _res;
}
}
else
{
uint8_t v_tag_1481_; 
v_tag_1481_ = 1;
struct lean_results_1 _res = {v___y_1474_, v_tag_1481_};
return _res;
}
}
}
else
{
uint8_t v_tag_1482_; 
v_tag_1482_ = 1;
struct lean_results_1 _res = {v___y_1465_, v_tag_1482_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00main_spec__9___boxed(lean_object* v_t_1483_, lean_object* v_init_1484_, lean_object* v___y_1485_){
_start:
{
lean_object* v_res_1486_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00main_spec__9(v_t_1483_, v_init_1484_);
v_res_1486_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1486_, 0, _res.v0);
}
lean_dec_ref(v_t_1483_);
return v_res_1486_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32_spec__44___redArg(lean_object* v_as_1487_, size_t v_sz_1488_, size_t v_i_1489_, lean_object* v_b_1490_, lean_object* v___y_1491_){
_start:
{
uint8_t v___x_1493_; 
v___x_1493_ = lean_usize_dec_lt(v_i_1489_, v_sz_1488_);
if (v___x_1493_ == 0)
{
uint8_t v_tag_1494_; 
v_tag_1494_ = 0;
struct lean_results_1 _res = {v_b_1490_, v_tag_1494_};
return _res;
}
else
{
uint8_t v___x_1495_; lean_object* v_a_1496_; lean_object* v___x_1497_; lean_object* v_ref_1498_; lean_object* v___y_1499_; uint8_t v___y_1500_; 
lean_dec_ref(v_b_1490_);
v___x_1495_ = 0;
v_a_1496_ = lean_array_uget_borrowed(v_as_1487_, v_i_1489_);
lean_inc(v_a_1496_);
v___x_1497_ = l_Lean_Message_toString(v_a_1496_, v___x_1495_);
v_ref_1498_ = lean_ctor_get(v___y_1491_, 2);
{
struct lean_results_1 _res = l_IO_eprintln___at___00main_spec__8(v___x_1497_);
v___y_1499_ = _res.v0;
v___y_1500_ = _res.v1;
}
if (v___y_1500_ == 0)
{
lean_object* v___x_1501_; size_t v___x_1502_; size_t v___x_1503_; 
lean_dec(v___y_1499_);
v___x_1501_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16_spec__20___closed__0));
v___x_1502_ = ((size_t)1ULL);
v___x_1503_ = lean_usize_add(v_i_1489_, v___x_1502_);
v_i_1489_ = v___x_1503_;
v_b_1490_ = v___x_1501_;
goto _start;
}
else
{
lean_object* v___x_1506_; lean_object* v___x_1507_; lean_object* v___x_1508_; lean_object* v___x_1509_; uint8_t v_tag_1510_; 
v___x_1506_ = lean_io_error_to_string(v___y_1499_);
v___x_1507_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1507_, 0, v___x_1506_);
v___x_1508_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1508_, 0, v___x_1507_);
lean_inc(v_ref_1498_);
v___x_1509_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1509_, 0, v_ref_1498_);
lean_ctor_set(v___x_1509_, 1, v___x_1508_);
v_tag_1510_ = 1;
struct lean_results_1 _res = {v___x_1509_, v_tag_1510_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32_spec__44___redArg___boxed(lean_object* v_as_1511_, lean_object* v_sz_1512_, lean_object* v_i_1513_, lean_object* v_b_1514_, lean_object* v___y_1515_, lean_object* v___y_1516_){
_start:
{
size_t v_sz_boxed_1517_; size_t v_i_boxed_1518_; lean_object* v_res_1519_; 
v_sz_boxed_1517_ = lean_unbox_usize(v_sz_1512_);
lean_dec(v_sz_1512_);
v_i_boxed_1518_ = lean_unbox_usize(v_i_1513_);
lean_dec(v_i_1513_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32_spec__44___redArg(v_as_1511_, v_sz_boxed_1517_, v_i_boxed_1518_, v_b_1514_, v___y_1515_);
v_res_1519_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1519_, 0, _res.v0);
}
lean_dec_ref(v___y_1515_);
lean_dec_ref(v_as_1511_);
return v_res_1519_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32(lean_object* v_as_1520_, size_t v_sz_1521_, size_t v_i_1522_, lean_object* v_b_1523_, lean_object* v___y_1524_, lean_object* v___y_1525_){
_start:
{
uint8_t v___x_1527_; 
v___x_1527_ = lean_usize_dec_lt(v_i_1522_, v_sz_1521_);
if (v___x_1527_ == 0)
{
uint8_t v_tag_1528_; 
v_tag_1528_ = 0;
struct lean_results_1 _res = {v_b_1523_, v_tag_1528_};
return _res;
}
else
{
uint8_t v___x_1529_; lean_object* v_a_1530_; lean_object* v___x_1531_; lean_object* v_ref_1532_; lean_object* v___y_1533_; uint8_t v___y_1534_; 
lean_dec_ref(v_b_1523_);
v___x_1529_ = 0;
v_a_1530_ = lean_array_uget_borrowed(v_as_1520_, v_i_1522_);
lean_inc(v_a_1530_);
v___x_1531_ = l_Lean_Message_toString(v_a_1530_, v___x_1529_);
v_ref_1532_ = lean_ctor_get(v___y_1524_, 2);
{
struct lean_results_1 _res = l_IO_eprintln___at___00main_spec__8(v___x_1531_);
v___y_1533_ = _res.v0;
v___y_1534_ = _res.v1;
}
if (v___y_1534_ == 0)
{
lean_object* v___x_1535_; size_t v___x_1536_; size_t v___x_1537_; 
lean_dec(v___y_1533_);
v___x_1535_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16_spec__20___closed__0));
v___x_1536_ = ((size_t)1ULL);
v___x_1537_ = lean_usize_add(v_i_1522_, v___x_1536_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32_spec__44___redArg(v_as_1520_, v_sz_1521_, v___x_1537_, v___x_1535_, v___y_1524_);
}
else
{
lean_object* v___x_1540_; lean_object* v___x_1541_; lean_object* v___x_1542_; lean_object* v___x_1543_; uint8_t v_tag_1544_; 
v___x_1540_ = lean_io_error_to_string(v___y_1533_);
v___x_1541_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1541_, 0, v___x_1540_);
v___x_1542_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1542_, 0, v___x_1541_);
lean_inc(v_ref_1532_);
v___x_1543_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1543_, 0, v_ref_1532_);
lean_ctor_set(v___x_1543_, 1, v___x_1542_);
v_tag_1544_ = 1;
struct lean_results_1 _res = {v___x_1543_, v_tag_1544_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32___boxed(lean_object* v_as_1545_, lean_object* v_sz_1546_, lean_object* v_i_1547_, lean_object* v_b_1548_, lean_object* v___y_1549_, lean_object* v___y_1550_, lean_object* v___y_1551_){
_start:
{
size_t v_sz_boxed_1552_; size_t v_i_boxed_1553_; lean_object* v_res_1554_; 
v_sz_boxed_1552_ = lean_unbox_usize(v_sz_1546_);
lean_dec(v_sz_1546_);
v_i_boxed_1553_ = lean_unbox_usize(v_i_1547_);
lean_dec(v_i_1547_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32(v_as_1545_, v_sz_boxed_1552_, v_i_boxed_1553_, v_b_1548_, v___y_1549_, v___y_1550_);
v_res_1554_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1554_, 0, _res.v0);
}
lean_dec(v___y_1550_);
lean_dec_ref(v___y_1549_);
lean_dec_ref(v_as_1545_);
return v_res_1554_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__42_spec__56___redArg(lean_object* v_as_1555_, size_t v_sz_1556_, size_t v_i_1557_, lean_object* v_b_1558_, lean_object* v___y_1559_){
_start:
{
uint8_t v___x_1561_; 
v___x_1561_ = lean_usize_dec_lt(v_i_1557_, v_sz_1556_);
if (v___x_1561_ == 0)
{
uint8_t v_tag_1562_; 
v_tag_1562_ = 0;
struct lean_results_1 _res = {v_b_1558_, v_tag_1562_};
return _res;
}
else
{
uint8_t v___x_1563_; lean_object* v_a_1564_; lean_object* v___x_1565_; lean_object* v_ref_1566_; lean_object* v___y_1567_; uint8_t v___y_1568_; 
lean_dec_ref(v_b_1558_);
v___x_1563_ = 0;
v_a_1564_ = lean_array_uget_borrowed(v_as_1555_, v_i_1557_);
lean_inc(v_a_1564_);
v___x_1565_ = l_Lean_Message_toString(v_a_1564_, v___x_1563_);
v_ref_1566_ = lean_ctor_get(v___y_1559_, 2);
{
struct lean_results_1 _res = l_IO_eprintln___at___00main_spec__8(v___x_1565_);
v___y_1567_ = _res.v0;
v___y_1568_ = _res.v1;
}
if (v___y_1568_ == 0)
{
lean_object* v___x_1569_; size_t v___x_1570_; size_t v___x_1571_; 
lean_dec(v___y_1567_);
v___x_1569_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18_spec__33___closed__0));
v___x_1570_ = ((size_t)1ULL);
v___x_1571_ = lean_usize_add(v_i_1557_, v___x_1570_);
v_i_1557_ = v___x_1571_;
v_b_1558_ = v___x_1569_;
goto _start;
}
else
{
lean_object* v___x_1574_; lean_object* v___x_1575_; lean_object* v___x_1576_; lean_object* v___x_1577_; uint8_t v_tag_1578_; 
v___x_1574_ = lean_io_error_to_string(v___y_1567_);
v___x_1575_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1575_, 0, v___x_1574_);
v___x_1576_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1576_, 0, v___x_1575_);
lean_inc(v_ref_1566_);
v___x_1577_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1577_, 0, v_ref_1566_);
lean_ctor_set(v___x_1577_, 1, v___x_1576_);
v_tag_1578_ = 1;
struct lean_results_1 _res = {v___x_1577_, v_tag_1578_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__42_spec__56___redArg___boxed(lean_object* v_as_1579_, lean_object* v_sz_1580_, lean_object* v_i_1581_, lean_object* v_b_1582_, lean_object* v___y_1583_, lean_object* v___y_1584_){
_start:
{
size_t v_sz_boxed_1585_; size_t v_i_boxed_1586_; lean_object* v_res_1587_; 
v_sz_boxed_1585_ = lean_unbox_usize(v_sz_1580_);
lean_dec(v_sz_1580_);
v_i_boxed_1586_ = lean_unbox_usize(v_i_1581_);
lean_dec(v_i_1581_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__42_spec__56___redArg(v_as_1579_, v_sz_boxed_1585_, v_i_boxed_1586_, v_b_1582_, v___y_1583_);
v_res_1587_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1587_, 0, _res.v0);
}
lean_dec_ref(v___y_1583_);
lean_dec_ref(v_as_1579_);
return v_res_1587_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__42(lean_object* v_as_1588_, size_t v_sz_1589_, size_t v_i_1590_, lean_object* v_b_1591_, lean_object* v___y_1592_, lean_object* v___y_1593_){
_start:
{
uint8_t v___x_1595_; 
v___x_1595_ = lean_usize_dec_lt(v_i_1590_, v_sz_1589_);
if (v___x_1595_ == 0)
{
uint8_t v_tag_1596_; 
v_tag_1596_ = 0;
struct lean_results_1 _res = {v_b_1591_, v_tag_1596_};
return _res;
}
else
{
uint8_t v___x_1597_; lean_object* v_a_1598_; lean_object* v___x_1599_; lean_object* v_ref_1600_; lean_object* v___y_1601_; uint8_t v___y_1602_; 
lean_dec_ref(v_b_1591_);
v___x_1597_ = 0;
v_a_1598_ = lean_array_uget_borrowed(v_as_1588_, v_i_1590_);
lean_inc(v_a_1598_);
v___x_1599_ = l_Lean_Message_toString(v_a_1598_, v___x_1597_);
v_ref_1600_ = lean_ctor_get(v___y_1592_, 2);
{
struct lean_results_1 _res = l_IO_eprintln___at___00main_spec__8(v___x_1599_);
v___y_1601_ = _res.v0;
v___y_1602_ = _res.v1;
}
if (v___y_1602_ == 0)
{
lean_object* v___x_1603_; size_t v___x_1604_; size_t v___x_1605_; 
lean_dec(v___y_1601_);
v___x_1603_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18_spec__33___closed__0));
v___x_1604_ = ((size_t)1ULL);
v___x_1605_ = lean_usize_add(v_i_1590_, v___x_1604_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__42_spec__56___redArg(v_as_1588_, v_sz_1589_, v___x_1605_, v___x_1603_, v___y_1592_);
}
else
{
lean_object* v___x_1608_; lean_object* v___x_1609_; lean_object* v___x_1610_; lean_object* v___x_1611_; uint8_t v_tag_1612_; 
v___x_1608_ = lean_io_error_to_string(v___y_1601_);
v___x_1609_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1609_, 0, v___x_1608_);
v___x_1610_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1610_, 0, v___x_1609_);
lean_inc(v_ref_1600_);
v___x_1611_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1611_, 0, v_ref_1600_);
lean_ctor_set(v___x_1611_, 1, v___x_1610_);
v_tag_1612_ = 1;
struct lean_results_1 _res = {v___x_1611_, v_tag_1612_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__42___boxed(lean_object* v_as_1613_, lean_object* v_sz_1614_, lean_object* v_i_1615_, lean_object* v_b_1616_, lean_object* v___y_1617_, lean_object* v___y_1618_, lean_object* v___y_1619_){
_start:
{
size_t v_sz_boxed_1620_; size_t v_i_boxed_1621_; lean_object* v_res_1622_; 
v_sz_boxed_1620_ = lean_unbox_usize(v_sz_1614_);
lean_dec(v_sz_1614_);
v_i_boxed_1621_ = lean_unbox_usize(v_i_1615_);
lean_dec(v_i_1615_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__42(v_as_1613_, v_sz_boxed_1620_, v_i_boxed_1621_, v_b_1616_, v___y_1617_, v___y_1618_);
v_res_1622_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1622_, 0, _res.v0);
}
lean_dec(v___y_1618_);
lean_dec_ref(v___y_1617_);
lean_dec_ref(v_as_1613_);
return v_res_1622_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31(lean_object* v_init_1623_, lean_object* v_n_1624_, lean_object* v_b_1625_, lean_object* v___y_1626_, lean_object* v___y_1627_){
_start:
{
if (lean_ptr_tag(v_n_1624_) == 0)
{
lean_object* v_cs_1629_; lean_object* v___x_1630_; lean_object* v___x_1631_; size_t v_sz_1632_; size_t v___x_1633_; lean_object* v___y_1634_; uint8_t v___y_1635_; 
v_cs_1629_ = lean_ctor_get(v_n_1624_, 0);
v___x_1630_ = lean_box(0);
v___x_1631_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1631_, 0, v___x_1630_);
lean_ctor_set(v___x_1631_, 1, v_b_1625_);
v_sz_1632_ = lean_array_size(v_cs_1629_);
v___x_1633_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__41(v_init_1623_, v_cs_1629_, v_sz_1632_, v___x_1633_, v___x_1631_, v___y_1626_, v___y_1627_);
v___y_1634_ = _res.v0;
v___y_1635_ = _res.v1;
}
if (v___y_1635_ == 0)
{
lean_object* v_fst_1636_; 
v_fst_1636_ = lean_ctor_get(v___y_1634_, 0);
if (!lean_is_scalar(v_fst_1636_))
{
lean_object* v_val_1640_; uint8_t v_tag_1641_; 
lean_inc_ref(v_fst_1636_);
lean_dec(v___y_1634_);
v_val_1640_ = lean_ctor_get(v_fst_1636_, 0);
lean_inc(v_val_1640_);
lean_dec_ref_known(v_fst_1636_, 1);
v_tag_1641_ = 0;
struct lean_results_1 _res = {v_val_1640_, v_tag_1641_};
return _res;
}
else
{
lean_object* v_snd_1637_; lean_object* v___x_1638_; uint8_t v_tag_1639_; 
v_snd_1637_ = lean_ctor_get(v___y_1634_, 1);
lean_inc(v_snd_1637_);
lean_dec(v___y_1634_);
v___x_1638_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1638_, 0, v_snd_1637_);
v_tag_1639_ = 0;
struct lean_results_1 _res = {v___x_1638_, v_tag_1639_};
return _res;
}
}
else
{
uint8_t v_tag_1642_; 
v_tag_1642_ = 1;
struct lean_results_1 _res = {v___y_1634_, v_tag_1642_};
return _res;
}
}
else
{
lean_object* v_vs_1643_; lean_object* v___x_1644_; lean_object* v___x_1645_; size_t v_sz_1646_; size_t v___x_1647_; lean_object* v___y_1648_; uint8_t v___y_1649_; 
v_vs_1643_ = lean_ctor_get(v_n_1624_, 0);
v___x_1644_ = lean_box(0);
v___x_1645_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1645_, 0, v___x_1644_);
lean_ctor_set(v___x_1645_, 1, v_b_1625_);
v_sz_1646_ = lean_array_size(v_vs_1643_);
v___x_1647_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__42(v_vs_1643_, v_sz_1646_, v___x_1647_, v___x_1645_, v___y_1626_, v___y_1627_);
v___y_1648_ = _res.v0;
v___y_1649_ = _res.v1;
}
if (v___y_1649_ == 0)
{
lean_object* v_fst_1650_; 
v_fst_1650_ = lean_ctor_get(v___y_1648_, 0);
if (!lean_is_scalar(v_fst_1650_))
{
lean_object* v_val_1654_; uint8_t v_tag_1655_; 
lean_inc_ref(v_fst_1650_);
lean_dec(v___y_1648_);
v_val_1654_ = lean_ctor_get(v_fst_1650_, 0);
lean_inc(v_val_1654_);
lean_dec_ref_known(v_fst_1650_, 1);
v_tag_1655_ = 0;
struct lean_results_1 _res = {v_val_1654_, v_tag_1655_};
return _res;
}
else
{
lean_object* v_snd_1651_; lean_object* v___x_1652_; uint8_t v_tag_1653_; 
v_snd_1651_ = lean_ctor_get(v___y_1648_, 1);
lean_inc(v_snd_1651_);
lean_dec(v___y_1648_);
v___x_1652_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1652_, 0, v_snd_1651_);
v_tag_1653_ = 0;
struct lean_results_1 _res = {v___x_1652_, v_tag_1653_};
return _res;
}
}
else
{
uint8_t v_tag_1656_; 
v_tag_1656_ = 1;
struct lean_results_1 _res = {v___y_1648_, v_tag_1656_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__41(lean_object* v_init_1657_, lean_object* v_as_1658_, size_t v_sz_1659_, size_t v_i_1660_, lean_object* v_b_1661_, lean_object* v___y_1662_, lean_object* v___y_1663_){
_start:
{
uint8_t v___x_1665_; 
v___x_1665_ = lean_usize_dec_lt(v_i_1660_, v_sz_1659_);
if (v___x_1665_ == 0)
{
uint8_t v_tag_1666_; 
v_tag_1666_ = 0;
struct lean_results_1 _res = {v_b_1661_, v_tag_1666_};
return _res;
}
else
{
lean_object* v_snd_1667_; lean_object* v___x_1669_; uint8_t v_isShared_1670_; uint8_t v_isSharedCheck_1689_; 
v_snd_1667_ = lean_ctor_get(v_b_1661_, 1);
v_isSharedCheck_1689_ = !lean_is_exclusive(v_b_1661_);
if (v_isSharedCheck_1689_ == 0)
{
lean_object* v_unused_1690_; 
v_unused_1690_ = lean_ctor_get(v_b_1661_, 0);
lean_dec(v_unused_1690_);
v___x_1669_ = v_b_1661_;
v_isShared_1670_ = v_isSharedCheck_1689_;
goto v_resetjp_1668_;
}
else
{
lean_inc(v_snd_1667_);
lean_dec(v_b_1661_);
v___x_1669_ = lean_box(0);
v_isShared_1670_ = v_isSharedCheck_1689_;
goto v_resetjp_1668_;
}
v_resetjp_1668_:
{
lean_object* v___x_1671_; lean_object* v_a_1672_; lean_object* v___y_1673_; uint8_t v___y_1674_; 
v___x_1671_ = lean_box(0);
v_a_1672_ = lean_array_uget_borrowed(v_as_1658_, v_i_1660_);
lean_inc(v_snd_1667_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31(v_init_1657_, v_a_1672_, v_snd_1667_, v___y_1662_, v___y_1663_);
v___y_1673_ = _res.v0;
v___y_1674_ = _res.v1;
}
if (v___y_1674_ == 0)
{
if (lean_obj_tag(v___y_1673_) == 0)
{
lean_object* v___x_1675_; lean_object* v___x_1677_; 
v___x_1675_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1675_, 0, v___y_1673_);
if (v_isShared_1670_ == 0)
{
lean_ctor_set(v___x_1669_, 0, v___x_1675_);
v___x_1677_ = v___x_1669_;
goto v_reusejp_1676_;
}
else
{
lean_object* v_reuseFailAlloc_1679_; 
v_reuseFailAlloc_1679_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1679_, 0, v___x_1675_);
lean_ctor_set(v_reuseFailAlloc_1679_, 1, v_snd_1667_);
v___x_1677_ = v_reuseFailAlloc_1679_;
goto v_reusejp_1676_;
}
v_reusejp_1676_:
{
uint8_t v_tag_1678_; 
v_tag_1678_ = 0;
struct lean_results_1 _res = {v___x_1677_, v_tag_1678_};
return _res;
}
}
else
{
lean_object* v_a_1680_; lean_object* v___x_1682_; 
lean_dec(v_snd_1667_);
v_a_1680_ = lean_ctor_get(v___y_1673_, 0);
lean_inc(v_a_1680_);
lean_dec_ref_known(v___y_1673_, 1);
if (v_isShared_1670_ == 0)
{
lean_ctor_set(v___x_1669_, 1, v_a_1680_);
lean_ctor_set(v___x_1669_, 0, v___x_1671_);
v___x_1682_ = v___x_1669_;
goto v_reusejp_1681_;
}
else
{
lean_object* v_reuseFailAlloc_1687_; 
v_reuseFailAlloc_1687_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1687_, 0, v___x_1671_);
lean_ctor_set(v_reuseFailAlloc_1687_, 1, v_a_1680_);
v___x_1682_ = v_reuseFailAlloc_1687_;
goto v_reusejp_1681_;
}
v_reusejp_1681_:
{
size_t v___x_1683_; size_t v___x_1684_; 
v___x_1683_ = ((size_t)1ULL);
v___x_1684_ = lean_usize_add(v_i_1660_, v___x_1683_);
v_i_1660_ = v___x_1684_;
v_b_1661_ = v___x_1682_;
goto _start;
}
}
}
else
{
uint8_t v_tag_1688_; 
lean_del_object(v___x_1669_);
lean_dec(v_snd_1667_);
v_tag_1688_ = 1;
struct lean_results_1 _res = {v___y_1673_, v_tag_1688_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__41___boxed(lean_object* v_init_1691_, lean_object* v_as_1692_, lean_object* v_sz_1693_, lean_object* v_i_1694_, lean_object* v_b_1695_, lean_object* v___y_1696_, lean_object* v___y_1697_, lean_object* v___y_1698_){
_start:
{
size_t v_sz_boxed_1699_; size_t v_i_boxed_1700_; lean_object* v_res_1701_; 
v_sz_boxed_1699_ = lean_unbox_usize(v_sz_1693_);
lean_dec(v_sz_1693_);
v_i_boxed_1700_ = lean_unbox_usize(v_i_1694_);
lean_dec(v_i_1694_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__41(v_init_1691_, v_as_1692_, v_sz_boxed_1699_, v_i_boxed_1700_, v_b_1695_, v___y_1696_, v___y_1697_);
v_res_1701_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1701_, 0, _res.v0);
}
lean_dec(v___y_1697_);
lean_dec_ref(v___y_1696_);
lean_dec_ref(v_as_1692_);
return v_res_1701_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31___boxed(lean_object* v_init_1702_, lean_object* v_n_1703_, lean_object* v_b_1704_, lean_object* v___y_1705_, lean_object* v___y_1706_, lean_object* v___y_1707_){
_start:
{
lean_object* v_res_1708_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31(v_init_1702_, v_n_1703_, v_b_1704_, v___y_1705_, v___y_1706_);
v_res_1708_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1708_, 0, _res.v0);
}
lean_dec(v___y_1706_);
lean_dec_ref(v___y_1705_);
lean_dec_ref(v_n_1703_);
return v_res_1708_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00main_spec__13(lean_object* v_t_1709_, lean_object* v_init_1710_, lean_object* v___y_1711_, lean_object* v___y_1712_){
_start:
{
lean_object* v_root_1714_; lean_object* v_tail_1715_; lean_object* v___y_1716_; uint8_t v___y_1717_; 
v_root_1714_ = lean_ctor_get(v_t_1709_, 0);
v_tail_1715_ = lean_ctor_get(v_t_1709_, 1);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31(v_init_1710_, v_root_1714_, v_init_1710_, v___y_1711_, v___y_1712_);
v___y_1716_ = _res.v0;
v___y_1717_ = _res.v1;
}
if (v___y_1717_ == 0)
{
if (lean_obj_tag(v___y_1716_) == 0)
{
lean_object* v_a_1718_; uint8_t v_tag_1719_; 
v_a_1718_ = lean_ctor_get(v___y_1716_, 0);
lean_inc(v_a_1718_);
lean_dec_ref_known(v___y_1716_, 1);
v_tag_1719_ = 0;
struct lean_results_1 _res = {v_a_1718_, v_tag_1719_};
return _res;
}
else
{
lean_object* v_a_1720_; lean_object* v___x_1721_; lean_object* v___x_1722_; size_t v_sz_1723_; size_t v___x_1724_; lean_object* v___y_1725_; uint8_t v___y_1726_; 
v_a_1720_ = lean_ctor_get(v___y_1716_, 0);
lean_inc(v_a_1720_);
lean_dec_ref_known(v___y_1716_, 1);
v___x_1721_ = lean_box(0);
v___x_1722_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1722_, 0, v___x_1721_);
lean_ctor_set(v___x_1722_, 1, v_a_1720_);
v_sz_1723_ = lean_array_size(v_tail_1715_);
v___x_1724_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32(v_tail_1715_, v_sz_1723_, v___x_1724_, v___x_1722_, v___y_1711_, v___y_1712_);
v___y_1725_ = _res.v0;
v___y_1726_ = _res.v1;
}
if (v___y_1726_ == 0)
{
lean_object* v_fst_1727_; 
v_fst_1727_ = lean_ctor_get(v___y_1725_, 0);
if (!lean_is_scalar(v_fst_1727_))
{
lean_object* v_val_1730_; uint8_t v_tag_1731_; 
lean_inc_ref(v_fst_1727_);
lean_dec(v___y_1725_);
v_val_1730_ = lean_ctor_get(v_fst_1727_, 0);
lean_inc(v_val_1730_);
lean_dec_ref_known(v_fst_1727_, 1);
v_tag_1731_ = 0;
struct lean_results_1 _res = {v_val_1730_, v_tag_1731_};
return _res;
}
else
{
lean_object* v_snd_1728_; uint8_t v_tag_1729_; 
v_snd_1728_ = lean_ctor_get(v___y_1725_, 1);
lean_inc(v_snd_1728_);
lean_dec(v___y_1725_);
v_tag_1729_ = 0;
struct lean_results_1 _res = {v_snd_1728_, v_tag_1729_};
return _res;
}
}
else
{
uint8_t v_tag_1732_; 
v_tag_1732_ = 1;
struct lean_results_1 _res = {v___y_1725_, v_tag_1732_};
return _res;
}
}
}
else
{
uint8_t v_tag_1733_; 
v_tag_1733_ = 1;
struct lean_results_1 _res = {v___y_1716_, v_tag_1733_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00main_spec__13___boxed(lean_object* v_t_1734_, lean_object* v_init_1735_, lean_object* v___y_1736_, lean_object* v___y_1737_, lean_object* v___y_1738_){
_start:
{
lean_object* v_res_1739_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00main_spec__13(v_t_1734_, v_init_1735_, v___y_1736_, v___y_1737_);
v_res_1739_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1739_, 0, _res.v0);
}
lean_dec(v___y_1737_);
lean_dec_ref(v___y_1736_);
lean_dec_ref(v_t_1734_);
return v_res_1739_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__25___lam__0(uint8_t v_suppressElabErrors_1740_, uint8_t v___x_1741_, lean_object* v___x_1742_, lean_object* v_x_1743_){
_start:
{
if (lean_obj_tag(v_x_1743_) == 1)
{
lean_object* v_pre_1744_; 
v_pre_1744_ = lean_ctor_get(v_x_1743_, 0);
switch(lean_obj_tag(v_pre_1744_))
{
case 1:
{
lean_object* v_pre_1745_; 
v_pre_1745_ = lean_ctor_get(v_pre_1744_, 0);
switch(lean_obj_tag(v_pre_1745_))
{
case 0:
{
lean_object* v_str_1746_; lean_object* v_str_1747_; lean_object* v___x_1748_; uint8_t v___x_1749_; 
v_str_1746_ = lean_ctor_get(v_x_1743_, 1);
v_str_1747_ = lean_ctor_get(v_pre_1744_, 1);
v___x_1748_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0___closed__0));
v___x_1749_ = lean_string_dec_eq(v_str_1747_, v___x_1748_);
if (v___x_1749_ == 0)
{
lean_object* v___x_1750_; uint8_t v___x_1751_; 
v___x_1750_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0___closed__1));
v___x_1751_ = lean_string_dec_eq(v_str_1747_, v___x_1750_);
if (v___x_1751_ == 0)
{
return v___x_1751_;
}
else
{
lean_object* v___x_1752_; uint8_t v___x_1753_; 
v___x_1752_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0___closed__2));
v___x_1753_ = lean_string_dec_eq(v_str_1746_, v___x_1752_);
if (v___x_1753_ == 0)
{
return v___x_1753_;
}
else
{
return v_suppressElabErrors_1740_;
}
}
}
else
{
lean_object* v___x_1754_; uint8_t v___x_1755_; 
v___x_1754_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0___closed__3));
v___x_1755_ = lean_string_dec_eq(v_str_1746_, v___x_1754_);
if (v___x_1755_ == 0)
{
return v___x_1755_;
}
else
{
return v_suppressElabErrors_1740_;
}
}
}
case 1:
{
lean_object* v_pre_1756_; 
v_pre_1756_ = lean_ctor_get(v_pre_1745_, 0);
if (lean_obj_tag(v_pre_1756_) == 0)
{
lean_object* v_str_1757_; lean_object* v_str_1758_; lean_object* v_str_1759_; lean_object* v___x_1760_; uint8_t v___x_1761_; 
v_str_1757_ = lean_ctor_get(v_x_1743_, 1);
v_str_1758_ = lean_ctor_get(v_pre_1744_, 1);
v_str_1759_ = lean_ctor_get(v_pre_1745_, 1);
v___x_1760_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0___closed__4));
v___x_1761_ = lean_string_dec_eq(v_str_1759_, v___x_1760_);
if (v___x_1761_ == 0)
{
return v___x_1761_;
}
else
{
lean_object* v___x_1762_; uint8_t v___x_1763_; 
v___x_1762_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0___closed__5));
v___x_1763_ = lean_string_dec_eq(v_str_1758_, v___x_1762_);
if (v___x_1763_ == 0)
{
return v___x_1763_;
}
else
{
lean_object* v___x_1764_; uint8_t v___x_1765_; 
v___x_1764_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0___closed__6));
v___x_1765_ = lean_string_dec_eq(v_str_1757_, v___x_1764_);
if (v___x_1765_ == 0)
{
return v___x_1765_;
}
else
{
return v_suppressElabErrors_1740_;
}
}
}
}
else
{
return v___x_1741_;
}
}
default: 
{
return v___x_1741_;
}
}
}
case 0:
{
lean_object* v_str_1766_; uint8_t v___x_1767_; 
v_str_1766_ = lean_ctor_get(v_x_1743_, 1);
v___x_1767_ = lean_string_dec_eq(v_str_1766_, v___x_1742_);
if (v___x_1767_ == 0)
{
return v___x_1767_;
}
else
{
return v_suppressElabErrors_1740_;
}
}
default: 
{
return v___x_1741_;
}
}
}
else
{
return v___x_1741_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__25___lam__0___boxed(lean_object* v_suppressElabErrors_1768_, lean_object* v___x_1769_, lean_object* v___x_1770_, lean_object* v_x_1771_){
_start:
{
uint8_t v_suppressElabErrors_boxed_1772_; uint8_t v___x_36419__boxed_1773_; uint8_t v_res_1774_; lean_object* v_r_1775_; 
v_suppressElabErrors_boxed_1772_ = lean_unbox(v_suppressElabErrors_1768_);
v___x_36419__boxed_1773_ = lean_unbox(v___x_1769_);
v_res_1774_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__25___lam__0(v_suppressElabErrors_boxed_1772_, v___x_36419__boxed_1773_, v___x_1770_, v_x_1771_);
lean_dec(v_x_1771_);
lean_dec_ref(v___x_1770_);
v_r_1775_ = lean_box(v_res_1774_);
return v_r_1775_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__25(uint8_t v___x_1776_, lean_object* v_as_1777_, size_t v_sz_1778_, size_t v_i_1779_, lean_object* v_b_1780_, lean_object* v___y_1781_, lean_object* v___y_1782_){
_start:
{
lean_object* v_a_1785_; uint8_t v___x_1790_; 
v___x_1790_ = lean_usize_dec_lt(v_i_1779_, v_sz_1778_);
if (v___x_1790_ == 0)
{
uint8_t v_tag_1791_; 
v_tag_1791_ = 0;
struct lean_results_1 _res = {v_b_1780_, v_tag_1791_};
return _res;
}
else
{
lean_object* v_a_1792_; lean_object* v_fst_1793_; lean_object* v_snd_1794_; lean_object* v___x_1796_; uint8_t v_isShared_1797_; uint8_t v_isSharedCheck_1873_; 
v_a_1792_ = lean_array_uget(v_as_1777_, v_i_1779_);
v_fst_1793_ = lean_ctor_get(v_a_1792_, 0);
v_snd_1794_ = lean_ctor_get(v_a_1792_, 1);
v_isSharedCheck_1873_ = !lean_is_exclusive(v_a_1792_);
if (v_isSharedCheck_1873_ == 0)
{
v___x_1796_ = v_a_1792_;
v_isShared_1797_ = v_isSharedCheck_1873_;
goto v_resetjp_1795_;
}
else
{
lean_inc(v_snd_1794_);
lean_inc(v_fst_1793_);
lean_dec(v_a_1792_);
v___x_1796_ = lean_box(0);
v_isShared_1797_ = v_isSharedCheck_1873_;
goto v_resetjp_1795_;
}
v_resetjp_1795_:
{
lean_object* v_fst_1798_; lean_object* v_snd_1799_; lean_object* v___x_1801_; uint8_t v_isShared_1802_; uint8_t v_isSharedCheck_1872_; 
v_fst_1798_ = lean_ctor_get(v_fst_1793_, 0);
v_snd_1799_ = lean_ctor_get(v_fst_1793_, 1);
v_isSharedCheck_1872_ = !lean_is_exclusive(v_fst_1793_);
if (v_isSharedCheck_1872_ == 0)
{
v___x_1801_ = v_fst_1793_;
v_isShared_1802_ = v_isSharedCheck_1872_;
goto v_resetjp_1800_;
}
else
{
lean_inc(v_snd_1799_);
lean_inc(v_fst_1798_);
lean_dec(v_fst_1793_);
v___x_1801_ = lean_box(0);
v_isShared_1802_ = v_isSharedCheck_1872_;
goto v_resetjp_1800_;
}
v_resetjp_1800_:
{
lean_object* v___x_1803_; lean_object* v___x_1804_; double v___x_1805_; lean_object* v___x_1806_; lean_object* v___x_1807_; lean_object* v_toCold_1808_; uint8_t v_suppressElabErrors_1809_; lean_object* v_fileName_1810_; lean_object* v_fileMap_1811_; lean_object* v___x_1812_; lean_object* v___x_1813_; lean_object* v___x_1814_; lean_object* v___x_1815_; lean_object* v___x_1816_; lean_object* v___x_1818_; 
v___x_1803_ = lean_box(0);
v___x_1804_ = lean_box(0);
v___x_1805_ = lean_float_of_bits(0ULL);
v___x_1806_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___closed__0));
v___x_1807_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_1807_, 0, v___x_1803_);
lean_ctor_set(v___x_1807_, 1, v___x_1804_);
lean_ctor_set(v___x_1807_, 2, v___x_1806_);
lean_ctor_set_float(v___x_1807_, sizeof(void*)*3, v___x_1805_);
lean_ctor_set_float(v___x_1807_, sizeof(void*)*3 + 8, v___x_1805_);
lean_ctor_set_uint8(v___x_1807_, sizeof(void*)*3 + 16, v___x_1790_);
v_toCold_1808_ = lean_ctor_get(v___y_1781_, 0);
v_suppressElabErrors_1809_ = lean_ctor_get_uint8(v___y_1781_, sizeof(void*)*3 + 2);
v_fileName_1810_ = lean_ctor_get(v_toCold_1808_, 0);
v_fileMap_1811_ = lean_ctor_get(v_toCold_1808_, 1);
v___x_1812_ = lean_box(0);
v___x_1813_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__3_spec__4___closed__0));
v___x_1814_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__3_spec__4___closed__1));
v___x_1815_ = l_Lean_MessageData_nil;
v___x_1816_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_1816_, 0, v___x_1807_);
lean_ctor_set(v___x_1816_, 1, v___x_1815_);
lean_ctor_set(v___x_1816_, 2, v_snd_1794_);
if (v_isShared_1802_ == 0)
{
lean_ctor_set_tag(v___x_1801_, 9);
lean_ctor_set(v___x_1801_, 1, v___x_1816_);
lean_ctor_set(v___x_1801_, 0, v___x_1814_);
v___x_1818_ = v___x_1801_;
goto v_reusejp_1817_;
}
else
{
lean_object* v_reuseFailAlloc_1871_; 
v_reuseFailAlloc_1871_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1871_, 0, v___x_1814_);
lean_ctor_set(v_reuseFailAlloc_1871_, 1, v___x_1816_);
v___x_1818_ = v_reuseFailAlloc_1871_;
goto v_reusejp_1817_;
}
v_reusejp_1817_:
{
uint8_t v___x_1819_; lean_object* v___x_1820_; lean_object* v___y_1822_; lean_object* v___y_1823_; 
v___x_1819_ = 0;
lean_inc_ref(v_fileMap_1811_);
lean_inc_ref(v_fileName_1810_);
v___x_1820_ = l_Lean_Elab_mkMessageCore(v_fileName_1810_, v_fileMap_1811_, v___x_1818_, v___x_1819_, v_fst_1798_, v_snd_1799_);
lean_dec(v_snd_1799_);
lean_dec(v_fst_1798_);
if (v_suppressElabErrors_1809_ == 0)
{
v___y_1822_ = v___y_1781_;
v___y_1823_ = v___y_1782_;
goto v___jp_1821_;
}
else
{
lean_object* v_data_1866_; lean_object* v___x_1867_; lean_object* v___x_1868_; lean_object* v___f_1869_; uint8_t v___x_1870_; 
v_data_1866_ = lean_ctor_get(v___x_1820_, 4);
v___x_1867_ = lean_box(v_suppressElabErrors_1809_);
v___x_1868_ = lean_box(v___x_1776_);
v___f_1869_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__25___lam__0___boxed), 4, 3);
lean_closure_set(v___f_1869_, 0, v___x_1867_);
lean_closure_set(v___f_1869_, 1, v___x_1868_);
lean_closure_set(v___f_1869_, 2, v___x_1813_);
lean_inc(v_data_1866_);
v___x_1870_ = l_Lean_MessageData_hasTag(v___f_1869_, v_data_1866_);
if (v___x_1870_ == 0)
{
lean_dec_ref(v___x_1820_);
lean_del_object(v___x_1796_);
v_a_1785_ = v___x_1812_;
goto v___jp_1784_;
}
else
{
v___y_1822_ = v___y_1781_;
v___y_1823_ = v___y_1782_;
goto v___jp_1821_;
}
}
v___jp_1821_:
{
lean_object* v_toCold_1824_; lean_object* v_fileName_1825_; lean_object* v_pos_1826_; lean_object* v_endPos_1827_; uint8_t v_keepFullRange_1828_; uint8_t v_severity_1829_; uint8_t v_isSilent_1830_; lean_object* v_caption_1831_; lean_object* v_data_1832_; lean_object* v___x_1834_; uint8_t v_isShared_1835_; uint8_t v_isSharedCheck_1865_; 
v_toCold_1824_ = lean_ctor_get(v___y_1822_, 0);
v_fileName_1825_ = lean_ctor_get(v___x_1820_, 0);
v_pos_1826_ = lean_ctor_get(v___x_1820_, 1);
v_endPos_1827_ = lean_ctor_get(v___x_1820_, 2);
v_keepFullRange_1828_ = lean_ctor_get_uint8(v___x_1820_, sizeof(void*)*5);
v_severity_1829_ = lean_ctor_get_uint8(v___x_1820_, sizeof(void*)*5 + 1);
v_isSilent_1830_ = lean_ctor_get_uint8(v___x_1820_, sizeof(void*)*5 + 2);
v_caption_1831_ = lean_ctor_get(v___x_1820_, 3);
v_data_1832_ = lean_ctor_get(v___x_1820_, 4);
v_isSharedCheck_1865_ = !lean_is_exclusive(v___x_1820_);
if (v_isSharedCheck_1865_ == 0)
{
v___x_1834_ = v___x_1820_;
v_isShared_1835_ = v_isSharedCheck_1865_;
goto v_resetjp_1833_;
}
else
{
lean_inc(v_data_1832_);
lean_inc(v_caption_1831_);
lean_inc(v_endPos_1827_);
lean_inc(v_pos_1826_);
lean_inc(v_fileName_1825_);
lean_dec(v___x_1820_);
v___x_1834_ = lean_box(0);
v_isShared_1835_ = v_isSharedCheck_1865_;
goto v_resetjp_1833_;
}
v_resetjp_1833_:
{
lean_object* v_currNamespace_1836_; lean_object* v_openDecls_1837_; lean_object* v___x_1839_; 
v_currNamespace_1836_ = lean_ctor_get(v_toCold_1824_, 4);
v_openDecls_1837_ = lean_ctor_get(v_toCold_1824_, 5);
lean_inc(v_openDecls_1837_);
lean_inc(v_currNamespace_1836_);
if (v_isShared_1797_ == 0)
{
lean_ctor_set(v___x_1796_, 1, v_openDecls_1837_);
lean_ctor_set(v___x_1796_, 0, v_currNamespace_1836_);
v___x_1839_ = v___x_1796_;
goto v_reusejp_1838_;
}
else
{
lean_object* v_reuseFailAlloc_1864_; 
v_reuseFailAlloc_1864_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1864_, 0, v_currNamespace_1836_);
lean_ctor_set(v_reuseFailAlloc_1864_, 1, v_openDecls_1837_);
v___x_1839_ = v_reuseFailAlloc_1864_;
goto v_reusejp_1838_;
}
v_reusejp_1838_:
{
lean_object* v___x_1840_; lean_object* v___x_1842_; 
v___x_1840_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1840_, 0, v___x_1839_);
lean_ctor_set(v___x_1840_, 1, v_data_1832_);
if (v_isShared_1835_ == 0)
{
lean_ctor_set(v___x_1834_, 4, v___x_1840_);
v___x_1842_ = v___x_1834_;
goto v_reusejp_1841_;
}
else
{
lean_object* v_reuseFailAlloc_1863_; 
v_reuseFailAlloc_1863_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v_reuseFailAlloc_1863_, 0, v_fileName_1825_);
lean_ctor_set(v_reuseFailAlloc_1863_, 1, v_pos_1826_);
lean_ctor_set(v_reuseFailAlloc_1863_, 2, v_endPos_1827_);
lean_ctor_set(v_reuseFailAlloc_1863_, 3, v_caption_1831_);
lean_ctor_set(v_reuseFailAlloc_1863_, 4, v___x_1840_);
lean_ctor_set_uint8(v_reuseFailAlloc_1863_, sizeof(void*)*5, v_keepFullRange_1828_);
lean_ctor_set_uint8(v_reuseFailAlloc_1863_, sizeof(void*)*5 + 1, v_severity_1829_);
lean_ctor_set_uint8(v_reuseFailAlloc_1863_, sizeof(void*)*5 + 2, v_isSilent_1830_);
v___x_1842_ = v_reuseFailAlloc_1863_;
goto v_reusejp_1841_;
}
v_reusejp_1841_:
{
lean_object* v___x_1843_; lean_object* v_env_1844_; lean_object* v_nextMacroScope_1845_; lean_object* v_ngen_1846_; lean_object* v_auxDeclNGen_1847_; lean_object* v_traceState_1848_; lean_object* v_cache_1849_; lean_object* v_recordedDeps_1850_; lean_object* v_messages_1851_; lean_object* v_infoState_1852_; lean_object* v_snapshotTasks_1853_; lean_object* v___x_1855_; uint8_t v_isShared_1856_; uint8_t v_isSharedCheck_1862_; 
v___x_1843_ = lean_st_ref_take(v___y_1823_);
v_env_1844_ = lean_ctor_get(v___x_1843_, 0);
v_nextMacroScope_1845_ = lean_ctor_get(v___x_1843_, 1);
v_ngen_1846_ = lean_ctor_get(v___x_1843_, 2);
v_auxDeclNGen_1847_ = lean_ctor_get(v___x_1843_, 3);
v_traceState_1848_ = lean_ctor_get(v___x_1843_, 4);
v_cache_1849_ = lean_ctor_get(v___x_1843_, 5);
v_recordedDeps_1850_ = lean_ctor_get(v___x_1843_, 6);
v_messages_1851_ = lean_ctor_get(v___x_1843_, 7);
v_infoState_1852_ = lean_ctor_get(v___x_1843_, 8);
v_snapshotTasks_1853_ = lean_ctor_get(v___x_1843_, 9);
v_isSharedCheck_1862_ = !lean_is_exclusive(v___x_1843_);
if (v_isSharedCheck_1862_ == 0)
{
v___x_1855_ = v___x_1843_;
v_isShared_1856_ = v_isSharedCheck_1862_;
goto v_resetjp_1854_;
}
else
{
lean_inc(v_snapshotTasks_1853_);
lean_inc(v_infoState_1852_);
lean_inc(v_messages_1851_);
lean_inc(v_recordedDeps_1850_);
lean_inc(v_cache_1849_);
lean_inc(v_traceState_1848_);
lean_inc(v_auxDeclNGen_1847_);
lean_inc(v_ngen_1846_);
lean_inc(v_nextMacroScope_1845_);
lean_inc(v_env_1844_);
lean_dec(v___x_1843_);
v___x_1855_ = lean_box(0);
v_isShared_1856_ = v_isSharedCheck_1862_;
goto v_resetjp_1854_;
}
v_resetjp_1854_:
{
lean_object* v___x_1857_; lean_object* v___x_1859_; 
v___x_1857_ = l_Lean_MessageLog_add(v___x_1842_, v_messages_1851_);
if (v_isShared_1856_ == 0)
{
lean_ctor_set(v___x_1855_, 7, v___x_1857_);
v___x_1859_ = v___x_1855_;
goto v_reusejp_1858_;
}
else
{
lean_object* v_reuseFailAlloc_1861_; 
v_reuseFailAlloc_1861_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1861_, 0, v_env_1844_);
lean_ctor_set(v_reuseFailAlloc_1861_, 1, v_nextMacroScope_1845_);
lean_ctor_set(v_reuseFailAlloc_1861_, 2, v_ngen_1846_);
lean_ctor_set(v_reuseFailAlloc_1861_, 3, v_auxDeclNGen_1847_);
lean_ctor_set(v_reuseFailAlloc_1861_, 4, v_traceState_1848_);
lean_ctor_set(v_reuseFailAlloc_1861_, 5, v_cache_1849_);
lean_ctor_set(v_reuseFailAlloc_1861_, 6, v_recordedDeps_1850_);
lean_ctor_set(v_reuseFailAlloc_1861_, 7, v___x_1857_);
lean_ctor_set(v_reuseFailAlloc_1861_, 8, v_infoState_1852_);
lean_ctor_set(v_reuseFailAlloc_1861_, 9, v_snapshotTasks_1853_);
v___x_1859_ = v_reuseFailAlloc_1861_;
goto v_reusejp_1858_;
}
v_reusejp_1858_:
{
lean_object* v___x_1860_; 
v___x_1860_ = lean_st_ref_put(v___y_1823_, v___x_1859_);
v_a_1785_ = v___x_1812_;
goto v___jp_1784_;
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
v___jp_1784_:
{
size_t v___x_1786_; size_t v___x_1787_; 
v___x_1786_ = ((size_t)1ULL);
v___x_1787_ = lean_usize_add(v_i_1779_, v___x_1786_);
v_i_1779_ = v___x_1787_;
v_b_1780_ = v_a_1785_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__25___boxed(lean_object* v___x_1874_, lean_object* v_as_1875_, lean_object* v_sz_1876_, lean_object* v_i_1877_, lean_object* v_b_1878_, lean_object* v___y_1879_, lean_object* v___y_1880_, lean_object* v___y_1881_){
_start:
{
uint8_t v___x_36483__boxed_1882_; size_t v_sz_boxed_1883_; size_t v_i_boxed_1884_; lean_object* v_res_1885_; 
v___x_36483__boxed_1882_ = lean_unbox(v___x_1874_);
v_sz_boxed_1883_ = lean_unbox_usize(v_sz_1876_);
lean_dec(v_sz_1876_);
v_i_boxed_1884_ = lean_unbox_usize(v_i_1877_);
lean_dec(v_i_1877_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__25(v___x_36483__boxed_1882_, v_as_1875_, v_sz_boxed_1883_, v_i_boxed_1884_, v_b_1878_, v___y_1879_, v___y_1880_);
v_res_1885_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1885_, 0, _res.v0);
}
lean_dec(v___y_1880_);
lean_dec_ref(v___y_1879_);
lean_dec_ref(v_as_1875_);
return v_res_1885_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22_spec__26___redArg(lean_object* v_a_1886_, lean_object* v_fallback_1887_, lean_object* v_x_1888_){
_start:
{
if (!lean_is_scalar(v_x_1888_))
{
lean_object* v_key_1889_; lean_object* v_value_1890_; lean_object* v_tail_1891_; lean_object* v_fst_1892_; lean_object* v_snd_1893_; lean_object* v_fst_1894_; lean_object* v_snd_1895_; uint8_t v_decide_1896_; 
v_key_1889_ = lean_ctor_get(v_x_1888_, 0);
v_value_1890_ = lean_ctor_get(v_x_1888_, 1);
v_tail_1891_ = lean_ctor_get(v_x_1888_, 2);
v_fst_1892_ = lean_ctor_get(v_key_1889_, 0);
v_snd_1893_ = lean_ctor_get(v_key_1889_, 1);
v_fst_1894_ = lean_ctor_get(v_a_1886_, 0);
v_snd_1895_ = lean_ctor_get(v_a_1886_, 1);
v_decide_1896_ = lean_nat_dec_eq(v_fst_1892_, v_fst_1894_);
if (v_decide_1896_ == 0)
{
v_x_1888_ = v_tail_1891_;
goto _start;
}
else
{
uint8_t v_decide_1898_; 
v_decide_1898_ = lean_nat_dec_eq(v_snd_1893_, v_snd_1895_);
if (v_decide_1898_ == 0)
{
v_x_1888_ = v_tail_1891_;
goto _start;
}
else
{
lean_inc(v_value_1890_);
return v_value_1890_;
}
}
}
else
{
lean_inc(v_fallback_1887_);
return v_fallback_1887_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22_spec__26___redArg___boxed(lean_object* v_a_1900_, lean_object* v_fallback_1901_, lean_object* v_x_1902_){
_start:
{
lean_object* v_res_1903_; 
v_res_1903_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22_spec__26___redArg(v_a_1900_, v_fallback_1901_, v_x_1902_);
lean_dec(v_x_1902_);
lean_dec(v_fallback_1901_);
lean_dec_ref(v_a_1900_);
return v_res_1903_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22___redArg(lean_object* v_m_1904_, lean_object* v_a_1905_, lean_object* v_fallback_1906_){
_start:
{
lean_object* v_buckets_1907_; lean_object* v_fst_1908_; lean_object* v_snd_1909_; lean_object* v___x_1910_; uint64_t v___x_1911_; uint64_t v___x_1912_; uint64_t v___x_1913_; uint64_t v___x_1914_; uint64_t v___x_1915_; uint64_t v_fold_1916_; uint64_t v___x_1917_; uint64_t v___x_1918_; uint64_t v___x_1919_; size_t v___x_1920_; size_t v___x_1921_; size_t v___x_1922_; size_t v___x_1923_; size_t v___x_1924_; lean_object* v___x_1925_; lean_object* v___x_1926_; 
v_buckets_1907_ = lean_ctor_get(v_m_1904_, 1);
v_fst_1908_ = lean_ctor_get(v_a_1905_, 0);
v_snd_1909_ = lean_ctor_get(v_a_1905_, 1);
v___x_1910_ = lean_array_get_size(v_buckets_1907_);
v___x_1911_ = l_String_instHashableRaw_hash(v_fst_1908_);
v___x_1912_ = l_String_instHashableRaw_hash(v_snd_1909_);
v___x_1913_ = lean_uint64_mix_hash(v___x_1911_, v___x_1912_);
v___x_1914_ = 32ULL;
v___x_1915_ = lean_uint64_shift_right(v___x_1913_, v___x_1914_);
v_fold_1916_ = lean_uint64_xor(v___x_1913_, v___x_1915_);
v___x_1917_ = 16ULL;
v___x_1918_ = lean_uint64_shift_right(v_fold_1916_, v___x_1917_);
v___x_1919_ = lean_uint64_xor(v_fold_1916_, v___x_1918_);
v___x_1920_ = lean_uint64_to_usize(v___x_1919_);
v___x_1921_ = lean_usize_of_nat(v___x_1910_);
v___x_1922_ = ((size_t)1ULL);
v___x_1923_ = lean_usize_sub(v___x_1921_, v___x_1922_);
v___x_1924_ = lean_usize_land(v___x_1920_, v___x_1923_);
v___x_1925_ = lean_array_uget_borrowed(v_buckets_1907_, v___x_1924_);
v___x_1926_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22_spec__26___redArg(v_a_1905_, v_fallback_1906_, v___x_1925_);
return v___x_1926_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22___redArg___boxed(lean_object* v_m_1927_, lean_object* v_a_1928_, lean_object* v_fallback_1929_){
_start:
{
lean_object* v_res_1930_; 
v_res_1930_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22___redArg(v_m_1927_, v_a_1928_, v_fallback_1929_);
lean_dec(v_fallback_1929_);
lean_dec_ref(v_a_1928_);
lean_dec_ref(v_m_1927_);
return v_res_1930_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__28___redArg(lean_object* v_a_1931_, lean_object* v_x_1932_){
_start:
{
if (!lean_is_scalar(v_x_1932_))
{
lean_object* v_key_1934_; lean_object* v_tail_1935_; lean_object* v_fst_1936_; lean_object* v_snd_1937_; lean_object* v_fst_1938_; lean_object* v_snd_1939_; uint8_t v_decide_1940_; 
v_key_1934_ = lean_ctor_get(v_x_1932_, 0);
v_tail_1935_ = lean_ctor_get(v_x_1932_, 2);
v_fst_1936_ = lean_ctor_get(v_key_1934_, 0);
v_snd_1937_ = lean_ctor_get(v_key_1934_, 1);
v_fst_1938_ = lean_ctor_get(v_a_1931_, 0);
v_snd_1939_ = lean_ctor_get(v_a_1931_, 1);
v_decide_1940_ = lean_nat_dec_eq(v_fst_1936_, v_fst_1938_);
if (v_decide_1940_ == 0)
{
v_x_1932_ = v_tail_1935_;
goto _start;
}
else
{
uint8_t v_decide_1942_; 
v_decide_1942_ = lean_nat_dec_eq(v_snd_1937_, v_snd_1939_);
if (v_decide_1942_ == 0)
{
v_x_1932_ = v_tail_1935_;
goto _start;
}
else
{
return v_decide_1942_;
}
}
}
else
{
uint8_t v___x_1933_; 
v___x_1933_ = 0;
return v___x_1933_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__28___redArg___boxed(lean_object* v_a_1944_, lean_object* v_x_1945_){
_start:
{
uint8_t v_res_1946_; lean_object* v_r_1947_; 
v_res_1946_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__28___redArg(v_a_1944_, v_x_1945_);
lean_dec(v_x_1945_);
lean_dec_ref(v_a_1944_);
v_r_1947_ = lean_box(v_res_1946_);
return v_r_1947_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29_spec__41_spec__51___redArg(lean_object* v_x_1948_, lean_object* v_x_1949_){
_start:
{
if (!lean_is_scalar(v_x_1949_))
{
lean_object* v_key_1950_; lean_object* v_value_1951_; lean_object* v_tail_1952_; lean_object* v___x_1954_; uint8_t v_isShared_1955_; uint8_t v_isSharedCheck_1979_; 
v_key_1950_ = lean_ctor_get(v_x_1949_, 0);
v_value_1951_ = lean_ctor_get(v_x_1949_, 1);
v_tail_1952_ = lean_ctor_get(v_x_1949_, 2);
v_isSharedCheck_1979_ = !lean_is_exclusive(v_x_1949_);
if (v_isSharedCheck_1979_ == 0)
{
v___x_1954_ = v_x_1949_;
v_isShared_1955_ = v_isSharedCheck_1979_;
goto v_resetjp_1953_;
}
else
{
lean_inc(v_tail_1952_);
lean_inc(v_value_1951_);
lean_inc(v_key_1950_);
lean_dec(v_x_1949_);
v___x_1954_ = lean_box(0);
v_isShared_1955_ = v_isSharedCheck_1979_;
goto v_resetjp_1953_;
}
v_resetjp_1953_:
{
lean_object* v_fst_1956_; lean_object* v_snd_1957_; lean_object* v___x_1958_; uint64_t v___x_1959_; uint64_t v___x_1960_; uint64_t v___x_1961_; uint64_t v___x_1962_; uint64_t v___x_1963_; uint64_t v_fold_1964_; uint64_t v___x_1965_; uint64_t v___x_1966_; uint64_t v___x_1967_; size_t v___x_1968_; size_t v___x_1969_; size_t v___x_1970_; size_t v___x_1971_; size_t v___x_1972_; lean_object* v___x_1973_; lean_object* v___x_1975_; 
v_fst_1956_ = lean_ctor_get(v_key_1950_, 0);
v_snd_1957_ = lean_ctor_get(v_key_1950_, 1);
v___x_1958_ = lean_array_get_size(v_x_1948_);
v___x_1959_ = l_String_instHashableRaw_hash(v_fst_1956_);
v___x_1960_ = l_String_instHashableRaw_hash(v_snd_1957_);
v___x_1961_ = lean_uint64_mix_hash(v___x_1959_, v___x_1960_);
v___x_1962_ = 32ULL;
v___x_1963_ = lean_uint64_shift_right(v___x_1961_, v___x_1962_);
v_fold_1964_ = lean_uint64_xor(v___x_1961_, v___x_1963_);
v___x_1965_ = 16ULL;
v___x_1966_ = lean_uint64_shift_right(v_fold_1964_, v___x_1965_);
v___x_1967_ = lean_uint64_xor(v_fold_1964_, v___x_1966_);
v___x_1968_ = lean_uint64_to_usize(v___x_1967_);
v___x_1969_ = lean_usize_of_nat(v___x_1958_);
v___x_1970_ = ((size_t)1ULL);
v___x_1971_ = lean_usize_sub(v___x_1969_, v___x_1970_);
v___x_1972_ = lean_usize_land(v___x_1968_, v___x_1971_);
v___x_1973_ = lean_array_uget_borrowed(v_x_1948_, v___x_1972_);
lean_inc(v___x_1973_);
if (v_isShared_1955_ == 0)
{
lean_ctor_set(v___x_1954_, 2, v___x_1973_);
v___x_1975_ = v___x_1954_;
goto v_reusejp_1974_;
}
else
{
lean_object* v_reuseFailAlloc_1978_; 
v_reuseFailAlloc_1978_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1978_, 0, v_key_1950_);
lean_ctor_set(v_reuseFailAlloc_1978_, 1, v_value_1951_);
lean_ctor_set(v_reuseFailAlloc_1978_, 2, v___x_1973_);
v___x_1975_ = v_reuseFailAlloc_1978_;
goto v_reusejp_1974_;
}
v_reusejp_1974_:
{
lean_object* v___x_1976_; 
v___x_1976_ = lean_array_uset(v_x_1948_, v___x_1972_, v___x_1975_);
v_x_1948_ = v___x_1976_;
v_x_1949_ = v_tail_1952_;
goto _start;
}
}
}
else
{
return v_x_1948_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29_spec__41___redArg(lean_object* v_i_1980_, lean_object* v_source_1981_, lean_object* v_target_1982_){
_start:
{
lean_object* v___x_1983_; uint8_t v___x_1984_; 
v___x_1983_ = lean_array_get_size(v_source_1981_);
v___x_1984_ = lean_nat_dec_lt(v_i_1980_, v___x_1983_);
if (v___x_1984_ == 0)
{
lean_dec_ref(v_source_1981_);
lean_dec(v_i_1980_);
return v_target_1982_;
}
else
{
lean_object* v_xs_1985_; lean_object* v_es_1986_; lean_object* v___x_1987_; lean_object* v_source_1988_; lean_object* v_target_1989_; lean_object* v___x_1990_; lean_object* v___x_1991_; 
v_xs_1985_ = lean_ensure_exclusive_array(v_source_1981_);
v_es_1986_ = lean_array_fget_borrowed(v_xs_1985_, v_i_1980_);
v___x_1987_ = lean_box(0);
v_source_1988_ = lean_array_fset_exclusive_no_dec(v_xs_1985_, v_i_1980_, v___x_1987_);
v_target_1989_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29_spec__41_spec__51___redArg(v_target_1982_, v_es_1986_);
v___x_1990_ = lean_unsigned_to_nat(1u);
v___x_1991_ = lean_nat_add(v_i_1980_, v___x_1990_);
lean_dec(v_i_1980_);
v_i_1980_ = v___x_1991_;
v_source_1981_ = v_source_1988_;
v_target_1982_ = v_target_1989_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29___redArg(lean_object* v_data_1993_){
_start:
{
lean_object* v___x_1994_; lean_object* v___x_1995_; lean_object* v_nbuckets_1996_; lean_object* v___x_1997_; lean_object* v___x_1998_; lean_object* v___x_1999_; lean_object* v___x_2000_; lean_object* v___x_2001_; 
v___x_1994_ = lean_array_get_size(v_data_1993_);
v___x_1995_ = lean_unsigned_to_nat(2u);
v_nbuckets_1996_ = lean_nat_mul(v___x_1994_, v___x_1995_);
v___x_1997_ = lean_unsigned_to_nat(0u);
v___x_1998_ = lean_box(0);
v___x_1999_ = lean_mk_array(v_nbuckets_1996_, v___x_1998_);
v___x_2000_ = lean_array_propagate_mark(v_data_1993_, v___x_1999_);
v___x_2001_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29_spec__41___redArg(v___x_1997_, v_data_1993_, v___x_2000_);
return v___x_2001_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__30___redArg(lean_object* v_a_2002_, lean_object* v_b_2003_, lean_object* v_x_2004_){
_start:
{
if (!lean_is_scalar(v_x_2004_))
{
lean_object* v_key_2005_; lean_object* v_value_2006_; lean_object* v_tail_2007_; lean_object* v___x_2009_; uint8_t v_isShared_2010_; uint8_t v_isSharedCheck_2023_; 
v_key_2005_ = lean_ctor_get(v_x_2004_, 0);
v_value_2006_ = lean_ctor_get(v_x_2004_, 1);
v_tail_2007_ = lean_ctor_get(v_x_2004_, 2);
v_isSharedCheck_2023_ = !lean_is_exclusive(v_x_2004_);
if (v_isSharedCheck_2023_ == 0)
{
v___x_2009_ = v_x_2004_;
v_isShared_2010_ = v_isSharedCheck_2023_;
goto v_resetjp_2008_;
}
else
{
lean_inc(v_tail_2007_);
lean_inc(v_value_2006_);
lean_inc(v_key_2005_);
lean_dec(v_x_2004_);
v___x_2009_ = lean_box(0);
v_isShared_2010_ = v_isSharedCheck_2023_;
goto v_resetjp_2008_;
}
v_resetjp_2008_:
{
lean_object* v_fst_2016_; lean_object* v_snd_2017_; lean_object* v_fst_2018_; lean_object* v_snd_2019_; uint8_t v_decide_2020_; 
v_fst_2016_ = lean_ctor_get(v_key_2005_, 0);
v_snd_2017_ = lean_ctor_get(v_key_2005_, 1);
v_fst_2018_ = lean_ctor_get(v_a_2002_, 0);
v_snd_2019_ = lean_ctor_get(v_a_2002_, 1);
v_decide_2020_ = lean_nat_dec_eq(v_fst_2016_, v_fst_2018_);
if (v_decide_2020_ == 0)
{
goto v___jp_2011_;
}
else
{
uint8_t v_decide_2021_; 
v_decide_2021_ = lean_nat_dec_eq(v_snd_2017_, v_snd_2019_);
if (v_decide_2021_ == 0)
{
goto v___jp_2011_;
}
else
{
lean_object* v___x_2022_; 
lean_del_object(v___x_2009_);
lean_dec(v_value_2006_);
lean_dec(v_key_2005_);
v___x_2022_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2022_, 0, v_a_2002_);
lean_ctor_set(v___x_2022_, 1, v_b_2003_);
lean_ctor_set(v___x_2022_, 2, v_tail_2007_);
return v___x_2022_;
}
}
v___jp_2011_:
{
lean_object* v___x_2012_; lean_object* v___x_2014_; 
v___x_2012_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__30___redArg(v_a_2002_, v_b_2003_, v_tail_2007_);
if (v_isShared_2010_ == 0)
{
lean_ctor_set(v___x_2009_, 2, v___x_2012_);
v___x_2014_ = v___x_2009_;
goto v_reusejp_2013_;
}
else
{
lean_object* v_reuseFailAlloc_2015_; 
v_reuseFailAlloc_2015_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2015_, 0, v_key_2005_);
lean_ctor_set(v_reuseFailAlloc_2015_, 1, v_value_2006_);
lean_ctor_set(v_reuseFailAlloc_2015_, 2, v___x_2012_);
v___x_2014_ = v_reuseFailAlloc_2015_;
goto v_reusejp_2013_;
}
v_reusejp_2013_:
{
return v___x_2014_;
}
}
}
}
else
{
lean_dec(v_b_2003_);
lean_dec_ref(v_a_2002_);
return v_x_2004_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23___redArg(lean_object* v_m_2024_, lean_object* v_a_2025_, lean_object* v_b_2026_){
_start:
{
lean_object* v_size_2027_; lean_object* v_buckets_2028_; lean_object* v___x_2030_; uint8_t v_isShared_2031_; uint8_t v_isSharedCheck_2075_; 
v_size_2027_ = lean_ctor_get(v_m_2024_, 0);
v_buckets_2028_ = lean_ctor_get(v_m_2024_, 1);
v_isSharedCheck_2075_ = !lean_is_exclusive(v_m_2024_);
if (v_isSharedCheck_2075_ == 0)
{
v___x_2030_ = v_m_2024_;
v_isShared_2031_ = v_isSharedCheck_2075_;
goto v_resetjp_2029_;
}
else
{
lean_inc(v_buckets_2028_);
lean_inc(v_size_2027_);
lean_dec(v_m_2024_);
v___x_2030_ = lean_box(0);
v_isShared_2031_ = v_isSharedCheck_2075_;
goto v_resetjp_2029_;
}
v_resetjp_2029_:
{
lean_object* v_fst_2032_; lean_object* v_snd_2033_; lean_object* v___x_2034_; uint64_t v___x_2035_; uint64_t v___x_2036_; uint64_t v___x_2037_; uint64_t v___x_2038_; uint64_t v___x_2039_; uint64_t v_fold_2040_; uint64_t v___x_2041_; uint64_t v___x_2042_; uint64_t v___x_2043_; size_t v___x_2044_; size_t v___x_2045_; size_t v___x_2046_; size_t v___x_2047_; size_t v___x_2048_; lean_object* v_bkt_2049_; uint8_t v___x_2050_; 
v_fst_2032_ = lean_ctor_get(v_a_2025_, 0);
v_snd_2033_ = lean_ctor_get(v_a_2025_, 1);
v___x_2034_ = lean_array_get_size(v_buckets_2028_);
v___x_2035_ = l_String_instHashableRaw_hash(v_fst_2032_);
v___x_2036_ = l_String_instHashableRaw_hash(v_snd_2033_);
v___x_2037_ = lean_uint64_mix_hash(v___x_2035_, v___x_2036_);
v___x_2038_ = 32ULL;
v___x_2039_ = lean_uint64_shift_right(v___x_2037_, v___x_2038_);
v_fold_2040_ = lean_uint64_xor(v___x_2037_, v___x_2039_);
v___x_2041_ = 16ULL;
v___x_2042_ = lean_uint64_shift_right(v_fold_2040_, v___x_2041_);
v___x_2043_ = lean_uint64_xor(v_fold_2040_, v___x_2042_);
v___x_2044_ = lean_uint64_to_usize(v___x_2043_);
v___x_2045_ = lean_usize_of_nat(v___x_2034_);
v___x_2046_ = ((size_t)1ULL);
v___x_2047_ = lean_usize_sub(v___x_2045_, v___x_2046_);
v___x_2048_ = lean_usize_land(v___x_2044_, v___x_2047_);
v_bkt_2049_ = lean_array_uget_borrowed(v_buckets_2028_, v___x_2048_);
v___x_2050_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__28___redArg(v_a_2025_, v_bkt_2049_);
if (v___x_2050_ == 0)
{
lean_object* v___x_2051_; lean_object* v_size_x27_2052_; lean_object* v___x_2053_; lean_object* v_buckets_x27_2054_; lean_object* v___x_2055_; lean_object* v___x_2056_; lean_object* v___x_2057_; lean_object* v___x_2058_; lean_object* v___x_2059_; uint8_t v___x_2060_; 
v___x_2051_ = lean_unsigned_to_nat(1u);
v_size_x27_2052_ = lean_nat_add(v_size_2027_, v___x_2051_);
lean_dec(v_size_2027_);
lean_inc(v_bkt_2049_);
v___x_2053_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2053_, 0, v_a_2025_);
lean_ctor_set(v___x_2053_, 1, v_b_2026_);
lean_ctor_set(v___x_2053_, 2, v_bkt_2049_);
v_buckets_x27_2054_ = lean_array_uset(v_buckets_2028_, v___x_2048_, v___x_2053_);
v___x_2055_ = lean_unsigned_to_nat(4u);
v___x_2056_ = lean_nat_mul(v_size_x27_2052_, v___x_2055_);
v___x_2057_ = lean_unsigned_to_nat(3u);
v___x_2058_ = lean_nat_div(v___x_2056_, v___x_2057_);
lean_dec(v___x_2056_);
v___x_2059_ = lean_array_get_size(v_buckets_x27_2054_);
v___x_2060_ = lean_nat_dec_le(v___x_2058_, v___x_2059_);
lean_dec(v___x_2058_);
if (v___x_2060_ == 0)
{
lean_object* v_val_2061_; lean_object* v___x_2063_; 
v_val_2061_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29___redArg(v_buckets_x27_2054_);
if (v_isShared_2031_ == 0)
{
lean_ctor_set(v___x_2030_, 1, v_val_2061_);
lean_ctor_set(v___x_2030_, 0, v_size_x27_2052_);
v___x_2063_ = v___x_2030_;
goto v_reusejp_2062_;
}
else
{
lean_object* v_reuseFailAlloc_2064_; 
v_reuseFailAlloc_2064_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2064_, 0, v_size_x27_2052_);
lean_ctor_set(v_reuseFailAlloc_2064_, 1, v_val_2061_);
v___x_2063_ = v_reuseFailAlloc_2064_;
goto v_reusejp_2062_;
}
v_reusejp_2062_:
{
return v___x_2063_;
}
}
else
{
lean_object* v___x_2066_; 
if (v_isShared_2031_ == 0)
{
lean_ctor_set(v___x_2030_, 1, v_buckets_x27_2054_);
lean_ctor_set(v___x_2030_, 0, v_size_x27_2052_);
v___x_2066_ = v___x_2030_;
goto v_reusejp_2065_;
}
else
{
lean_object* v_reuseFailAlloc_2067_; 
v_reuseFailAlloc_2067_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2067_, 0, v_size_x27_2052_);
lean_ctor_set(v_reuseFailAlloc_2067_, 1, v_buckets_x27_2054_);
v___x_2066_ = v_reuseFailAlloc_2067_;
goto v_reusejp_2065_;
}
v_reusejp_2065_:
{
return v___x_2066_;
}
}
}
else
{
lean_object* v___x_2068_; lean_object* v_buckets_x27_2069_; lean_object* v___x_2070_; lean_object* v___x_2071_; lean_object* v___x_2073_; 
lean_inc(v_bkt_2049_);
v___x_2068_ = lean_box(0);
v_buckets_x27_2069_ = lean_array_uset(v_buckets_2028_, v___x_2048_, v___x_2068_);
v___x_2070_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__30___redArg(v_a_2025_, v_b_2026_, v_bkt_2049_);
v___x_2071_ = lean_array_uset(v_buckets_x27_2069_, v___x_2048_, v___x_2070_);
if (v_isShared_2031_ == 0)
{
lean_ctor_set(v___x_2030_, 1, v___x_2071_);
v___x_2073_ = v___x_2030_;
goto v_reusejp_2072_;
}
else
{
lean_object* v_reuseFailAlloc_2074_; 
v_reuseFailAlloc_2074_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2074_, 0, v_size_2027_);
lean_ctor_set(v_reuseFailAlloc_2074_, 1, v___x_2071_);
v___x_2073_ = v_reuseFailAlloc_2074_;
goto v_reusejp_2072_;
}
v_reusejp_2072_:
{
return v___x_2073_;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56___redArg(uint8_t v___x_2078_, lean_object* v_as_2079_, size_t v_sz_2080_, size_t v_i_2081_, lean_object* v_b_2082_, lean_object* v___y_2083_){
_start:
{
uint8_t v___x_2085_; 
v___x_2085_ = lean_usize_dec_lt(v_i_2081_, v_sz_2080_);
if (v___x_2085_ == 0)
{
uint8_t v_tag_2086_; 
v_tag_2086_ = 0;
struct lean_results_1 _res = {v_b_2082_, v_tag_2086_};
return _res;
}
else
{
lean_object* v_snd_2087_; lean_object* v___x_2089_; uint8_t v_isShared_2090_; uint8_t v_isSharedCheck_2125_; 
v_snd_2087_ = lean_ctor_get(v_b_2082_, 1);
v_isSharedCheck_2125_ = !lean_is_exclusive(v_b_2082_);
if (v_isSharedCheck_2125_ == 0)
{
lean_object* v_unused_2126_; 
v_unused_2126_ = lean_ctor_get(v_b_2082_, 0);
lean_dec(v_unused_2126_);
v___x_2089_ = v_b_2082_;
v_isShared_2090_ = v_isSharedCheck_2125_;
goto v_resetjp_2088_;
}
else
{
lean_inc(v_snd_2087_);
lean_dec(v_b_2082_);
v___x_2089_ = lean_box(0);
v_isShared_2090_ = v_isSharedCheck_2125_;
goto v_resetjp_2088_;
}
v_resetjp_2088_:
{
lean_object* v_ref_2091_; lean_object* v_a_2092_; lean_object* v_ref_2093_; lean_object* v_msg_2094_; lean_object* v___x_2096_; uint8_t v_isShared_2097_; uint8_t v_isSharedCheck_2124_; 
v_ref_2091_ = lean_ctor_get(v___y_2083_, 2);
v_a_2092_ = lean_array_uget(v_as_2079_, v_i_2081_);
v_ref_2093_ = lean_ctor_get(v_a_2092_, 0);
v_msg_2094_ = lean_ctor_get(v_a_2092_, 1);
v_isSharedCheck_2124_ = !lean_is_exclusive(v_a_2092_);
if (v_isSharedCheck_2124_ == 0)
{
v___x_2096_ = v_a_2092_;
v_isShared_2097_ = v_isSharedCheck_2124_;
goto v_resetjp_2095_;
}
else
{
lean_inc(v_msg_2094_);
lean_inc(v_ref_2093_);
lean_dec(v_a_2092_);
v___x_2096_ = lean_box(0);
v_isShared_2097_ = v_isSharedCheck_2124_;
goto v_resetjp_2095_;
}
v_resetjp_2095_:
{
lean_object* v___x_2098_; lean_object* v___y_2100_; lean_object* v___y_2101_; lean_object* v_ref_2116_; lean_object* v___y_2118_; lean_object* v___x_2121_; 
v___x_2098_ = lean_box(0);
v_ref_2116_ = l_Lean_replaceRef(v_ref_2093_, v_ref_2091_);
lean_dec(v_ref_2093_);
v___x_2121_ = l_Lean_Syntax_getPos_x3f(v_ref_2116_, v___x_2078_);
if (!lean_is_scalar(v___x_2121_))
{
lean_object* v_val_2123_; 
v_val_2123_ = lean_ctor_get(v___x_2121_, 0);
lean_inc(v_val_2123_);
lean_dec_ref_known(v___x_2121_, 1);
v___y_2118_ = v_val_2123_;
goto v___jp_2117_;
}
else
{
lean_object* v___x_2122_; 
v___x_2122_ = lean_unsigned_to_nat(0u);
v___y_2118_ = v___x_2122_;
goto v___jp_2117_;
}
v___jp_2099_:
{
lean_object* v___x_2103_; 
if (v_isShared_2090_ == 0)
{
lean_ctor_set(v___x_2089_, 1, v___y_2101_);
lean_ctor_set(v___x_2089_, 0, v___y_2100_);
v___x_2103_ = v___x_2089_;
goto v_reusejp_2102_;
}
else
{
lean_object* v_reuseFailAlloc_2115_; 
v_reuseFailAlloc_2115_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2115_, 0, v___y_2100_);
lean_ctor_set(v_reuseFailAlloc_2115_, 1, v___y_2101_);
v___x_2103_ = v_reuseFailAlloc_2115_;
goto v_reusejp_2102_;
}
v_reusejp_2102_:
{
lean_object* v___x_2104_; lean_object* v___x_2105_; lean_object* v___x_2106_; lean_object* v_pos2traces_2107_; lean_object* v___x_2109_; 
v___x_2104_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56___redArg___closed__0));
v___x_2105_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22___redArg(v_snd_2087_, v___x_2103_, v___x_2104_);
v___x_2106_ = lean_array_push(v___x_2105_, v_msg_2094_);
v_pos2traces_2107_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23___redArg(v_snd_2087_, v___x_2103_, v___x_2106_);
if (v_isShared_2097_ == 0)
{
lean_ctor_set(v___x_2096_, 1, v_pos2traces_2107_);
lean_ctor_set(v___x_2096_, 0, v___x_2098_);
v___x_2109_ = v___x_2096_;
goto v_reusejp_2108_;
}
else
{
lean_object* v_reuseFailAlloc_2114_; 
v_reuseFailAlloc_2114_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2114_, 0, v___x_2098_);
lean_ctor_set(v_reuseFailAlloc_2114_, 1, v_pos2traces_2107_);
v___x_2109_ = v_reuseFailAlloc_2114_;
goto v_reusejp_2108_;
}
v_reusejp_2108_:
{
size_t v___x_2110_; size_t v___x_2111_; 
v___x_2110_ = ((size_t)1ULL);
v___x_2111_ = lean_usize_add(v_i_2081_, v___x_2110_);
v_i_2081_ = v___x_2111_;
v_b_2082_ = v___x_2109_;
goto _start;
}
}
}
v___jp_2117_:
{
lean_object* v___x_2119_; 
v___x_2119_ = l_Lean_Syntax_getTailPos_x3f(v_ref_2116_, v___x_2078_);
lean_dec(v_ref_2116_);
if (!lean_is_scalar(v___x_2119_))
{
lean_object* v_val_2120_; 
v_val_2120_ = lean_ctor_get(v___x_2119_, 0);
lean_inc(v_val_2120_);
lean_dec_ref_known(v___x_2119_, 1);
v___y_2100_ = v___y_2118_;
v___y_2101_ = v_val_2120_;
goto v___jp_2099_;
}
else
{
lean_inc(v___y_2118_);
v___y_2100_ = v___y_2118_;
v___y_2101_ = v___y_2118_;
goto v___jp_2099_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56___redArg___boxed(lean_object* v___x_2127_, lean_object* v_as_2128_, lean_object* v_sz_2129_, lean_object* v_i_2130_, lean_object* v_b_2131_, lean_object* v___y_2132_, lean_object* v___y_2133_){
_start:
{
uint8_t v___x_36934__boxed_2134_; size_t v_sz_boxed_2135_; size_t v_i_boxed_2136_; lean_object* v_res_2137_; 
v___x_36934__boxed_2134_ = lean_unbox(v___x_2127_);
v_sz_boxed_2135_ = lean_unbox_usize(v_sz_2129_);
lean_dec(v_sz_2129_);
v_i_boxed_2136_ = lean_unbox_usize(v_i_2130_);
lean_dec(v_i_2130_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56___redArg(v___x_36934__boxed_2134_, v_as_2128_, v_sz_boxed_2135_, v_i_boxed_2136_, v_b_2131_, v___y_2132_);
v_res_2137_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2137_, 0, _res.v0);
}
lean_dec_ref(v___y_2132_);
lean_dec_ref(v_as_2128_);
return v_res_2137_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46(uint8_t v___x_2138_, lean_object* v_as_2139_, size_t v_sz_2140_, size_t v_i_2141_, lean_object* v_b_2142_, lean_object* v___y_2143_, lean_object* v___y_2144_){
_start:
{
uint8_t v___x_2146_; 
v___x_2146_ = lean_usize_dec_lt(v_i_2141_, v_sz_2140_);
if (v___x_2146_ == 0)
{
uint8_t v_tag_2147_; 
v_tag_2147_ = 0;
struct lean_results_1 _res = {v_b_2142_, v_tag_2147_};
return _res;
}
else
{
lean_object* v_snd_2148_; lean_object* v___x_2150_; uint8_t v_isShared_2151_; uint8_t v_isSharedCheck_2186_; 
v_snd_2148_ = lean_ctor_get(v_b_2142_, 1);
v_isSharedCheck_2186_ = !lean_is_exclusive(v_b_2142_);
if (v_isSharedCheck_2186_ == 0)
{
lean_object* v_unused_2187_; 
v_unused_2187_ = lean_ctor_get(v_b_2142_, 0);
lean_dec(v_unused_2187_);
v___x_2150_ = v_b_2142_;
v_isShared_2151_ = v_isSharedCheck_2186_;
goto v_resetjp_2149_;
}
else
{
lean_inc(v_snd_2148_);
lean_dec(v_b_2142_);
v___x_2150_ = lean_box(0);
v_isShared_2151_ = v_isSharedCheck_2186_;
goto v_resetjp_2149_;
}
v_resetjp_2149_:
{
lean_object* v_ref_2152_; lean_object* v_a_2153_; lean_object* v_ref_2154_; lean_object* v_msg_2155_; lean_object* v___x_2157_; uint8_t v_isShared_2158_; uint8_t v_isSharedCheck_2185_; 
v_ref_2152_ = lean_ctor_get(v___y_2143_, 2);
v_a_2153_ = lean_array_uget(v_as_2139_, v_i_2141_);
v_ref_2154_ = lean_ctor_get(v_a_2153_, 0);
v_msg_2155_ = lean_ctor_get(v_a_2153_, 1);
v_isSharedCheck_2185_ = !lean_is_exclusive(v_a_2153_);
if (v_isSharedCheck_2185_ == 0)
{
v___x_2157_ = v_a_2153_;
v_isShared_2158_ = v_isSharedCheck_2185_;
goto v_resetjp_2156_;
}
else
{
lean_inc(v_msg_2155_);
lean_inc(v_ref_2154_);
lean_dec(v_a_2153_);
v___x_2157_ = lean_box(0);
v_isShared_2158_ = v_isSharedCheck_2185_;
goto v_resetjp_2156_;
}
v_resetjp_2156_:
{
lean_object* v___x_2159_; lean_object* v___y_2161_; lean_object* v___y_2162_; lean_object* v_ref_2177_; lean_object* v___y_2179_; lean_object* v___x_2182_; 
v___x_2159_ = lean_box(0);
v_ref_2177_ = l_Lean_replaceRef(v_ref_2154_, v_ref_2152_);
lean_dec(v_ref_2154_);
v___x_2182_ = l_Lean_Syntax_getPos_x3f(v_ref_2177_, v___x_2138_);
if (!lean_is_scalar(v___x_2182_))
{
lean_object* v_val_2184_; 
v_val_2184_ = lean_ctor_get(v___x_2182_, 0);
lean_inc(v_val_2184_);
lean_dec_ref_known(v___x_2182_, 1);
v___y_2179_ = v_val_2184_;
goto v___jp_2178_;
}
else
{
lean_object* v___x_2183_; 
v___x_2183_ = lean_unsigned_to_nat(0u);
v___y_2179_ = v___x_2183_;
goto v___jp_2178_;
}
v___jp_2160_:
{
lean_object* v___x_2164_; 
if (v_isShared_2151_ == 0)
{
lean_ctor_set(v___x_2150_, 1, v___y_2162_);
lean_ctor_set(v___x_2150_, 0, v___y_2161_);
v___x_2164_ = v___x_2150_;
goto v_reusejp_2163_;
}
else
{
lean_object* v_reuseFailAlloc_2176_; 
v_reuseFailAlloc_2176_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2176_, 0, v___y_2161_);
lean_ctor_set(v_reuseFailAlloc_2176_, 1, v___y_2162_);
v___x_2164_ = v_reuseFailAlloc_2176_;
goto v_reusejp_2163_;
}
v_reusejp_2163_:
{
lean_object* v___x_2165_; lean_object* v___x_2166_; lean_object* v___x_2167_; lean_object* v_pos2traces_2168_; lean_object* v___x_2170_; 
v___x_2165_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56___redArg___closed__0));
v___x_2166_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22___redArg(v_snd_2148_, v___x_2164_, v___x_2165_);
v___x_2167_ = lean_array_push(v___x_2166_, v_msg_2155_);
v_pos2traces_2168_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23___redArg(v_snd_2148_, v___x_2164_, v___x_2167_);
if (v_isShared_2158_ == 0)
{
lean_ctor_set(v___x_2157_, 1, v_pos2traces_2168_);
lean_ctor_set(v___x_2157_, 0, v___x_2159_);
v___x_2170_ = v___x_2157_;
goto v_reusejp_2169_;
}
else
{
lean_object* v_reuseFailAlloc_2175_; 
v_reuseFailAlloc_2175_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2175_, 0, v___x_2159_);
lean_ctor_set(v_reuseFailAlloc_2175_, 1, v_pos2traces_2168_);
v___x_2170_ = v_reuseFailAlloc_2175_;
goto v_reusejp_2169_;
}
v_reusejp_2169_:
{
size_t v___x_2171_; size_t v___x_2172_; 
v___x_2171_ = ((size_t)1ULL);
v___x_2172_ = lean_usize_add(v_i_2141_, v___x_2171_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56___redArg(v___x_2138_, v_as_2139_, v_sz_2140_, v___x_2172_, v___x_2170_, v___y_2143_);
}
}
}
v___jp_2178_:
{
lean_object* v___x_2180_; 
v___x_2180_ = l_Lean_Syntax_getTailPos_x3f(v_ref_2177_, v___x_2138_);
lean_dec(v_ref_2177_);
if (!lean_is_scalar(v___x_2180_))
{
lean_object* v_val_2181_; 
v_val_2181_ = lean_ctor_get(v___x_2180_, 0);
lean_inc(v_val_2181_);
lean_dec_ref_known(v___x_2180_, 1);
v___y_2161_ = v___y_2179_;
v___y_2162_ = v_val_2181_;
goto v___jp_2160_;
}
else
{
lean_inc(v___y_2179_);
v___y_2161_ = v___y_2179_;
v___y_2162_ = v___y_2179_;
goto v___jp_2160_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46___boxed(lean_object* v___x_2188_, lean_object* v_as_2189_, lean_object* v_sz_2190_, lean_object* v_i_2191_, lean_object* v_b_2192_, lean_object* v___y_2193_, lean_object* v___y_2194_, lean_object* v___y_2195_){
_start:
{
uint8_t v___x_37020__boxed_2196_; size_t v_sz_boxed_2197_; size_t v_i_boxed_2198_; lean_object* v_res_2199_; 
v___x_37020__boxed_2196_ = lean_unbox(v___x_2188_);
v_sz_boxed_2197_ = lean_unbox_usize(v_sz_2190_);
lean_dec(v_sz_2190_);
v_i_boxed_2198_ = lean_unbox_usize(v_i_2191_);
lean_dec(v_i_2191_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46(v___x_37020__boxed_2196_, v_as_2189_, v_sz_boxed_2197_, v_i_boxed_2198_, v_b_2192_, v___y_2193_, v___y_2194_);
v_res_2199_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2199_, 0, _res.v0);
}
lean_dec(v___y_2194_);
lean_dec_ref(v___y_2193_);
lean_dec_ref(v_as_2189_);
return v_res_2199_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32(lean_object* v_init_2200_, uint8_t v___x_2201_, lean_object* v_n_2202_, lean_object* v_b_2203_, lean_object* v___y_2204_, lean_object* v___y_2205_){
_start:
{
if (lean_ptr_tag(v_n_2202_) == 0)
{
lean_object* v_cs_2207_; lean_object* v___x_2208_; lean_object* v___x_2209_; size_t v_sz_2210_; size_t v___x_2211_; lean_object* v___y_2212_; uint8_t v___y_2213_; 
v_cs_2207_ = lean_ctor_get(v_n_2202_, 0);
v___x_2208_ = lean_box(0);
v___x_2209_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2209_, 0, v___x_2208_);
lean_ctor_set(v___x_2209_, 1, v_b_2203_);
v_sz_2210_ = lean_array_size(v_cs_2207_);
v___x_2211_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__45(v_init_2200_, v___x_2201_, v_cs_2207_, v_sz_2210_, v___x_2211_, v___x_2209_, v___y_2204_, v___y_2205_);
v___y_2212_ = _res.v0;
v___y_2213_ = _res.v1;
}
if (v___y_2213_ == 0)
{
lean_object* v_fst_2214_; 
v_fst_2214_ = lean_ctor_get(v___y_2212_, 0);
if (!lean_is_scalar(v_fst_2214_))
{
lean_object* v_val_2218_; uint8_t v_tag_2219_; 
lean_inc_ref(v_fst_2214_);
lean_dec(v___y_2212_);
v_val_2218_ = lean_ctor_get(v_fst_2214_, 0);
lean_inc(v_val_2218_);
lean_dec_ref_known(v_fst_2214_, 1);
v_tag_2219_ = 0;
struct lean_results_1 _res = {v_val_2218_, v_tag_2219_};
return _res;
}
else
{
lean_object* v_snd_2215_; lean_object* v___x_2216_; uint8_t v_tag_2217_; 
v_snd_2215_ = lean_ctor_get(v___y_2212_, 1);
lean_inc(v_snd_2215_);
lean_dec(v___y_2212_);
v___x_2216_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2216_, 0, v_snd_2215_);
v_tag_2217_ = 0;
struct lean_results_1 _res = {v___x_2216_, v_tag_2217_};
return _res;
}
}
else
{
uint8_t v_tag_2220_; 
v_tag_2220_ = 1;
struct lean_results_1 _res = {v___y_2212_, v_tag_2220_};
return _res;
}
}
else
{
lean_object* v_vs_2221_; lean_object* v___x_2222_; lean_object* v___x_2223_; size_t v_sz_2224_; size_t v___x_2225_; lean_object* v___y_2226_; uint8_t v___y_2227_; 
v_vs_2221_ = lean_ctor_get(v_n_2202_, 0);
v___x_2222_ = lean_box(0);
v___x_2223_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2223_, 0, v___x_2222_);
lean_ctor_set(v___x_2223_, 1, v_b_2203_);
v_sz_2224_ = lean_array_size(v_vs_2221_);
v___x_2225_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46(v___x_2201_, v_vs_2221_, v_sz_2224_, v___x_2225_, v___x_2223_, v___y_2204_, v___y_2205_);
v___y_2226_ = _res.v0;
v___y_2227_ = _res.v1;
}
if (v___y_2227_ == 0)
{
lean_object* v_fst_2228_; 
v_fst_2228_ = lean_ctor_get(v___y_2226_, 0);
if (!lean_is_scalar(v_fst_2228_))
{
lean_object* v_val_2232_; uint8_t v_tag_2233_; 
lean_inc_ref(v_fst_2228_);
lean_dec(v___y_2226_);
v_val_2232_ = lean_ctor_get(v_fst_2228_, 0);
lean_inc(v_val_2232_);
lean_dec_ref_known(v_fst_2228_, 1);
v_tag_2233_ = 0;
struct lean_results_1 _res = {v_val_2232_, v_tag_2233_};
return _res;
}
else
{
lean_object* v_snd_2229_; lean_object* v___x_2230_; uint8_t v_tag_2231_; 
v_snd_2229_ = lean_ctor_get(v___y_2226_, 1);
lean_inc(v_snd_2229_);
lean_dec(v___y_2226_);
v___x_2230_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2230_, 0, v_snd_2229_);
v_tag_2231_ = 0;
struct lean_results_1 _res = {v___x_2230_, v_tag_2231_};
return _res;
}
}
else
{
uint8_t v_tag_2234_; 
v_tag_2234_ = 1;
struct lean_results_1 _res = {v___y_2226_, v_tag_2234_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__45(lean_object* v_init_2235_, uint8_t v___x_2236_, lean_object* v_as_2237_, size_t v_sz_2238_, size_t v_i_2239_, lean_object* v_b_2240_, lean_object* v___y_2241_, lean_object* v___y_2242_){
_start:
{
uint8_t v___x_2244_; 
v___x_2244_ = lean_usize_dec_lt(v_i_2239_, v_sz_2238_);
if (v___x_2244_ == 0)
{
uint8_t v_tag_2245_; 
v_tag_2245_ = 0;
struct lean_results_1 _res = {v_b_2240_, v_tag_2245_};
return _res;
}
else
{
lean_object* v_snd_2246_; lean_object* v___x_2248_; uint8_t v_isShared_2249_; uint8_t v_isSharedCheck_2268_; 
v_snd_2246_ = lean_ctor_get(v_b_2240_, 1);
v_isSharedCheck_2268_ = !lean_is_exclusive(v_b_2240_);
if (v_isSharedCheck_2268_ == 0)
{
lean_object* v_unused_2269_; 
v_unused_2269_ = lean_ctor_get(v_b_2240_, 0);
lean_dec(v_unused_2269_);
v___x_2248_ = v_b_2240_;
v_isShared_2249_ = v_isSharedCheck_2268_;
goto v_resetjp_2247_;
}
else
{
lean_inc(v_snd_2246_);
lean_dec(v_b_2240_);
v___x_2248_ = lean_box(0);
v_isShared_2249_ = v_isSharedCheck_2268_;
goto v_resetjp_2247_;
}
v_resetjp_2247_:
{
lean_object* v___x_2250_; lean_object* v_a_2251_; lean_object* v___y_2252_; uint8_t v___y_2253_; 
v___x_2250_ = lean_box(0);
v_a_2251_ = lean_array_uget_borrowed(v_as_2237_, v_i_2239_);
lean_inc(v_snd_2246_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32(v_init_2235_, v___x_2236_, v_a_2251_, v_snd_2246_, v___y_2241_, v___y_2242_);
v___y_2252_ = _res.v0;
v___y_2253_ = _res.v1;
}
if (v___y_2253_ == 0)
{
if (lean_obj_tag(v___y_2252_) == 0)
{
lean_object* v___x_2254_; lean_object* v___x_2256_; 
v___x_2254_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2254_, 0, v___y_2252_);
if (v_isShared_2249_ == 0)
{
lean_ctor_set(v___x_2248_, 0, v___x_2254_);
v___x_2256_ = v___x_2248_;
goto v_reusejp_2255_;
}
else
{
lean_object* v_reuseFailAlloc_2258_; 
v_reuseFailAlloc_2258_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2258_, 0, v___x_2254_);
lean_ctor_set(v_reuseFailAlloc_2258_, 1, v_snd_2246_);
v___x_2256_ = v_reuseFailAlloc_2258_;
goto v_reusejp_2255_;
}
v_reusejp_2255_:
{
uint8_t v_tag_2257_; 
v_tag_2257_ = 0;
struct lean_results_1 _res = {v___x_2256_, v_tag_2257_};
return _res;
}
}
else
{
lean_object* v_a_2259_; lean_object* v___x_2261_; 
lean_dec(v_snd_2246_);
v_a_2259_ = lean_ctor_get(v___y_2252_, 0);
lean_inc(v_a_2259_);
lean_dec_ref_known(v___y_2252_, 1);
if (v_isShared_2249_ == 0)
{
lean_ctor_set(v___x_2248_, 1, v_a_2259_);
lean_ctor_set(v___x_2248_, 0, v___x_2250_);
v___x_2261_ = v___x_2248_;
goto v_reusejp_2260_;
}
else
{
lean_object* v_reuseFailAlloc_2266_; 
v_reuseFailAlloc_2266_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2266_, 0, v___x_2250_);
lean_ctor_set(v_reuseFailAlloc_2266_, 1, v_a_2259_);
v___x_2261_ = v_reuseFailAlloc_2266_;
goto v_reusejp_2260_;
}
v_reusejp_2260_:
{
size_t v___x_2262_; size_t v___x_2263_; 
v___x_2262_ = ((size_t)1ULL);
v___x_2263_ = lean_usize_add(v_i_2239_, v___x_2262_);
v_i_2239_ = v___x_2263_;
v_b_2240_ = v___x_2261_;
goto _start;
}
}
}
else
{
uint8_t v_tag_2267_; 
lean_del_object(v___x_2248_);
lean_dec(v_snd_2246_);
v_tag_2267_ = 1;
struct lean_results_1 _res = {v___y_2252_, v_tag_2267_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__45___boxed(lean_object* v_init_2270_, lean_object* v___x_2271_, lean_object* v_as_2272_, lean_object* v_sz_2273_, lean_object* v_i_2274_, lean_object* v_b_2275_, lean_object* v___y_2276_, lean_object* v___y_2277_, lean_object* v___y_2278_){
_start:
{
uint8_t v___x_37120__boxed_2279_; size_t v_sz_boxed_2280_; size_t v_i_boxed_2281_; lean_object* v_res_2282_; 
v___x_37120__boxed_2279_ = lean_unbox(v___x_2271_);
v_sz_boxed_2280_ = lean_unbox_usize(v_sz_2273_);
lean_dec(v_sz_2273_);
v_i_boxed_2281_ = lean_unbox_usize(v_i_2274_);
lean_dec(v_i_2274_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__45(v_init_2270_, v___x_37120__boxed_2279_, v_as_2272_, v_sz_boxed_2280_, v_i_boxed_2281_, v_b_2275_, v___y_2276_, v___y_2277_);
v_res_2282_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2282_, 0, _res.v0);
}
lean_dec(v___y_2277_);
lean_dec_ref(v___y_2276_);
lean_dec_ref(v_as_2272_);
lean_dec_ref(v_init_2270_);
return v_res_2282_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32___boxed(lean_object* v_init_2283_, lean_object* v___x_2284_, lean_object* v_n_2285_, lean_object* v_b_2286_, lean_object* v___y_2287_, lean_object* v___y_2288_, lean_object* v___y_2289_){
_start:
{
uint8_t v___x_37140__boxed_2290_; lean_object* v_res_2291_; 
v___x_37140__boxed_2290_ = lean_unbox(v___x_2284_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32(v_init_2283_, v___x_37140__boxed_2290_, v_n_2285_, v_b_2286_, v___y_2287_, v___y_2288_);
v_res_2291_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2291_, 0, _res.v0);
}
lean_dec(v___y_2288_);
lean_dec_ref(v___y_2287_);
lean_dec_ref(v_n_2285_);
lean_dec_ref(v_init_2283_);
return v_res_2291_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33_spec__48___redArg(uint8_t v___x_2292_, lean_object* v_as_2293_, size_t v_sz_2294_, size_t v_i_2295_, lean_object* v_b_2296_, lean_object* v___y_2297_){
_start:
{
uint8_t v___x_2299_; 
v___x_2299_ = lean_usize_dec_lt(v_i_2295_, v_sz_2294_);
if (v___x_2299_ == 0)
{
uint8_t v_tag_2300_; 
v_tag_2300_ = 0;
struct lean_results_1 _res = {v_b_2296_, v_tag_2300_};
return _res;
}
else
{
lean_object* v_snd_2301_; lean_object* v___x_2303_; uint8_t v_isShared_2304_; uint8_t v_isSharedCheck_2339_; 
v_snd_2301_ = lean_ctor_get(v_b_2296_, 1);
v_isSharedCheck_2339_ = !lean_is_exclusive(v_b_2296_);
if (v_isSharedCheck_2339_ == 0)
{
lean_object* v_unused_2340_; 
v_unused_2340_ = lean_ctor_get(v_b_2296_, 0);
lean_dec(v_unused_2340_);
v___x_2303_ = v_b_2296_;
v_isShared_2304_ = v_isSharedCheck_2339_;
goto v_resetjp_2302_;
}
else
{
lean_inc(v_snd_2301_);
lean_dec(v_b_2296_);
v___x_2303_ = lean_box(0);
v_isShared_2304_ = v_isSharedCheck_2339_;
goto v_resetjp_2302_;
}
v_resetjp_2302_:
{
lean_object* v_ref_2305_; lean_object* v_a_2306_; lean_object* v_ref_2307_; lean_object* v_msg_2308_; lean_object* v___x_2310_; uint8_t v_isShared_2311_; uint8_t v_isSharedCheck_2338_; 
v_ref_2305_ = lean_ctor_get(v___y_2297_, 2);
v_a_2306_ = lean_array_uget(v_as_2293_, v_i_2295_);
v_ref_2307_ = lean_ctor_get(v_a_2306_, 0);
v_msg_2308_ = lean_ctor_get(v_a_2306_, 1);
v_isSharedCheck_2338_ = !lean_is_exclusive(v_a_2306_);
if (v_isSharedCheck_2338_ == 0)
{
v___x_2310_ = v_a_2306_;
v_isShared_2311_ = v_isSharedCheck_2338_;
goto v_resetjp_2309_;
}
else
{
lean_inc(v_msg_2308_);
lean_inc(v_ref_2307_);
lean_dec(v_a_2306_);
v___x_2310_ = lean_box(0);
v_isShared_2311_ = v_isSharedCheck_2338_;
goto v_resetjp_2309_;
}
v_resetjp_2309_:
{
lean_object* v___x_2312_; lean_object* v___y_2314_; lean_object* v___y_2315_; lean_object* v_ref_2330_; lean_object* v___y_2332_; lean_object* v___x_2335_; 
v___x_2312_ = lean_box(0);
v_ref_2330_ = l_Lean_replaceRef(v_ref_2307_, v_ref_2305_);
lean_dec(v_ref_2307_);
v___x_2335_ = l_Lean_Syntax_getPos_x3f(v_ref_2330_, v___x_2292_);
if (!lean_is_scalar(v___x_2335_))
{
lean_object* v_val_2337_; 
v_val_2337_ = lean_ctor_get(v___x_2335_, 0);
lean_inc(v_val_2337_);
lean_dec_ref_known(v___x_2335_, 1);
v___y_2332_ = v_val_2337_;
goto v___jp_2331_;
}
else
{
lean_object* v___x_2336_; 
v___x_2336_ = lean_unsigned_to_nat(0u);
v___y_2332_ = v___x_2336_;
goto v___jp_2331_;
}
v___jp_2313_:
{
lean_object* v___x_2317_; 
if (v_isShared_2304_ == 0)
{
lean_ctor_set(v___x_2303_, 1, v___y_2315_);
lean_ctor_set(v___x_2303_, 0, v___y_2314_);
v___x_2317_ = v___x_2303_;
goto v_reusejp_2316_;
}
else
{
lean_object* v_reuseFailAlloc_2329_; 
v_reuseFailAlloc_2329_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2329_, 0, v___y_2314_);
lean_ctor_set(v_reuseFailAlloc_2329_, 1, v___y_2315_);
v___x_2317_ = v_reuseFailAlloc_2329_;
goto v_reusejp_2316_;
}
v_reusejp_2316_:
{
lean_object* v___x_2318_; lean_object* v___x_2319_; lean_object* v___x_2320_; lean_object* v_pos2traces_2321_; lean_object* v___x_2323_; 
v___x_2318_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56___redArg___closed__0));
v___x_2319_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22___redArg(v_snd_2301_, v___x_2317_, v___x_2318_);
v___x_2320_ = lean_array_push(v___x_2319_, v_msg_2308_);
v_pos2traces_2321_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23___redArg(v_snd_2301_, v___x_2317_, v___x_2320_);
if (v_isShared_2311_ == 0)
{
lean_ctor_set(v___x_2310_, 1, v_pos2traces_2321_);
lean_ctor_set(v___x_2310_, 0, v___x_2312_);
v___x_2323_ = v___x_2310_;
goto v_reusejp_2322_;
}
else
{
lean_object* v_reuseFailAlloc_2328_; 
v_reuseFailAlloc_2328_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2328_, 0, v___x_2312_);
lean_ctor_set(v_reuseFailAlloc_2328_, 1, v_pos2traces_2321_);
v___x_2323_ = v_reuseFailAlloc_2328_;
goto v_reusejp_2322_;
}
v_reusejp_2322_:
{
size_t v___x_2324_; size_t v___x_2325_; 
v___x_2324_ = ((size_t)1ULL);
v___x_2325_ = lean_usize_add(v_i_2295_, v___x_2324_);
v_i_2295_ = v___x_2325_;
v_b_2296_ = v___x_2323_;
goto _start;
}
}
}
v___jp_2331_:
{
lean_object* v___x_2333_; 
v___x_2333_ = l_Lean_Syntax_getTailPos_x3f(v_ref_2330_, v___x_2292_);
lean_dec(v_ref_2330_);
if (!lean_is_scalar(v___x_2333_))
{
lean_object* v_val_2334_; 
v_val_2334_ = lean_ctor_get(v___x_2333_, 0);
lean_inc(v_val_2334_);
lean_dec_ref_known(v___x_2333_, 1);
v___y_2314_ = v___y_2332_;
v___y_2315_ = v_val_2334_;
goto v___jp_2313_;
}
else
{
lean_inc(v___y_2332_);
v___y_2314_ = v___y_2332_;
v___y_2315_ = v___y_2332_;
goto v___jp_2313_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33_spec__48___redArg___boxed(lean_object* v___x_2341_, lean_object* v_as_2342_, lean_object* v_sz_2343_, lean_object* v_i_2344_, lean_object* v_b_2345_, lean_object* v___y_2346_, lean_object* v___y_2347_){
_start:
{
uint8_t v___x_37242__boxed_2348_; size_t v_sz_boxed_2349_; size_t v_i_boxed_2350_; lean_object* v_res_2351_; 
v___x_37242__boxed_2348_ = lean_unbox(v___x_2341_);
v_sz_boxed_2349_ = lean_unbox_usize(v_sz_2343_);
lean_dec(v_sz_2343_);
v_i_boxed_2350_ = lean_unbox_usize(v_i_2344_);
lean_dec(v_i_2344_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33_spec__48___redArg(v___x_37242__boxed_2348_, v_as_2342_, v_sz_boxed_2349_, v_i_boxed_2350_, v_b_2345_, v___y_2346_);
v_res_2351_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2351_, 0, _res.v0);
}
lean_dec_ref(v___y_2346_);
lean_dec_ref(v_as_2342_);
return v_res_2351_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33(uint8_t v___x_2352_, lean_object* v_as_2353_, size_t v_sz_2354_, size_t v_i_2355_, lean_object* v_b_2356_, lean_object* v___y_2357_, lean_object* v___y_2358_){
_start:
{
uint8_t v___x_2360_; 
v___x_2360_ = lean_usize_dec_lt(v_i_2355_, v_sz_2354_);
if (v___x_2360_ == 0)
{
uint8_t v_tag_2361_; 
v_tag_2361_ = 0;
struct lean_results_1 _res = {v_b_2356_, v_tag_2361_};
return _res;
}
else
{
lean_object* v_snd_2362_; lean_object* v___x_2364_; uint8_t v_isShared_2365_; uint8_t v_isSharedCheck_2400_; 
v_snd_2362_ = lean_ctor_get(v_b_2356_, 1);
v_isSharedCheck_2400_ = !lean_is_exclusive(v_b_2356_);
if (v_isSharedCheck_2400_ == 0)
{
lean_object* v_unused_2401_; 
v_unused_2401_ = lean_ctor_get(v_b_2356_, 0);
lean_dec(v_unused_2401_);
v___x_2364_ = v_b_2356_;
v_isShared_2365_ = v_isSharedCheck_2400_;
goto v_resetjp_2363_;
}
else
{
lean_inc(v_snd_2362_);
lean_dec(v_b_2356_);
v___x_2364_ = lean_box(0);
v_isShared_2365_ = v_isSharedCheck_2400_;
goto v_resetjp_2363_;
}
v_resetjp_2363_:
{
lean_object* v_ref_2366_; lean_object* v_a_2367_; lean_object* v_ref_2368_; lean_object* v_msg_2369_; lean_object* v___x_2371_; uint8_t v_isShared_2372_; uint8_t v_isSharedCheck_2399_; 
v_ref_2366_ = lean_ctor_get(v___y_2357_, 2);
v_a_2367_ = lean_array_uget(v_as_2353_, v_i_2355_);
v_ref_2368_ = lean_ctor_get(v_a_2367_, 0);
v_msg_2369_ = lean_ctor_get(v_a_2367_, 1);
v_isSharedCheck_2399_ = !lean_is_exclusive(v_a_2367_);
if (v_isSharedCheck_2399_ == 0)
{
v___x_2371_ = v_a_2367_;
v_isShared_2372_ = v_isSharedCheck_2399_;
goto v_resetjp_2370_;
}
else
{
lean_inc(v_msg_2369_);
lean_inc(v_ref_2368_);
lean_dec(v_a_2367_);
v___x_2371_ = lean_box(0);
v_isShared_2372_ = v_isSharedCheck_2399_;
goto v_resetjp_2370_;
}
v_resetjp_2370_:
{
lean_object* v___x_2373_; lean_object* v___y_2375_; lean_object* v___y_2376_; lean_object* v_ref_2391_; lean_object* v___y_2393_; lean_object* v___x_2396_; 
v___x_2373_ = lean_box(0);
v_ref_2391_ = l_Lean_replaceRef(v_ref_2368_, v_ref_2366_);
lean_dec(v_ref_2368_);
v___x_2396_ = l_Lean_Syntax_getPos_x3f(v_ref_2391_, v___x_2352_);
if (!lean_is_scalar(v___x_2396_))
{
lean_object* v_val_2398_; 
v_val_2398_ = lean_ctor_get(v___x_2396_, 0);
lean_inc(v_val_2398_);
lean_dec_ref_known(v___x_2396_, 1);
v___y_2393_ = v_val_2398_;
goto v___jp_2392_;
}
else
{
lean_object* v___x_2397_; 
v___x_2397_ = lean_unsigned_to_nat(0u);
v___y_2393_ = v___x_2397_;
goto v___jp_2392_;
}
v___jp_2374_:
{
lean_object* v___x_2378_; 
if (v_isShared_2365_ == 0)
{
lean_ctor_set(v___x_2364_, 1, v___y_2376_);
lean_ctor_set(v___x_2364_, 0, v___y_2375_);
v___x_2378_ = v___x_2364_;
goto v_reusejp_2377_;
}
else
{
lean_object* v_reuseFailAlloc_2390_; 
v_reuseFailAlloc_2390_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2390_, 0, v___y_2375_);
lean_ctor_set(v_reuseFailAlloc_2390_, 1, v___y_2376_);
v___x_2378_ = v_reuseFailAlloc_2390_;
goto v_reusejp_2377_;
}
v_reusejp_2377_:
{
lean_object* v___x_2379_; lean_object* v___x_2380_; lean_object* v___x_2381_; lean_object* v_pos2traces_2382_; lean_object* v___x_2384_; 
v___x_2379_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56___redArg___closed__0));
v___x_2380_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22___redArg(v_snd_2362_, v___x_2378_, v___x_2379_);
v___x_2381_ = lean_array_push(v___x_2380_, v_msg_2369_);
v_pos2traces_2382_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23___redArg(v_snd_2362_, v___x_2378_, v___x_2381_);
if (v_isShared_2372_ == 0)
{
lean_ctor_set(v___x_2371_, 1, v_pos2traces_2382_);
lean_ctor_set(v___x_2371_, 0, v___x_2373_);
v___x_2384_ = v___x_2371_;
goto v_reusejp_2383_;
}
else
{
lean_object* v_reuseFailAlloc_2389_; 
v_reuseFailAlloc_2389_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2389_, 0, v___x_2373_);
lean_ctor_set(v_reuseFailAlloc_2389_, 1, v_pos2traces_2382_);
v___x_2384_ = v_reuseFailAlloc_2389_;
goto v_reusejp_2383_;
}
v_reusejp_2383_:
{
size_t v___x_2385_; size_t v___x_2386_; 
v___x_2385_ = ((size_t)1ULL);
v___x_2386_ = lean_usize_add(v_i_2355_, v___x_2385_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33_spec__48___redArg(v___x_2352_, v_as_2353_, v_sz_2354_, v___x_2386_, v___x_2384_, v___y_2357_);
}
}
}
v___jp_2392_:
{
lean_object* v___x_2394_; 
v___x_2394_ = l_Lean_Syntax_getTailPos_x3f(v_ref_2391_, v___x_2352_);
lean_dec(v_ref_2391_);
if (!lean_is_scalar(v___x_2394_))
{
lean_object* v_val_2395_; 
v_val_2395_ = lean_ctor_get(v___x_2394_, 0);
lean_inc(v_val_2395_);
lean_dec_ref_known(v___x_2394_, 1);
v___y_2375_ = v___y_2393_;
v___y_2376_ = v_val_2395_;
goto v___jp_2374_;
}
else
{
lean_inc(v___y_2393_);
v___y_2375_ = v___y_2393_;
v___y_2376_ = v___y_2393_;
goto v___jp_2374_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33___boxed(lean_object* v___x_2402_, lean_object* v_as_2403_, lean_object* v_sz_2404_, lean_object* v_i_2405_, lean_object* v_b_2406_, lean_object* v___y_2407_, lean_object* v___y_2408_, lean_object* v___y_2409_){
_start:
{
uint8_t v___x_37327__boxed_2410_; size_t v_sz_boxed_2411_; size_t v_i_boxed_2412_; lean_object* v_res_2413_; 
v___x_37327__boxed_2410_ = lean_unbox(v___x_2402_);
v_sz_boxed_2411_ = lean_unbox_usize(v_sz_2404_);
lean_dec(v_sz_2404_);
v_i_boxed_2412_ = lean_unbox_usize(v_i_2405_);
lean_dec(v_i_2405_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33(v___x_37327__boxed_2410_, v_as_2403_, v_sz_boxed_2411_, v_i_boxed_2412_, v_b_2406_, v___y_2407_, v___y_2408_);
v_res_2413_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2413_, 0, _res.v0);
}
lean_dec(v___y_2408_);
lean_dec_ref(v___y_2407_);
lean_dec_ref(v_as_2403_);
return v_res_2413_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24(uint8_t v___x_2414_, lean_object* v_t_2415_, lean_object* v_init_2416_, lean_object* v___y_2417_, lean_object* v___y_2418_){
_start:
{
lean_object* v_root_2420_; lean_object* v_tail_2421_; lean_object* v___y_2422_; uint8_t v___y_2423_; 
v_root_2420_ = lean_ctor_get(v_t_2415_, 0);
v_tail_2421_ = lean_ctor_get(v_t_2415_, 1);
lean_inc_ref(v_init_2416_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32(v_init_2416_, v___x_2414_, v_root_2420_, v_init_2416_, v___y_2417_, v___y_2418_);
v___y_2422_ = _res.v0;
v___y_2423_ = _res.v1;
}
lean_dec_ref(v_init_2416_);
if (v___y_2423_ == 0)
{
if (lean_obj_tag(v___y_2422_) == 0)
{
lean_object* v_a_2424_; uint8_t v_tag_2425_; 
v_a_2424_ = lean_ctor_get(v___y_2422_, 0);
lean_inc(v_a_2424_);
lean_dec_ref_known(v___y_2422_, 1);
v_tag_2425_ = 0;
struct lean_results_1 _res = {v_a_2424_, v_tag_2425_};
return _res;
}
else
{
lean_object* v_a_2426_; lean_object* v___x_2427_; lean_object* v___x_2428_; size_t v_sz_2429_; size_t v___x_2430_; lean_object* v___y_2431_; uint8_t v___y_2432_; 
v_a_2426_ = lean_ctor_get(v___y_2422_, 0);
lean_inc(v_a_2426_);
lean_dec_ref_known(v___y_2422_, 1);
v___x_2427_ = lean_box(0);
v___x_2428_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2428_, 0, v___x_2427_);
lean_ctor_set(v___x_2428_, 1, v_a_2426_);
v_sz_2429_ = lean_array_size(v_tail_2421_);
v___x_2430_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33(v___x_2414_, v_tail_2421_, v_sz_2429_, v___x_2430_, v___x_2428_, v___y_2417_, v___y_2418_);
v___y_2431_ = _res.v0;
v___y_2432_ = _res.v1;
}
if (v___y_2432_ == 0)
{
lean_object* v_fst_2433_; 
v_fst_2433_ = lean_ctor_get(v___y_2431_, 0);
if (!lean_is_scalar(v_fst_2433_))
{
lean_object* v_val_2436_; uint8_t v_tag_2437_; 
lean_inc_ref(v_fst_2433_);
lean_dec(v___y_2431_);
v_val_2436_ = lean_ctor_get(v_fst_2433_, 0);
lean_inc(v_val_2436_);
lean_dec_ref_known(v_fst_2433_, 1);
v_tag_2437_ = 0;
struct lean_results_1 _res = {v_val_2436_, v_tag_2437_};
return _res;
}
else
{
lean_object* v_snd_2434_; uint8_t v_tag_2435_; 
v_snd_2434_ = lean_ctor_get(v___y_2431_, 1);
lean_inc(v_snd_2434_);
lean_dec(v___y_2431_);
v_tag_2435_ = 0;
struct lean_results_1 _res = {v_snd_2434_, v_tag_2435_};
return _res;
}
}
else
{
uint8_t v_tag_2438_; 
v_tag_2438_ = 1;
struct lean_results_1 _res = {v___y_2431_, v_tag_2438_};
return _res;
}
}
}
else
{
uint8_t v_tag_2439_; 
v_tag_2439_ = 1;
struct lean_results_1 _res = {v___y_2422_, v_tag_2439_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24___boxed(lean_object* v___x_2440_, lean_object* v_t_2441_, lean_object* v_init_2442_, lean_object* v___y_2443_, lean_object* v___y_2444_, lean_object* v___y_2445_){
_start:
{
uint8_t v___x_37419__boxed_2446_; lean_object* v_res_2447_; 
v___x_37419__boxed_2446_ = lean_unbox(v___x_2440_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24(v___x_37419__boxed_2446_, v_t_2441_, v_init_2442_, v___y_2443_, v___y_2444_);
v_res_2447_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2447_, 0, _res.v0);
}
lean_dec(v___y_2444_);
lean_dec_ref(v___y_2443_);
lean_dec_ref(v_t_2441_);
return v_res_2447_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__0(void){
_start:
{
lean_object* v___x_2448_; lean_object* v___x_2449_; lean_object* v___x_2450_; 
v___x_2448_ = lean_unsigned_to_nat(32u);
v___x_2449_ = lean_mk_empty_array_with_capacity(v___x_2448_);
v___x_2450_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2450_, 0, v___x_2449_);
return v___x_2450_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__1(void){
_start:
{
size_t v___x_2451_; lean_object* v___x_2452_; lean_object* v___x_2453_; lean_object* v___x_2454_; lean_object* v___x_2455_; lean_object* v___x_2456_; 
v___x_2451_ = ((size_t)5ULL);
v___x_2452_ = lean_unsigned_to_nat(0u);
v___x_2453_ = lean_unsigned_to_nat(32u);
v___x_2454_ = lean_mk_empty_array_with_capacity(v___x_2453_);
v___x_2455_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__0);
v___x_2456_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2456_, 0, v___x_2455_);
lean_ctor_set(v___x_2456_, 1, v___x_2454_);
lean_ctor_set(v___x_2456_, 2, v___x_2452_);
lean_ctor_set(v___x_2456_, 3, v___x_2452_);
lean_ctor_set_usize(v___x_2456_, 4, v___x_2451_);
return v___x_2456_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg(lean_object* v___y_2457_){
_start:
{
lean_object* v___x_2459_; lean_object* v_traceState_2460_; lean_object* v_traces_2461_; lean_object* v___x_2462_; lean_object* v_traceState_2463_; lean_object* v_env_2464_; lean_object* v_nextMacroScope_2465_; lean_object* v_ngen_2466_; lean_object* v_auxDeclNGen_2467_; lean_object* v_cache_2468_; lean_object* v_recordedDeps_2469_; lean_object* v_messages_2470_; lean_object* v_infoState_2471_; lean_object* v_snapshotTasks_2472_; lean_object* v___x_2474_; uint8_t v_isShared_2475_; uint8_t v_isSharedCheck_2491_; 
v___x_2459_ = lean_st_ref_get(v___y_2457_);
v_traceState_2460_ = lean_ctor_get(v___x_2459_, 4);
lean_inc_ref(v_traceState_2460_);
lean_dec(v___x_2459_);
v_traces_2461_ = lean_ctor_get(v_traceState_2460_, 0);
lean_inc_ref(v_traces_2461_);
lean_dec_ref(v_traceState_2460_);
v___x_2462_ = lean_st_ref_take(v___y_2457_);
v_traceState_2463_ = lean_ctor_get(v___x_2462_, 4);
v_env_2464_ = lean_ctor_get(v___x_2462_, 0);
v_nextMacroScope_2465_ = lean_ctor_get(v___x_2462_, 1);
v_ngen_2466_ = lean_ctor_get(v___x_2462_, 2);
v_auxDeclNGen_2467_ = lean_ctor_get(v___x_2462_, 3);
v_cache_2468_ = lean_ctor_get(v___x_2462_, 5);
v_recordedDeps_2469_ = lean_ctor_get(v___x_2462_, 6);
v_messages_2470_ = lean_ctor_get(v___x_2462_, 7);
v_infoState_2471_ = lean_ctor_get(v___x_2462_, 8);
v_snapshotTasks_2472_ = lean_ctor_get(v___x_2462_, 9);
v_isSharedCheck_2491_ = !lean_is_exclusive(v___x_2462_);
if (v_isSharedCheck_2491_ == 0)
{
v___x_2474_ = v___x_2462_;
v_isShared_2475_ = v_isSharedCheck_2491_;
goto v_resetjp_2473_;
}
else
{
lean_inc(v_snapshotTasks_2472_);
lean_inc(v_infoState_2471_);
lean_inc(v_messages_2470_);
lean_inc(v_recordedDeps_2469_);
lean_inc(v_cache_2468_);
lean_inc(v_traceState_2463_);
lean_inc(v_auxDeclNGen_2467_);
lean_inc(v_ngen_2466_);
lean_inc(v_nextMacroScope_2465_);
lean_inc(v_env_2464_);
lean_dec(v___x_2462_);
v___x_2474_ = lean_box(0);
v_isShared_2475_ = v_isSharedCheck_2491_;
goto v_resetjp_2473_;
}
v_resetjp_2473_:
{
uint64_t v_tid_2476_; lean_object* v___x_2478_; uint8_t v_isShared_2479_; uint8_t v_isSharedCheck_2489_; 
v_tid_2476_ = lean_ctor_get_uint64(v_traceState_2463_, sizeof(void*)*1);
v_isSharedCheck_2489_ = !lean_is_exclusive(v_traceState_2463_);
if (v_isSharedCheck_2489_ == 0)
{
lean_object* v_unused_2490_; 
v_unused_2490_ = lean_ctor_get(v_traceState_2463_, 0);
lean_dec(v_unused_2490_);
v___x_2478_ = v_traceState_2463_;
v_isShared_2479_ = v_isSharedCheck_2489_;
goto v_resetjp_2477_;
}
else
{
lean_dec(v_traceState_2463_);
v___x_2478_ = lean_box(0);
v_isShared_2479_ = v_isSharedCheck_2489_;
goto v_resetjp_2477_;
}
v_resetjp_2477_:
{
lean_object* v___x_2480_; lean_object* v___x_2482_; 
v___x_2480_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__1);
if (v_isShared_2479_ == 0)
{
lean_ctor_set(v___x_2478_, 0, v___x_2480_);
v___x_2482_ = v___x_2478_;
goto v_reusejp_2481_;
}
else
{
lean_object* v_reuseFailAlloc_2488_; 
v_reuseFailAlloc_2488_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2488_, 0, v___x_2480_);
lean_ctor_set_uint64(v_reuseFailAlloc_2488_, sizeof(void*)*1, v_tid_2476_);
v___x_2482_ = v_reuseFailAlloc_2488_;
goto v_reusejp_2481_;
}
v_reusejp_2481_:
{
lean_object* v___x_2484_; 
if (v_isShared_2475_ == 0)
{
lean_ctor_set(v___x_2474_, 4, v___x_2482_);
v___x_2484_ = v___x_2474_;
goto v_reusejp_2483_;
}
else
{
lean_object* v_reuseFailAlloc_2487_; 
v_reuseFailAlloc_2487_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2487_, 0, v_env_2464_);
lean_ctor_set(v_reuseFailAlloc_2487_, 1, v_nextMacroScope_2465_);
lean_ctor_set(v_reuseFailAlloc_2487_, 2, v_ngen_2466_);
lean_ctor_set(v_reuseFailAlloc_2487_, 3, v_auxDeclNGen_2467_);
lean_ctor_set(v_reuseFailAlloc_2487_, 4, v___x_2482_);
lean_ctor_set(v_reuseFailAlloc_2487_, 5, v_cache_2468_);
lean_ctor_set(v_reuseFailAlloc_2487_, 6, v_recordedDeps_2469_);
lean_ctor_set(v_reuseFailAlloc_2487_, 7, v_messages_2470_);
lean_ctor_set(v_reuseFailAlloc_2487_, 8, v_infoState_2471_);
lean_ctor_set(v_reuseFailAlloc_2487_, 9, v_snapshotTasks_2472_);
v___x_2484_ = v_reuseFailAlloc_2487_;
goto v_reusejp_2483_;
}
v_reusejp_2483_:
{
lean_object* v___x_2485_; uint8_t v_tag_2486_; 
v___x_2485_ = lean_st_ref_put(v___y_2457_, v___x_2484_);
v_tag_2486_ = 0;
struct lean_results_1 _res = {v_traces_2461_, v_tag_2486_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___boxed(lean_object* v___y_2492_, lean_object* v___y_2493_){
_start:
{
lean_object* v_res_2494_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg(v___y_2492_);
v_res_2494_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2494_, 0, _res.v0);
}
lean_dec(v___y_2492_);
return v_res_2494_;
}
}
LEAN_EXPORT uint8_t l_Lean_addTraceAsMessages___at___00main_spec__11___lam__0(lean_object* v_x_2495_, lean_object* v_x_2496_){
_start:
{
lean_object* v_fst_2497_; lean_object* v_fst_2498_; lean_object* v_fst_2499_; lean_object* v_fst_2500_; uint8_t v___x_2501_; 
v_fst_2497_ = lean_ctor_get(v_x_2495_, 0);
v_fst_2498_ = lean_ctor_get(v_x_2496_, 0);
v_fst_2499_ = lean_ctor_get(v_fst_2497_, 0);
v_fst_2500_ = lean_ctor_get(v_fst_2498_, 0);
v___x_2501_ = lean_nat_dec_lt(v_fst_2499_, v_fst_2500_);
return v___x_2501_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___at___00main_spec__11___lam__0___boxed(lean_object* v_x_2502_, lean_object* v_x_2503_){
_start:
{
uint8_t v_res_2504_; lean_object* v_r_2505_; 
v_res_2504_ = l_Lean_addTraceAsMessages___at___00main_spec__11___lam__0(v_x_2502_, v_x_2503_);
lean_dec_ref(v_x_2503_);
lean_dec_ref(v_x_2502_);
v_r_2505_ = lean_box(v_res_2504_);
return v_r_2505_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__27(lean_object* v_x_2506_, lean_object* v_x_2507_){
_start:
{
if (!lean_is_scalar(v_x_2507_))
{
lean_object* v_key_2508_; lean_object* v_value_2509_; lean_object* v_tail_2510_; lean_object* v___x_2511_; lean_object* v___x_2512_; 
v_key_2508_ = lean_ctor_get(v_x_2507_, 0);
v_value_2509_ = lean_ctor_get(v_x_2507_, 1);
v_tail_2510_ = lean_ctor_get(v_x_2507_, 2);
lean_inc(v_value_2509_);
lean_inc(v_key_2508_);
v___x_2511_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2511_, 0, v_key_2508_);
lean_ctor_set(v___x_2511_, 1, v_value_2509_);
v___x_2512_ = lean_array_push(v_x_2506_, v___x_2511_);
v_x_2506_ = v___x_2512_;
v_x_2507_ = v_tail_2510_;
goto _start;
}
else
{
return v_x_2506_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__27___boxed(lean_object* v_x_2514_, lean_object* v_x_2515_){
_start:
{
lean_object* v_res_2516_; 
v_res_2516_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__27(v_x_2514_, v_x_2515_);
lean_dec(v_x_2515_);
return v_res_2516_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__28(lean_object* v_as_2517_, size_t v_i_2518_, size_t v_stop_2519_, lean_object* v_b_2520_){
_start:
{
uint8_t v___x_2521_; 
v___x_2521_ = lean_usize_dec_eq(v_i_2518_, v_stop_2519_);
if (v___x_2521_ == 0)
{
lean_object* v___x_2522_; lean_object* v___x_2523_; size_t v___x_2524_; size_t v___x_2525_; 
v___x_2522_ = lean_array_uget_borrowed(v_as_2517_, v_i_2518_);
v___x_2523_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__27(v_b_2520_, v___x_2522_);
v___x_2524_ = ((size_t)1ULL);
v___x_2525_ = lean_usize_add(v_i_2518_, v___x_2524_);
v_i_2518_ = v___x_2525_;
v_b_2520_ = v___x_2523_;
goto _start;
}
else
{
return v_b_2520_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__28___boxed(lean_object* v_as_2527_, lean_object* v_i_2528_, lean_object* v_stop_2529_, lean_object* v_b_2530_){
_start:
{
size_t v_i_boxed_2531_; size_t v_stop_boxed_2532_; lean_object* v_res_2533_; 
v_i_boxed_2531_ = lean_unbox_usize(v_i_2528_);
lean_dec(v_i_2528_);
v_stop_boxed_2532_ = lean_unbox_usize(v_stop_2529_);
lean_dec(v_stop_2529_);
v_res_2533_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__28(v_as_2527_, v_i_boxed_2531_, v_stop_boxed_2532_, v_b_2530_);
lean_dec_ref(v_as_2527_);
return v_res_2533_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get_x3f___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__19(lean_object* v_opts_2534_, lean_object* v_opt_2535_){
_start:
{
lean_object* v_name_2536_; lean_object* v_map_2537_; lean_object* v___x_2538_; 
v_name_2536_ = lean_ctor_get(v_opt_2535_, 0);
v_map_2537_ = lean_ctor_get(v_opts_2534_, 0);
v___x_2538_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_2537_, v_name_2536_);
if (!lean_is_scalar(v___x_2538_))
{
lean_object* v_val_2540_; lean_object* v___x_2542_; uint8_t v_isShared_2543_; uint8_t v_isSharedCheck_2549_; 
v_val_2540_ = lean_ctor_get(v___x_2538_, 0);
v_isSharedCheck_2549_ = !lean_is_exclusive(v___x_2538_);
if (v_isSharedCheck_2549_ == 0)
{
v___x_2542_ = v___x_2538_;
v_isShared_2543_ = v_isSharedCheck_2549_;
goto v_resetjp_2541_;
}
else
{
lean_inc(v_val_2540_);
lean_dec(v___x_2538_);
v___x_2542_ = lean_box(0);
v_isShared_2543_ = v_isSharedCheck_2549_;
goto v_resetjp_2541_;
}
v_resetjp_2541_:
{
if (lean_obj_tag(v_val_2540_) == 0)
{
lean_object* v_v_2544_; lean_object* v___x_2546_; 
v_v_2544_ = lean_ctor_get(v_val_2540_, 0);
lean_inc_ref(v_v_2544_);
lean_dec_ref_known(v_val_2540_, 1);
if (v_isShared_2543_ == 0)
{
lean_ctor_set(v___x_2542_, 0, v_v_2544_);
v___x_2546_ = v___x_2542_;
goto v_reusejp_2545_;
}
else
{
lean_object* v_reuseFailAlloc_2547_; 
v_reuseFailAlloc_2547_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2547_, 0, v_v_2544_);
v___x_2546_ = v_reuseFailAlloc_2547_;
goto v_reusejp_2545_;
}
v_reusejp_2545_:
{
return v___x_2546_;
}
}
else
{
lean_object* v___x_2548_; 
lean_del_object(v___x_2542_);
lean_dec(v_val_2540_);
v___x_2548_ = lean_box(0);
return v___x_2548_;
}
}
}
else
{
lean_object* v___x_2539_; 
v___x_2539_ = lean_box(0);
return v___x_2539_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get_x3f___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__19___boxed(lean_object* v_opts_2550_, lean_object* v_opt_2551_){
_start:
{
lean_object* v_res_2552_; 
v_res_2552_ = l_Lean_Option_get_x3f___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__19(v_opts_2550_, v_opt_2551_);
lean_dec_ref(v_opt_2551_);
lean_dec_ref(v_opts_2550_);
return v_res_2552_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26___redArg(lean_object* v_as_2553_, size_t v_lo_2554_, size_t v_hi_2555_, size_t v_i_2556_, size_t v_k_2557_){
_start:
{
uint8_t v___x_2558_; 
v___x_2558_ = lean_usize_dec_lt(v_k_2557_, v_hi_2555_);
if (v___x_2558_ == 0)
{
uint8_t v___x_2559_; 
v___x_2559_ = lean_usize_dec_eq(v_lo_2554_, v_hi_2555_);
if (v___x_2559_ == 0)
{
lean_object* v_as_2560_; uint8_t v___x_2561_; 
v_as_2560_ = lean_array_uswap(v_as_2553_, v_i_2556_, v_hi_2555_);
v___x_2561_ = lean_usize_dec_le(v_hi_2555_, v_i_2556_);
if (v___x_2561_ == 0)
{
lean_object* v___x_2562_; size_t v___x_2563_; size_t v___x_2564_; 
v___x_2562_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26___redArg(v_as_2560_, v_lo_2554_, v_i_2556_, v_lo_2554_, v_lo_2554_);
v___x_2563_ = ((size_t)1ULL);
v___x_2564_ = lean_usize_add(v_i_2556_, v___x_2563_);
v_as_2553_ = v___x_2562_;
v_lo_2554_ = v___x_2564_;
v_i_2556_ = v___x_2564_;
v_k_2557_ = v___x_2564_;
goto _start;
}
else
{
return v_as_2560_;
}
}
else
{
return v_as_2553_;
}
}
else
{
lean_object* v___y_2567_; uint8_t v___x_2579_; 
v___x_2579_ = lean_usize_dec_eq(v_k_2557_, v_lo_2554_);
if (v___x_2579_ == 0)
{
v___y_2567_ = v_as_2553_;
goto v___jp_2566_;
}
else
{
size_t v___x_2580_; size_t v___x_2581_; size_t v___x_2582_; size_t v_mid_2583_; lean_object* v___y_2585_; lean_object* v___y_2591_; lean_object* v___x_2596_; lean_object* v___x_2597_; uint8_t v___x_2598_; 
v___x_2580_ = lean_usize_sub(v_hi_2555_, v_lo_2554_);
v___x_2581_ = ((size_t)1ULL);
v___x_2582_ = lean_usize_shift_right(v___x_2580_, v___x_2581_);
v_mid_2583_ = lean_usize_add(v_lo_2554_, v___x_2582_);
v___x_2596_ = lean_array_uget_borrowed(v_as_2553_, v_mid_2583_);
v___x_2597_ = lean_array_uget_borrowed(v_as_2553_, v_lo_2554_);
v___x_2598_ = l_Lean_addTraceAsMessages___at___00main_spec__11___lam__0(v___x_2596_, v___x_2597_);
if (v___x_2598_ == 0)
{
v___y_2591_ = v_as_2553_;
goto v___jp_2590_;
}
else
{
lean_object* v___x_2599_; 
v___x_2599_ = lean_array_uswap(v_as_2553_, v_lo_2554_, v_mid_2583_);
v___y_2591_ = v___x_2599_;
goto v___jp_2590_;
}
v___jp_2584_:
{
lean_object* v___x_2586_; lean_object* v___x_2587_; uint8_t v___x_2588_; 
v___x_2586_ = lean_array_uget_borrowed(v___y_2585_, v_mid_2583_);
v___x_2587_ = lean_array_uget_borrowed(v___y_2585_, v_hi_2555_);
v___x_2588_ = l_Lean_addTraceAsMessages___at___00main_spec__11___lam__0(v___x_2586_, v___x_2587_);
if (v___x_2588_ == 0)
{
v___y_2567_ = v___y_2585_;
goto v___jp_2566_;
}
else
{
lean_object* v___x_2589_; 
v___x_2589_ = lean_array_uswap(v___y_2585_, v_mid_2583_, v_hi_2555_);
v___y_2567_ = v___x_2589_;
goto v___jp_2566_;
}
}
v___jp_2590_:
{
lean_object* v___x_2592_; lean_object* v___x_2593_; uint8_t v___x_2594_; 
v___x_2592_ = lean_array_uget_borrowed(v___y_2591_, v_hi_2555_);
v___x_2593_ = lean_array_uget_borrowed(v___y_2591_, v_lo_2554_);
v___x_2594_ = l_Lean_addTraceAsMessages___at___00main_spec__11___lam__0(v___x_2592_, v___x_2593_);
if (v___x_2594_ == 0)
{
v___y_2585_ = v___y_2591_;
goto v___jp_2584_;
}
else
{
lean_object* v___x_2595_; 
v___x_2595_ = lean_array_uswap(v___y_2591_, v_lo_2554_, v_hi_2555_);
v___y_2585_ = v___x_2595_;
goto v___jp_2584_;
}
}
}
v___jp_2566_:
{
lean_object* v___x_2568_; lean_object* v___x_2569_; uint8_t v___x_2570_; 
v___x_2568_ = lean_array_uget_borrowed(v___y_2567_, v_k_2557_);
v___x_2569_ = lean_array_uget_borrowed(v___y_2567_, v_hi_2555_);
v___x_2570_ = l_Lean_addTraceAsMessages___at___00main_spec__11___lam__0(v___x_2568_, v___x_2569_);
if (v___x_2570_ == 0)
{
size_t v___x_2571_; size_t v___x_2572_; 
v___x_2571_ = ((size_t)1ULL);
v___x_2572_ = lean_usize_add(v_k_2557_, v___x_2571_);
v_as_2553_ = v___y_2567_;
v_k_2557_ = v___x_2572_;
goto _start;
}
else
{
lean_object* v___x_2574_; size_t v___x_2575_; size_t v___x_2576_; size_t v___x_2577_; 
v___x_2574_ = lean_array_uswap(v___y_2567_, v_i_2556_, v_k_2557_);
v___x_2575_ = ((size_t)1ULL);
v___x_2576_ = lean_usize_add(v_i_2556_, v___x_2575_);
v___x_2577_ = lean_usize_add(v_k_2557_, v___x_2575_);
v_as_2553_ = v___x_2574_;
v_i_2556_ = v___x_2576_;
v_k_2557_ = v___x_2577_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26___redArg___boxed(lean_object* v_as_2600_, lean_object* v_lo_2601_, lean_object* v_hi_2602_, lean_object* v_i_2603_, lean_object* v_k_2604_){
_start:
{
size_t v_lo_boxed_2605_; size_t v_hi_boxed_2606_; size_t v_i_boxed_2607_; size_t v_k_boxed_2608_; lean_object* v_res_2609_; 
v_lo_boxed_2605_ = lean_unbox_usize(v_lo_2601_);
lean_dec(v_lo_2601_);
v_hi_boxed_2606_ = lean_unbox_usize(v_hi_2602_);
lean_dec(v_hi_2602_);
v_i_boxed_2607_ = lean_unbox_usize(v_i_2603_);
lean_dec(v_i_2603_);
v_k_boxed_2608_ = lean_unbox_usize(v_k_2604_);
lean_dec(v_k_2604_);
v_res_2609_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26___redArg(v_as_2600_, v_lo_boxed_2605_, v_hi_boxed_2606_, v_i_boxed_2607_, v_k_boxed_2608_);
return v_res_2609_;
}
}
static lean_object* _init_l_Lean_addTraceAsMessages___at___00main_spec__11___closed__1(void){
_start:
{
lean_object* v___x_2611_; lean_object* v___x_2612_; lean_object* v___x_2613_; 
v___x_2611_ = lean_box(0);
v___x_2612_ = lean_unsigned_to_nat(16u);
v___x_2613_ = lean_mk_array(v___x_2612_, v___x_2611_);
return v___x_2613_;
}
}
static lean_object* _init_l_Lean_addTraceAsMessages___at___00main_spec__11___closed__2(void){
_start:
{
lean_object* v___x_2614_; lean_object* v___x_2615_; lean_object* v_pos2traces_2616_; 
v___x_2614_ = lean_obj_once(&l_Lean_addTraceAsMessages___at___00main_spec__11___closed__1, &l_Lean_addTraceAsMessages___at___00main_spec__11___closed__1_once, _init_l_Lean_addTraceAsMessages___at___00main_spec__11___closed__1);
v___x_2615_ = lean_unsigned_to_nat(0u);
v_pos2traces_2616_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_pos2traces_2616_, 0, v___x_2615_);
lean_ctor_set(v_pos2traces_2616_, 1, v___x_2614_);
return v_pos2traces_2616_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTraceAsMessages___at___00main_spec__11(lean_object* v___y_2617_, lean_object* v___y_2618_){
_start:
{
lean_object* v_toCold_2623_; lean_object* v_options_2624_; lean_object* v___x_2625_; lean_object* v___x_2626_; 
v_toCold_2623_ = lean_ctor_get(v___y_2617_, 0);
v_options_2624_ = lean_ctor_get(v_toCold_2623_, 2);
v___x_2625_ = l_Lean_trace_profiler_output;
v___x_2626_ = l_Lean_Option_get_x3f___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__19(v_options_2624_, v___x_2625_);
if (!lean_is_scalar(v___x_2626_))
{
lean_dec_ref_known(v___x_2626_, 1);
goto v___jp_2620_;
}
else
{
lean_object* v___x_2627_; uint8_t v___x_2628_; 
v___x_2627_ = l_Lean_trace_profiler_serve;
v___x_2628_ = l_Lean_Option_get___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__20(v_options_2624_, v___x_2627_);
if (v___x_2628_ == 0)
{
lean_object* v___f_2629_; lean_object* v___y_2630_; uint8_t v___y_2631_; uint8_t v___x_2632_; 
v___f_2629_ = ((lean_object*)(l_Lean_addTraceAsMessages___at___00main_spec__11___closed__0));
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg(v___y_2618_);
v___y_2630_ = _res.v0;
v___y_2631_ = _res.v1;
}
v___x_2632_ = l_Lean_PersistentArray_isEmpty___redArg(v___y_2630_);
if (v___x_2632_ == 0)
{
lean_object* v___x_2633_; lean_object* v_pos2traces_2634_; lean_object* v___y_2635_; uint8_t v___y_2636_; 
v___x_2633_ = lean_unsigned_to_nat(0u);
v_pos2traces_2634_ = lean_obj_once(&l_Lean_addTraceAsMessages___at___00main_spec__11___closed__2, &l_Lean_addTraceAsMessages___at___00main_spec__11___closed__2_once, _init_l_Lean_addTraceAsMessages___at___00main_spec__11___closed__2);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24(v___x_2632_, v___y_2630_, v_pos2traces_2634_, v___y_2617_, v___y_2618_);
v___y_2635_ = _res.v0;
v___y_2636_ = _res.v1;
}
lean_dec(v___y_2630_);
if (v___y_2636_ == 0)
{
lean_object* v___y_2638_; lean_object* v___y_2646_; lean_object* v___y_2647_; lean_object* v___y_2648_; lean_object* v___y_2649_; lean_object* v___y_2658_; lean_object* v___y_2659_; lean_object* v___y_2660_; lean_object* v___y_2661_; lean_object* v___y_2664_; lean_object* v_size_2670_; lean_object* v_buckets_2671_; lean_object* v___x_2672_; lean_object* v___x_2673_; uint8_t v___x_2674_; 
v_size_2670_ = lean_ctor_get(v___y_2635_, 0);
lean_inc(v_size_2670_);
v_buckets_2671_ = lean_ctor_get(v___y_2635_, 1);
lean_inc_ref(v_buckets_2671_);
lean_dec(v___y_2635_);
v___x_2672_ = lean_mk_empty_array_with_capacity(v_size_2670_);
lean_dec(v_size_2670_);
v___x_2673_ = lean_array_get_size(v_buckets_2671_);
v___x_2674_ = lean_nat_dec_lt(v___x_2633_, v___x_2673_);
if (v___x_2674_ == 0)
{
lean_dec_ref(v_buckets_2671_);
v___y_2664_ = v___x_2672_;
goto v___jp_2663_;
}
else
{
size_t v___x_2675_; size_t v___x_2676_; lean_object* v___x_2677_; 
v___x_2675_ = ((size_t)0ULL);
v___x_2676_ = lean_usize_of_nat(v___x_2673_);
v___x_2677_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__28(v_buckets_2671_, v___x_2675_, v___x_2676_, v___x_2672_);
lean_dec_ref(v_buckets_2671_);
v___y_2664_ = v___x_2677_;
goto v___jp_2663_;
}
v___jp_2637_:
{
lean_object* v___x_2639_; size_t v_sz_2640_; size_t v___x_2641_; lean_object* v___y_2642_; uint8_t v___y_2643_; 
v___x_2639_ = lean_box(0);
v_sz_2640_ = lean_array_size(v___y_2638_);
v___x_2641_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__25(v___x_2628_, v___y_2638_, v_sz_2640_, v___x_2641_, v___x_2639_, v___y_2617_, v___y_2618_);
v___y_2642_ = _res.v0;
v___y_2643_ = _res.v1;
}
lean_dec_ref(v___y_2638_);
if (v___y_2643_ == 0)
{
uint8_t v_tag_2644_; 
lean_dec(v___y_2642_);
v_tag_2644_ = 0;
struct lean_results_1 _res = {v___x_2639_, v_tag_2644_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_2642_, v___y_2643_};
return _res;
}
}
v___jp_2645_:
{
size_t v___x_2650_; lean_object* v___x_2651_; uint8_t v___x_2652_; 
v___x_2650_ = lean_usize_of_nat(v___y_2646_);
v___x_2651_ = lean_usize_to_nat(v___x_2650_);
v___x_2652_ = lean_nat_dec_eq(v___x_2651_, v___y_2646_);
lean_dec(v___x_2651_);
if (v___x_2652_ == 0)
{
lean_object* v___x_2653_; 
v___x_2653_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_2629_, v___y_2646_, v___y_2648_, v___y_2647_, v___y_2649_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_2649_);
lean_dec(v___y_2646_);
v___y_2638_ = v___x_2653_;
goto v___jp_2637_;
}
else
{
size_t v_lo_2654_; size_t v_hi_2655_; lean_object* v___x_2656_; 
lean_dec(v___y_2646_);
v_lo_2654_ = lean_usize_of_nat(v___y_2647_);
lean_dec(v___y_2647_);
v_hi_2655_ = lean_usize_of_nat(v___y_2649_);
lean_dec(v___y_2649_);
v___x_2656_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26___redArg(v___y_2648_, v_lo_2654_, v_hi_2655_, v_lo_2654_, v_lo_2654_);
v___y_2638_ = v___x_2656_;
goto v___jp_2637_;
}
}
v___jp_2657_:
{
uint8_t v___x_2662_; 
v___x_2662_ = lean_nat_dec_le(v___y_2661_, v___y_2658_);
if (v___x_2662_ == 0)
{
lean_dec(v___y_2658_);
lean_inc(v___y_2661_);
v___y_2646_ = v___y_2659_;
v___y_2647_ = v___y_2661_;
v___y_2648_ = v___y_2660_;
v___y_2649_ = v___y_2661_;
goto v___jp_2645_;
}
else
{
v___y_2646_ = v___y_2659_;
v___y_2647_ = v___y_2661_;
v___y_2648_ = v___y_2660_;
v___y_2649_ = v___y_2658_;
goto v___jp_2645_;
}
}
v___jp_2663_:
{
lean_object* v___x_2665_; uint8_t v___x_2666_; 
v___x_2665_ = lean_array_get_size(v___y_2664_);
v___x_2666_ = lean_nat_dec_eq(v___x_2665_, v___x_2633_);
if (v___x_2666_ == 0)
{
lean_object* v___x_2667_; lean_object* v___x_2668_; uint8_t v___x_2669_; 
v___x_2667_ = lean_unsigned_to_nat(1u);
v___x_2668_ = lean_nat_sub(v___x_2665_, v___x_2667_);
v___x_2669_ = lean_nat_dec_le(v___x_2633_, v___x_2668_);
if (v___x_2669_ == 0)
{
lean_inc(v___x_2668_);
v___y_2658_ = v___x_2668_;
v___y_2659_ = v___x_2665_;
v___y_2660_ = v___y_2664_;
v___y_2661_ = v___x_2668_;
goto v___jp_2657_;
}
else
{
v___y_2658_ = v___x_2668_;
v___y_2659_ = v___x_2665_;
v___y_2660_ = v___y_2664_;
v___y_2661_ = v___x_2633_;
goto v___jp_2657_;
}
}
else
{
v___y_2638_ = v___y_2664_;
goto v___jp_2637_;
}
}
}
else
{
uint8_t v_tag_2678_; 
v_tag_2678_ = 1;
struct lean_results_1 _res = {v___y_2635_, v_tag_2678_};
return _res;
}
}
else
{
lean_object* v___x_2679_; uint8_t v_tag_2680_; 
lean_dec(v___y_2630_);
v___x_2679_ = lean_box(0);
v_tag_2680_ = 0;
struct lean_results_1 _res = {v___x_2679_, v_tag_2680_};
return _res;
}
}
else
{
goto v___jp_2620_;
}
}
v___jp_2620_:
{
lean_object* v___x_2621_; uint8_t v_tag_2622_; 
v___x_2621_ = lean_box(0);
v_tag_2622_ = 0;
struct lean_results_1 _res = {v___x_2621_, v_tag_2622_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___at___00main_spec__11___boxed(lean_object* v___y_2681_, lean_object* v___y_2682_, lean_object* v___y_2683_){
_start:
{
lean_object* v_res_2684_; 
{
struct lean_results_1 _res = l_Lean_addTraceAsMessages___at___00main_spec__11(v___y_2681_, v___y_2682_);
v_res_2684_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2684_, 0, _res.v0);
}
lean_dec(v___y_2682_);
lean_dec_ref(v___y_2681_);
return v_res_2684_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__12(lean_object* v_as_2685_, size_t v_sz_2686_, size_t v_i_2687_, lean_object* v_b_2688_, lean_object* v___y_2689_, lean_object* v___y_2690_){
_start:
{
uint8_t v___x_2692_; 
v___x_2692_ = lean_usize_dec_lt(v_i_2687_, v_sz_2686_);
if (v___x_2692_ == 0)
{
uint8_t v_tag_2693_; 
v_tag_2693_ = 0;
struct lean_results_1 _res = {v_b_2688_, v_tag_2693_};
return _res;
}
else
{
lean_object* v___x_2694_; lean_object* v_a_2695_; lean_object* v___x_2696_; lean_object* v___y_2697_; uint8_t v___y_2698_; 
v___x_2694_ = lean_box(0);
v_a_2695_ = lean_array_uget_borrowed(v_as_2685_, v_i_2687_);
v___x_2696_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_2689_);
lean_inc(v_a_2695_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_resumeCompilation(v_a_2695_, v___x_2696_, v___y_2689_, v___y_2690_);
v___y_2697_ = _res.v0;
v___y_2698_ = _res.v1;
}
if (v___y_2698_ == 0)
{
lean_object* v___y_2699_; uint8_t v___y_2700_; 
lean_dec(v___y_2697_);
{
struct lean_results_1 _res = l_Lean_addTraceAsMessages___at___00main_spec__11(v___y_2689_, v___y_2690_);
v___y_2699_ = _res.v0;
v___y_2700_ = _res.v1;
}
if (v___y_2700_ == 0)
{
size_t v___x_2701_; size_t v___x_2702_; 
lean_dec(v___y_2699_);
v___x_2701_ = ((size_t)1ULL);
v___x_2702_ = lean_usize_add(v_i_2687_, v___x_2701_);
v_i_2687_ = v___x_2702_;
v_b_2688_ = v___x_2694_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_2699_, v___y_2700_};
return _res;
}
}
else
{
lean_object* v___y_2705_; uint8_t v___y_2706_; 
{
struct lean_results_1 _res = l_Lean_addTraceAsMessages___at___00main_spec__11(v___y_2689_, v___y_2690_);
v___y_2705_ = _res.v0;
v___y_2706_ = _res.v1;
}
if (v___y_2706_ == 0)
{
uint8_t v_tag_2707_; 
lean_dec(v___y_2705_);
v_tag_2707_ = 1;
struct lean_results_1 _res = {v___y_2697_, v_tag_2707_};
return _res;
}
else
{
lean_dec(v___y_2697_);
struct lean_results_1 _res = {v___y_2705_, v___y_2706_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__12___boxed(lean_object* v_as_2708_, lean_object* v_sz_2709_, lean_object* v_i_2710_, lean_object* v_b_2711_, lean_object* v___y_2712_, lean_object* v___y_2713_, lean_object* v___y_2714_){
_start:
{
size_t v_sz_boxed_2715_; size_t v_i_boxed_2716_; lean_object* v_res_2717_; 
v_sz_boxed_2715_ = lean_unbox_usize(v_sz_2709_);
lean_dec(v_sz_2709_);
v_i_boxed_2716_ = lean_unbox_usize(v_i_2710_);
lean_dec(v_i_2710_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__12(v_as_2708_, v_sz_boxed_2715_, v_i_boxed_2716_, v_b_2711_, v___y_2712_, v___y_2713_);
v_res_2717_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2717_, 0, _res.v0);
}
lean_dec(v___y_2713_);
lean_dec_ref(v___y_2712_);
lean_dec_ref(v_as_2708_);
return v_res_2717_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__14(lean_object* v_as_2718_, size_t v_sz_2719_, size_t v_i_2720_, lean_object* v_b_2721_, lean_object* v___y_2722_, lean_object* v___y_2723_){
_start:
{
uint8_t v___x_2725_; 
v___x_2725_ = lean_usize_dec_lt(v_i_2720_, v_sz_2719_);
if (v___x_2725_ == 0)
{
uint8_t v_tag_2726_; 
v_tag_2726_ = 0;
struct lean_results_1 _res = {v_b_2721_, v_tag_2726_};
return _res;
}
else
{
lean_object* v_a_2727_; lean_object* v_declNames_2728_; lean_object* v___x_2729_; size_t v_sz_2730_; size_t v___x_2731_; lean_object* v___y_2732_; uint8_t v___y_2733_; 
v_a_2727_ = lean_array_uget_borrowed(v_as_2718_, v_i_2720_);
v_declNames_2728_ = lean_ctor_get(v_a_2727_, 0);
v___x_2729_ = lean_box(0);
v_sz_2730_ = lean_array_size(v_declNames_2728_);
v___x_2731_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__12(v_declNames_2728_, v_sz_2730_, v___x_2731_, v___x_2729_, v___y_2722_, v___y_2723_);
v___y_2732_ = _res.v0;
v___y_2733_ = _res.v1;
}
if (v___y_2733_ == 0)
{
lean_object* v___y_2734_; uint8_t v___y_2735_; 
lean_dec(v___y_2732_);
{
struct lean_results_1 _res = l_Lean_Core_getAndEmptyMessageLog___redArg(v___y_2723_);
v___y_2734_ = _res.v0;
v___y_2735_ = _res.v1;
}
if (v___y_2735_ == 0)
{
lean_object* v_unreported_2736_; lean_object* v___y_2737_; uint8_t v___y_2738_; 
v_unreported_2736_ = lean_ctor_get(v___y_2734_, 1);
lean_inc_ref(v_unreported_2736_);
lean_dec(v___y_2734_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00main_spec__13(v_unreported_2736_, v___x_2729_, v___y_2722_, v___y_2723_);
v___y_2737_ = _res.v0;
v___y_2738_ = _res.v1;
}
lean_dec_ref(v_unreported_2736_);
if (v___y_2738_ == 0)
{
size_t v___x_2739_; size_t v___x_2740_; 
lean_dec(v___y_2737_);
v___x_2739_ = ((size_t)1ULL);
v___x_2740_ = lean_usize_add(v_i_2720_, v___x_2739_);
v_i_2720_ = v___x_2740_;
v_b_2721_ = v___x_2729_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_2737_, v___y_2738_};
return _res;
}
}
else
{
uint8_t v_tag_2743_; 
v_tag_2743_ = 1;
struct lean_results_1 _res = {v___y_2734_, v_tag_2743_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_2732_, v___y_2733_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__14___boxed(lean_object* v_as_2744_, lean_object* v_sz_2745_, lean_object* v_i_2746_, lean_object* v_b_2747_, lean_object* v___y_2748_, lean_object* v___y_2749_, lean_object* v___y_2750_){
_start:
{
size_t v_sz_boxed_2751_; size_t v_i_boxed_2752_; lean_object* v_res_2753_; 
v_sz_boxed_2751_ = lean_unbox_usize(v_sz_2745_);
lean_dec(v_sz_2745_);
v_i_boxed_2752_ = lean_unbox_usize(v_i_2746_);
lean_dec(v_i_2746_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__14(v_as_2744_, v_sz_boxed_2751_, v_i_boxed_2752_, v_b_2747_, v___y_2748_, v___y_2749_);
v_res_2753_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2753_, 0, _res.v0);
}
lean_dec(v___y_2749_);
lean_dec_ref(v___y_2748_);
lean_dec_ref(v_as_2744_);
return v_res_2753_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__20___lam__0(lean_object* v_addEntryFn_2754_, lean_object* v___x_2755_, lean_object* v_s_2756_){
_start:
{
lean_object* v_importedEntries_2757_; lean_object* v_state_2758_; lean_object* v___x_2760_; uint8_t v_isShared_2761_; uint8_t v_isSharedCheck_2766_; 
v_importedEntries_2757_ = lean_ctor_get(v_s_2756_, 0);
v_state_2758_ = lean_ctor_get(v_s_2756_, 1);
v_isSharedCheck_2766_ = !lean_is_exclusive(v_s_2756_);
if (v_isSharedCheck_2766_ == 0)
{
v___x_2760_ = v_s_2756_;
v_isShared_2761_ = v_isSharedCheck_2766_;
goto v_resetjp_2759_;
}
else
{
lean_inc(v_state_2758_);
lean_inc(v_importedEntries_2757_);
lean_dec(v_s_2756_);
v___x_2760_ = lean_box(0);
v_isShared_2761_ = v_isSharedCheck_2766_;
goto v_resetjp_2759_;
}
v_resetjp_2759_:
{
lean_object* v_state_2762_; lean_object* v___x_2764_; 
v_state_2762_ = lean_apply_2(v_addEntryFn_2754_, v_state_2758_, v___x_2755_);
if (v_isShared_2761_ == 0)
{
lean_ctor_set(v___x_2760_, 1, v_state_2762_);
v___x_2764_ = v___x_2760_;
goto v_reusejp_2763_;
}
else
{
lean_object* v_reuseFailAlloc_2765_; 
v_reuseFailAlloc_2765_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2765_, 0, v_importedEntries_2757_);
lean_ctor_set(v_reuseFailAlloc_2765_, 1, v_state_2762_);
v___x_2764_ = v_reuseFailAlloc_2765_;
goto v_reusejp_2763_;
}
v_reusejp_2763_:
{
return v___x_2764_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__20(lean_object* v_as_2767_, size_t v_i_2768_, size_t v_stop_2769_, lean_object* v_b_2770_){
_start:
{
lean_object* v___y_2772_; uint8_t v___x_2776_; 
v___x_2776_ = lean_usize_dec_eq(v_i_2768_, v_stop_2769_);
if (v___x_2776_ == 0)
{
lean_object* v___x_2777_; lean_object* v_toEnvExtension_2778_; lean_object* v_addEntryFn_2779_; lean_object* v_asyncMode_2780_; uint8_t v_logWrites_2781_; lean_object* v___x_2782_; lean_object* v___x_2783_; lean_object* v___f_2784_; uint8_t v___x_2785_; 
v___x_2777_ = l_Lean_Compiler_LCNF_impureSigExt;
v_toEnvExtension_2778_ = lean_ctor_get(v___x_2777_, 0);
v_addEntryFn_2779_ = lean_ctor_get(v___x_2777_, 3);
v_asyncMode_2780_ = lean_ctor_get(v_toEnvExtension_2778_, 2);
v_logWrites_2781_ = lean_ctor_get_uint8(v_toEnvExtension_2778_, sizeof(void*)*6);
v___x_2782_ = lean_box(0);
v___x_2783_ = lean_array_uget_borrowed(v_as_2767_, v_i_2768_);
lean_inc(v___x_2783_);
lean_inc(v_addEntryFn_2779_);
v___f_2784_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__20___lam__0), 3, 2);
lean_closure_set(v___f_2784_, 0, v_addEntryFn_2779_);
lean_closure_set(v___f_2784_, 1, v___x_2783_);
v___x_2785_ = 1;
if (v_logWrites_2781_ == 0)
{
lean_object* v___x_2786_; 
lean_inc_ref(v_toEnvExtension_2778_);
v___x_2786_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore___redArg(v_toEnvExtension_2778_, v_b_2770_, v___f_2784_, v_asyncMode_2780_, v___x_2782_, v___x_2785_);
v___y_2772_ = v___x_2786_;
goto v___jp_2771_;
}
else
{
lean_object* v___x_2787_; lean_object* v___x_2788_; 
lean_inc_ref_n(v_toEnvExtension_2778_, 2);
v___x_2787_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite___redArg(v_toEnvExtension_2778_, v_b_2770_);
lean_dec_ref(v_b_2770_);
v___x_2788_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore___redArg(v_toEnvExtension_2778_, v___x_2787_, v___f_2784_, v_asyncMode_2780_, v___x_2782_, v___x_2785_);
v___y_2772_ = v___x_2788_;
goto v___jp_2771_;
}
}
else
{
return v_b_2770_;
}
v___jp_2771_:
{
size_t v___x_2773_; size_t v___x_2774_; 
v___x_2773_ = ((size_t)1ULL);
v___x_2774_ = lean_usize_add(v_i_2768_, v___x_2773_);
v_i_2768_ = v___x_2774_;
v_b_2770_ = v___y_2772_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__20___boxed(lean_object* v_as_2789_, lean_object* v_i_2790_, lean_object* v_stop_2791_, lean_object* v_b_2792_){
_start:
{
size_t v_i_boxed_2793_; size_t v_stop_boxed_2794_; lean_object* v_res_2795_; 
v_i_boxed_2793_ = lean_unbox_usize(v_i_2790_);
lean_dec(v_i_2790_);
v_stop_boxed_2794_ = lean_unbox_usize(v_stop_2791_);
lean_dec(v_stop_2791_);
v_res_2795_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__20(v_as_2789_, v_i_boxed_2793_, v_stop_boxed_2794_, v_b_2792_);
lean_dec_ref(v_as_2789_);
return v_res_2795_;
}
}
static lean_object* _init_l_main___closed__1(void){
_start:
{
lean_object* v___x_2797_; 
v___x_2797_ = l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___redArg();
return v___x_2797_;
}
}
static lean_object* _init_l_main___closed__2(void){
_start:
{
lean_object* v___x_2798_; lean_object* v___x_2799_; 
v___x_2798_ = l_Lean_instInhabitedClassState_default;
v___x_2799_ = lean_thunk_pure(v___x_2798_);
return v___x_2799_;
}
}
static lean_object* _init_l_main___closed__3(void){
_start:
{
lean_object* v___x_2800_; lean_object* v___x_2801_; lean_object* v___x_2802_; 
v___x_2800_ = lean_obj_once(&l_main___closed__2, &l_main___closed__2_once, _init_l_main___closed__2);
v___x_2801_ = lean_box(0);
v___x_2802_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2802_, 0, v___x_2801_);
lean_ctor_set(v___x_2802_, 1, v___x_2800_);
return v___x_2802_;
}
}
static lean_object* _init_l_main___closed__4(void){
_start:
{
lean_object* v___x_2803_; lean_object* v___x_2804_; 
v___x_2803_ = l_Lean_Meta_Match_Extension_instInhabitedState;
v___x_2804_ = lean_thunk_pure(v___x_2803_);
return v___x_2804_;
}
}
static lean_object* _init_l_main___closed__5(void){
_start:
{
lean_object* v___x_2805_; lean_object* v___x_2806_; lean_object* v___x_2807_; 
v___x_2805_ = lean_obj_once(&l_main___closed__4, &l_main___closed__4_once, _init_l_main___closed__4);
v___x_2806_ = lean_box(0);
v___x_2807_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2807_, 0, v___x_2806_);
lean_ctor_set(v___x_2807_, 1, v___x_2805_);
return v___x_2807_;
}
}
static lean_object* _init_l_main___closed__6(void){
_start:
{
lean_object* v___x_2808_; 
v___x_2808_ = l_Lean_PersistentHashMap_instInhabited___redArg();
return v___x_2808_;
}
}
static lean_object* _init_l_main___closed__7(void){
_start:
{
lean_object* v___x_2809_; lean_object* v___x_2810_; 
v___x_2809_ = lean_obj_once(&l_main___closed__6, &l_main___closed__6_once, _init_l_main___closed__6);
v___x_2810_ = lean_thunk_pure(v___x_2809_);
return v___x_2810_;
}
}
static lean_object* _init_l_main___closed__8(void){
_start:
{
lean_object* v___x_2811_; lean_object* v___x_2812_; lean_object* v___x_2813_; 
v___x_2811_ = lean_obj_once(&l_main___closed__7, &l_main___closed__7_once, _init_l_main___closed__7);
v___x_2812_ = lean_box(0);
v___x_2813_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2813_, 0, v___x_2812_);
lean_ctor_set(v___x_2813_, 1, v___x_2811_);
return v___x_2813_;
}
}
static lean_object* _init_l_main___closed__9(void){
_start:
{
lean_object* v___x_2814_; lean_object* v___x_2815_; 
v___x_2814_ = lean_obj_once(&l_main___closed__8, &l_main___closed__8_once, _init_l_main___closed__8);
v___x_2815_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_2814_);
return v___x_2815_;
}
}
static lean_object* _init_l_main___closed__10(void){
_start:
{
lean_object* v___x_2816_; 
v___x_2816_ = l_Array_instInhabited___redArg();
return v___x_2816_;
}
}
static lean_object* _init_l_main___closed__11(void){
_start:
{
lean_object* v___x_2817_; lean_object* v___x_2818_; 
v___x_2817_ = lean_box(1);
v___x_2818_ = lean_thunk_pure(v___x_2817_);
return v___x_2818_;
}
}
static lean_object* _init_l_main___closed__12(void){
_start:
{
lean_object* v___x_2819_; lean_object* v___x_2820_; lean_object* v___x_2821_; 
v___x_2819_ = lean_obj_once(&l_main___closed__11, &l_main___closed__11_once, _init_l_main___closed__11);
v___x_2820_ = lean_box(0);
v___x_2821_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2821_, 0, v___x_2820_);
lean_ctor_set(v___x_2821_, 1, v___x_2819_);
return v___x_2821_;
}
}
static lean_object* _init_l_main___closed__21(void){
_start:
{
lean_object* v___x_2831_; lean_object* v___x_2832_; lean_object* v___x_2833_; lean_object* v___x_2834_; lean_object* v___x_2835_; lean_object* v___x_2836_; 
v___x_2831_ = ((lean_object*)(l_main___closed__20));
v___x_2832_ = lean_unsigned_to_nat(27u);
v___x_2833_ = lean_unsigned_to_nat(160u);
v___x_2834_ = ((lean_object*)(l_main___closed__19));
v___x_2835_ = ((lean_object*)(l_main___closed__18));
v___x_2836_ = l_mkPanicMessageWithDecl(v___x_2835_, v___x_2834_, v___x_2833_, v___x_2832_, v___x_2831_);
return v___x_2836_;
}
}
static lean_object* _init_l_main___closed__23(void){
_start:
{
lean_object* v___x_2838_; lean_object* v___x_2839_; lean_object* v___x_2840_; lean_object* v___x_2841_; lean_object* v___x_2842_; lean_object* v___x_2843_; 
v___x_2838_ = ((lean_object*)(l_main___closed__20));
v___x_2839_ = lean_unsigned_to_nat(51u);
v___x_2840_ = lean_unsigned_to_nat(133u);
v___x_2841_ = ((lean_object*)(l_main___closed__19));
v___x_2842_ = ((lean_object*)(l_main___closed__18));
v___x_2843_ = l_mkPanicMessageWithDecl(v___x_2842_, v___x_2841_, v___x_2840_, v___x_2839_, v___x_2838_);
return v___x_2843_;
}
}
static lean_object* _init_l_main___closed__24(void){
_start:
{
lean_object* v___x_2844_; lean_object* v___x_2845_; lean_object* v___x_2846_; 
v___x_2844_ = lean_unsigned_to_nat(1u);
v___x_2845_ = l_Lean_firstFrontendMacroScope;
v___x_2846_ = lean_nat_add(v___x_2845_, v___x_2844_);
return v___x_2846_;
}
}
static lean_object* _init_l_main___closed__28(void){
_start:
{
lean_object* v___x_2853_; uint64_t v___x_2854_; lean_object* v___x_2855_; 
v___x_2853_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__1);
v___x_2854_ = 0ULL;
v___x_2855_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_2855_, 0, v___x_2853_);
lean_ctor_set_uint64(v___x_2855_, sizeof(void*)*1, v___x_2854_);
return v___x_2855_;
}
}
static lean_object* _init_l_main___closed__29(void){
_start:
{
lean_object* v___x_2856_; lean_object* v___x_2857_; 
v___x_2856_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__0);
v___x_2857_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2857_, 0, v___x_2856_);
return v___x_2857_;
}
}
static lean_object* _init_l_main___closed__30(void){
_start:
{
lean_object* v___x_2858_; lean_object* v___x_2859_; 
v___x_2858_ = lean_obj_once(&l_main___closed__29, &l_main___closed__29_once, _init_l_main___closed__29);
v___x_2859_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2859_, 0, v___x_2858_);
lean_ctor_set(v___x_2859_, 1, v___x_2858_);
return v___x_2859_;
}
}
static lean_object* _init_l_main___closed__32(void){
_start:
{
lean_object* v___x_2862_; lean_object* v___x_2863_; lean_object* v___x_2864_; lean_object* v___x_2865_; 
v___x_2862_ = lean_unsigned_to_nat(0u);
v___x_2863_ = l_Lean_Options_empty;
v___x_2864_ = ((lean_object*)(l_main___closed__31));
v___x_2865_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_2865_, 0, v___x_2864_);
lean_ctor_set(v___x_2865_, 1, v___x_2863_);
lean_ctor_set(v___x_2865_, 2, v___x_2864_);
lean_ctor_set(v___x_2865_, 3, v___x_2862_);
lean_ctor_set(v___x_2865_, 4, v___x_2862_);
lean_ctor_set(v___x_2865_, 5, v___x_2862_);
lean_ctor_set(v___x_2865_, 6, v___x_2864_);
lean_ctor_set(v___x_2865_, 7, v___x_2864_);
return v___x_2865_;
}
}
static lean_object* _init_l_main___closed__33(void){
_start:
{
lean_object* v___x_2866_; lean_object* v___x_2867_; lean_object* v___x_2868_; 
v___x_2866_ = l_Lean_NameSet_empty;
v___x_2867_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__1);
v___x_2868_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2868_, 0, v___x_2867_);
lean_ctor_set(v___x_2868_, 1, v___x_2867_);
lean_ctor_set(v___x_2868_, 2, v___x_2866_);
return v___x_2868_;
}
}
static lean_object* _init_l_main___closed__34(void){
_start:
{
lean_object* v___x_2869_; lean_object* v___x_2870_; uint8_t v___x_2871_; lean_object* v___x_2872_; 
v___x_2869_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__1);
v___x_2870_ = lean_obj_once(&l_main___closed__29, &l_main___closed__29_once, _init_l_main___closed__29);
v___x_2871_ = 1;
v___x_2872_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_2872_, 0, v___x_2870_);
lean_ctor_set(v___x_2872_, 1, v___x_2870_);
lean_ctor_set(v___x_2872_, 2, v___x_2869_);
lean_ctor_set_uint8(v___x_2872_, sizeof(void*)*3, v___x_2871_);
return v___x_2872_;
}
}
static uint8_t _init_l_main___closed__38(void){
_start:
{
uint8_t v___x_2877_; uint8_t v___x_2878_; uint8_t v___x_2879_; 
v___x_2877_ = 2;
v___x_2878_ = 0;
v___x_2879_ = l_Lean_instOrdOLeanLevel_ord(v___x_2878_, v___x_2877_);
return v___x_2879_;
}
}
static lean_object* _init_l_main___boxed__const__1(void){
_start:
{
uint32_t v___x_2880_; lean_object* v___x_2881_; 
v___x_2880_ = 1;
v___x_2881_ = lean_box_uint32(v___x_2880_);
return v___x_2881_;
}
}
static lean_object* _init_l_main___boxed__const__2(void){
_start:
{
uint32_t v___x_2882_; lean_object* v___x_2883_; 
v___x_2882_ = 0;
v___x_2883_ = lean_box_uint32(v___x_2882_);
return v___x_2883_;
}
}
LEAN_EXPORT lean_object* _lean_main(lean_object* v_args_2884_){
_start:
{
if (lean_obj_tag(v_args_2884_) == 1)
{
lean_object* v_tail_2896_; 
v_tail_2896_ = lean_ctor_get(v_args_2884_, 1);
lean_inc(v_tail_2896_);
if (lean_obj_tag(v_tail_2896_) == 1)
{
lean_object* v_tail_2897_; 
v_tail_2897_ = lean_ctor_get(v_tail_2896_, 1);
lean_inc(v_tail_2897_);
if (lean_obj_tag(v_tail_2897_) == 1)
{
lean_object* v_head_2898_; lean_object* v___x_2900_; uint8_t v_isShared_2901_; uint8_t v_isSharedCheck_3507_; 
v_head_2898_ = lean_ctor_get(v_args_2884_, 0);
v_isSharedCheck_3507_ = !lean_is_exclusive(v_args_2884_);
if (v_isSharedCheck_3507_ == 0)
{
lean_object* v_unused_3508_; 
v_unused_3508_ = lean_ctor_get(v_args_2884_, 1);
lean_dec(v_unused_3508_);
v___x_2900_ = v_args_2884_;
v_isShared_2901_ = v_isSharedCheck_3507_;
goto v_resetjp_2899_;
}
else
{
lean_inc(v_head_2898_);
lean_dec(v_args_2884_);
v___x_2900_ = lean_box(0);
v_isShared_2901_ = v_isSharedCheck_3507_;
goto v_resetjp_2899_;
}
v_resetjp_2899_:
{
lean_object* v_head_2902_; lean_object* v___x_2904_; uint8_t v_isShared_2905_; uint8_t v_isSharedCheck_3505_; 
v_head_2902_ = lean_ctor_get(v_tail_2896_, 0);
v_isSharedCheck_3505_ = !lean_is_exclusive(v_tail_2896_);
if (v_isSharedCheck_3505_ == 0)
{
lean_object* v_unused_3506_; 
v_unused_3506_ = lean_ctor_get(v_tail_2896_, 1);
lean_dec(v_unused_3506_);
v___x_2904_ = v_tail_2896_;
v_isShared_2905_ = v_isSharedCheck_3505_;
goto v_resetjp_2903_;
}
else
{
lean_inc(v_head_2902_);
lean_dec(v_tail_2896_);
v___x_2904_ = lean_box(0);
v_isShared_2905_ = v_isSharedCheck_3505_;
goto v_resetjp_2903_;
}
v_resetjp_2903_:
{
lean_object* v_head_2906_; lean_object* v_tail_2907_; lean_object* v___x_2909_; uint8_t v_isShared_2910_; uint8_t v_isSharedCheck_3504_; 
v_head_2906_ = lean_ctor_get(v_tail_2897_, 0);
v_tail_2907_ = lean_ctor_get(v_tail_2897_, 1);
v_isSharedCheck_3504_ = !lean_is_exclusive(v_tail_2897_);
if (v_isSharedCheck_3504_ == 0)
{
v___x_2909_ = v_tail_2897_;
v_isShared_2910_ = v_isSharedCheck_3504_;
goto v_resetjp_2908_;
}
else
{
lean_inc(v_tail_2907_);
lean_inc(v_head_2906_);
lean_dec(v_tail_2897_);
v___x_2909_ = lean_box(0);
v_isShared_2910_ = v_isSharedCheck_3504_;
goto v_resetjp_2908_;
}
v_resetjp_2908_:
{
lean_object* v___x_2911_; lean_object* v___x_2912_; lean_object* v___x_2913_; lean_object* v___x_2914_; lean_object* v___x_2915_; lean_object* v___x_2916_; lean_object* v___x_2917_; lean_object* v___x_2918_; lean_object* v___x_2919_; lean_object* v___y_2920_; uint8_t v___y_2921_; 
v___x_2911_ = lean_obj_once(&l_main___closed__1, &l_main___closed__1_once, _init_l_main___closed__1);
v___x_2912_ = lean_box(0);
v___x_2913_ = lean_obj_once(&l_main___closed__3, &l_main___closed__3_once, _init_l_main___closed__3);
v___x_2914_ = lean_obj_once(&l_main___closed__5, &l_main___closed__5_once, _init_l_main___closed__5);
v___x_2915_ = lean_obj_once(&l_main___closed__6, &l_main___closed__6_once, _init_l_main___closed__6);
v___x_2916_ = lean_obj_once(&l_main___closed__9, &l_main___closed__9_once, _init_l_main___closed__9);
v___x_2917_ = lean_obj_once(&l_main___closed__10, &l_main___closed__10_once, _init_l_main___closed__10);
v___x_2918_ = lean_box(1);
v___x_2919_ = lean_obj_once(&l_main___closed__12, &l_main___closed__12_once, _init_l_main___closed__12);
{
struct lean_results_1 _res = l_Lean_ModuleSetup_load(v_head_2898_);
v___y_2920_ = _res.v0;
v___y_2921_ = _res.v1;
}
lean_dec(v_head_2898_);
if (v___y_2921_ == 0)
{
lean_object* v_name_2922_; lean_object* v_package_x3f_2923_; lean_object* v_importArts_2924_; lean_object* v_options_2925_; lean_object* v___f_2926_; uint8_t v___x_2927_; lean_object* v___x_2928_; lean_object* v___x_2929_; lean_object* v___x_2931_; 
v_name_2922_ = lean_ctor_get(v___y_2920_, 0);
lean_inc(v_name_2922_);
v_package_x3f_2923_ = lean_ctor_get(v___y_2920_, 1);
lean_inc(v_package_x3f_2923_);
v_importArts_2924_ = lean_ctor_get(v___y_2920_, 3);
lean_inc(v_importArts_2924_);
v_options_2925_ = lean_ctor_get(v___y_2920_, 6);
lean_inc(v_options_2925_);
lean_dec(v___y_2920_);
v___f_2926_ = lean_alloc_closure((void*)(l_main___lam__0), 2, 1);
lean_closure_set(v___f_2926_, 0, v_package_x3f_2923_);
v___x_2927_ = 0;
v___x_2928_ = l_Lean_LeanOptions_toOptions(v_options_2925_);
v___x_2929_ = lean_box(v___x_2927_);
if (v_isShared_2910_ == 0)
{
lean_ctor_set_tag(v___x_2909_, 0);
lean_ctor_set(v___x_2909_, 1, v___x_2928_);
lean_ctor_set(v___x_2909_, 0, v___x_2929_);
v___x_2931_ = v___x_2909_;
goto v_reusejp_2930_;
}
else
{
lean_object* v_reuseFailAlloc_3502_; 
v_reuseFailAlloc_3502_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3502_, 0, v___x_2929_);
lean_ctor_set(v_reuseFailAlloc_3502_, 1, v___x_2928_);
v___x_2931_ = v_reuseFailAlloc_3502_;
goto v_reusejp_2930_;
}
v_reusejp_2930_:
{
lean_object* v___y_2932_; uint8_t v___y_2933_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00main_spec__2___redArg(v_tail_2907_, v___x_2931_);
v___y_2932_ = _res.v0;
v___y_2933_ = _res.v1;
}
lean_dec(v_tail_2907_);
if (v___y_2933_ == 0)
{
lean_object* v_fst_2934_; lean_object* v_snd_2935_; lean_object* v___x_2937_; uint8_t v_isShared_2938_; uint8_t v_isSharedCheck_3500_; 
v_fst_2934_ = lean_ctor_get(v___y_2932_, 0);
v_snd_2935_ = lean_ctor_get(v___y_2932_, 1);
v_isSharedCheck_3500_ = !lean_is_exclusive(v___y_2932_);
if (v_isSharedCheck_3500_ == 0)
{
v___x_2937_ = v___y_2932_;
v_isShared_2938_ = v_isSharedCheck_3500_;
goto v_resetjp_2936_;
}
else
{
lean_inc(v_snd_2935_);
lean_inc(v_fst_2934_);
lean_dec(v___y_2932_);
v___x_2937_ = lean_box(0);
v_isShared_2938_ = v_isSharedCheck_3500_;
goto v_resetjp_2936_;
}
v_resetjp_2936_:
{
lean_object* v___x_2939_; uint8_t v___x_2940_; lean_object* v___x_2941_; lean_object* v___x_2942_; lean_object* v___x_2943_; lean_object* v___x_2944_; uint8_t v___y_2946_; lean_object* v___y_2947_; lean_object* v___y_2948_; lean_object* v___y_2949_; lean_object* v___y_2950_; lean_object* v___y_2951_; lean_object* v___y_2952_; lean_object* v___y_2953_; uint8_t v___y_2954_; lean_object* v___y_2955_; lean_object* v___y_2956_; lean_object* v___y_2957_; lean_object* v___y_2958_; lean_object* v___y_2959_; lean_object* v___y_2960_; lean_object* v___y_2961_; lean_object* v___y_2962_; lean_object* v___y_2963_; lean_object* v___y_2964_; lean_object* v___y_2965_; lean_object* v___y_2966_; lean_object* v___y_2967_; uint8_t v___y_3065_; lean_object* v___y_3066_; lean_object* v___y_3067_; lean_object* v___y_3068_; lean_object* v___y_3069_; lean_object* v___y_3070_; lean_object* v___y_3071_; lean_object* v___y_3072_; lean_object* v___y_3073_; uint8_t v___y_3074_; lean_object* v___y_3075_; lean_object* v___y_3076_; lean_object* v___y_3077_; lean_object* v___y_3078_; lean_object* v___y_3079_; lean_object* v___y_3080_; lean_object* v___y_3081_; lean_object* v___y_3082_; lean_object* v___y_3083_; lean_object* v___y_3084_; lean_object* v___y_3085_; lean_object* v___y_3086_; lean_object* v___y_3087_; lean_object* v___y_3088_; lean_object* v_nextMacroScope_3089_; lean_object* v_ngen_3090_; lean_object* v_auxDeclNGen_3091_; lean_object* v_traceState_3092_; lean_object* v_recordedDeps_3093_; lean_object* v_messages_3094_; lean_object* v_infoState_3095_; lean_object* v_snapshotTasks_3096_; lean_object* v___y_3097_; lean_object* v___y_3098_; uint8_t v___y_3113_; lean_object* v___y_3114_; lean_object* v___y_3115_; lean_object* v___y_3116_; lean_object* v___y_3117_; lean_object* v___y_3118_; lean_object* v___y_3119_; lean_object* v___y_3120_; uint8_t v___y_3121_; lean_object* v___y_3122_; lean_object* v___y_3123_; lean_object* v___y_3124_; lean_object* v___y_3125_; lean_object* v___y_3126_; lean_object* v___y_3127_; lean_object* v___y_3128_; lean_object* v___y_3129_; lean_object* v___y_3130_; lean_object* v___y_3131_; lean_object* v___y_3132_; lean_object* v___y_3133_; lean_object* v___y_3134_; lean_object* v___y_3135_; uint16_t v___y_3136_; lean_object* v___y_3137_; lean_object* v_fileName_3138_; lean_object* v_fileMap_3139_; lean_object* v_currNamespace_3140_; lean_object* v_openDecls_3141_; lean_object* v_initHeartbeats_3142_; lean_object* v_maxHeartbeats_3143_; lean_object* v_quotContext_3144_; lean_object* v_currMacroScope_3145_; lean_object* v_cancelTk_x3f_3146_; lean_object* v_inheritedTraceOptions_3147_; lean_object* v_currRecDepth_3148_; lean_object* v_ref_3149_; uint8_t v_suppressElabErrors_3150_; uint8_t v_checkDeprecated_3151_; uint8_t v_isRecordingDeps_3152_; lean_object* v___y_3153_; uint8_t v___y_3176_; lean_object* v___y_3177_; lean_object* v___y_3178_; lean_object* v___y_3179_; lean_object* v___y_3180_; lean_object* v___y_3181_; lean_object* v___y_3182_; lean_object* v___y_3183_; lean_object* v___y_3184_; uint8_t v___y_3185_; lean_object* v___y_3186_; lean_object* v___y_3187_; lean_object* v___y_3188_; lean_object* v___y_3189_; uint8_t v___y_3190_; lean_object* v___y_3191_; lean_object* v___y_3192_; lean_object* v___y_3193_; lean_object* v___y_3194_; lean_object* v___y_3195_; lean_object* v___y_3196_; lean_object* v___y_3197_; lean_object* v___y_3198_; lean_object* v___y_3199_; lean_object* v___y_3200_; uint16_t v___y_3201_; lean_object* v___y_3202_; lean_object* v___x_3239_; 
v___x_2939_ = l_Lean_Compiler_compiler_inLeanIR;
v___x_2940_ = 1;
v___x_2941_ = l_Lean_Option_set___at___00main_spec__3(v_snd_2935_, v___x_2939_, v___x_2940_);
v___x_2942_ = l_Lean_maxHeartbeats;
v___x_2943_ = lean_unsigned_to_nat(0u);
v___x_2944_ = l_Lean_Option_set___at___00main_spec__5(v___x_2941_, v___x_2942_, v___x_2943_);
v___x_3239_ = lean_init_search_path();
if (lean_ptr_tag(v___x_3239_) == 0)
{
lean_object* v___x_3241_; uint8_t v_isShared_3242_; uint8_t v_isSharedCheck_3490_; 
v_isSharedCheck_3490_ = !lean_is_exclusive(v___x_3239_);
if (v_isSharedCheck_3490_ == 0)
{
lean_object* v_unused_3491_; 
v_unused_3491_ = lean_ctor_get(v___x_3239_, 0);
lean_dec(v_unused_3491_);
v___x_3241_ = v___x_3239_;
v_isShared_3242_ = v_isSharedCheck_3490_;
goto v_resetjp_3240_;
}
else
{
lean_dec(v___x_3239_);
v___x_3241_ = lean_box(0);
v_isShared_3242_ = v_isSharedCheck_3490_;
goto v_resetjp_3240_;
}
v_resetjp_3240_:
{
lean_object* v___x_3243_; lean_object* v___x_3244_; lean_object* v___x_3245_; lean_object* v___x_3246_; lean_object* v___x_3247_; uint8_t v___x_3248_; lean_object* v___y_3250_; lean_object* v___y_3251_; lean_object* v___y_3252_; lean_object* v___y_3253_; lean_object* v___y_3364_; uint8_t v___y_3365_; lean_object* v___y_3366_; lean_object* v___y_3367_; lean_object* v___y_3368_; lean_object* v___y_3369_; lean_object* v___y_3370_; lean_object* v___y_3371_; lean_object* v___y_3381_; lean_object* v___y_3382_; lean_object* v___y_3383_; lean_object* v___y_3384_; lean_object* v___y_3399_; lean_object* v___y_3400_; lean_object* v___y_3401_; lean_object* v___y_3402_; lean_object* v___y_3403_; lean_object* v___y_3404_; lean_object* v___y_3410_; lean_object* v___y_3411_; lean_object* v___y_3412_; lean_object* v___y_3413_; lean_object* v___y_3414_; lean_object* v___y_3421_; lean_object* v___y_3422_; uint8_t v___y_3469_; uint8_t v___x_3489_; 
v___x_3243_ = ((lean_object*)(l_main___closed__22));
lean_inc(v_name_2922_);
v___x_3244_ = lean_alloc_ctor(0, 1, 3);
lean_ctor_set(v___x_3244_, 0, v_name_2922_);
lean_ctor_set_uint8(v___x_3244_, sizeof(void*)*1, v___x_2940_);
lean_ctor_set_uint8(v___x_3244_, sizeof(void*)*1 + 1, v___x_2940_);
lean_ctor_set_uint8(v___x_3244_, sizeof(void*)*1 + 2, v___x_2927_);
v___x_3245_ = lean_unsigned_to_nat(1u);
v___x_3246_ = lean_mk_empty_array_with_capacity(v___x_3245_);
v___x_3247_ = lean_array_push(v___x_3246_, v___x_3244_);
v___x_3248_ = 0;
v___x_3489_ = lean_uint8_once(&l_main___closed__38, &l_main___closed__38_once, _init_l_main___closed__38);
if (v___x_3489_ == 0)
{
v___y_3469_ = v___x_2940_;
goto v___jp_3468_;
}
else
{
v___y_3469_ = v___x_2927_;
goto v___jp_3468_;
}
v___jp_3249_:
{
lean_object* v___x_3254_; lean_object* v_moduleData_3255_; lean_object* v___x_3256_; uint8_t v___x_3257_; 
v___x_3254_ = l_Lean_Environment_header(v___y_3253_);
v_moduleData_3255_ = lean_ctor_get(v___x_3254_, 7);
lean_inc_ref(v_moduleData_3255_);
lean_dec_ref(v___x_3254_);
v___x_3256_ = lean_array_get_size(v_moduleData_3255_);
v___x_3257_ = lean_nat_dec_lt(v___y_3251_, v___x_3256_);
if (v___x_3257_ == 0)
{
lean_object* v___x_3258_; lean_object* v___x_3259_; 
lean_dec_ref(v_moduleData_3255_);
lean_dec_ref(v___y_3253_);
lean_dec(v___y_3252_);
lean_dec(v___y_3251_);
lean_dec(v___y_3250_);
lean_dec_ref(v___x_2944_);
lean_del_object(v___x_2937_);
lean_dec(v_fst_2934_);
lean_dec(v_name_2922_);
lean_dec(v_head_2906_);
lean_del_object(v___x_2904_);
lean_dec(v_head_2902_);
v___x_3258_ = lean_obj_once(&l_main___closed__23, &l_main___closed__23_once, _init_l_main___closed__23);
{
struct lean_results_1 _res = l_panic___at___00main_spec__7(v___x_3258_);
v___x_3259_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3259_, 0, _res.v0);
}
return v___x_3259_;
}
else
{
lean_object* v_base_3260_; lean_object* v_private_3261_; lean_object* v_header_3262_; lean_object* v_serverBaseExts_3263_; lean_object* v_checked_3264_; lean_object* v_asyncConstsMap_3265_; lean_object* v_asyncCtx_x3f_3266_; lean_object* v_importRealizationCtx_x3f_3267_; lean_object* v_localRealizationCtxMap_3268_; lean_object* v_allRealizations_3269_; uint8_t v_isExporting_3270_; uint8_t v_isRecordingDeps_3271_; lean_object* v_synthCacheRaw_x3f_3272_; lean_object* v_declChangeLog_3273_; lean_object* v_recordingConstGen_3274_; lean_object* v_constAddedGens_3275_; lean_object* v_constGen_3276_; lean_object* v___x_3278_; uint8_t v_isShared_3279_; uint8_t v_isSharedCheck_3361_; 
v_base_3260_ = lean_ctor_get(v___y_3253_, 0);
lean_inc_ref(v_base_3260_);
v_private_3261_ = lean_ctor_get(v_base_3260_, 0);
lean_inc(v_private_3261_);
v_header_3262_ = lean_ctor_get(v_private_3261_, 7);
lean_inc_ref(v_header_3262_);
v_serverBaseExts_3263_ = lean_ctor_get(v___y_3253_, 1);
v_checked_3264_ = lean_ctor_get(v___y_3253_, 2);
v_asyncConstsMap_3265_ = lean_ctor_get(v___y_3253_, 3);
v_asyncCtx_x3f_3266_ = lean_ctor_get(v___y_3253_, 4);
v_importRealizationCtx_x3f_3267_ = lean_ctor_get(v___y_3253_, 5);
v_localRealizationCtxMap_3268_ = lean_ctor_get(v___y_3253_, 6);
v_allRealizations_3269_ = lean_ctor_get(v___y_3253_, 7);
v_isExporting_3270_ = lean_ctor_get_uint8(v___y_3253_, sizeof(void*)*13);
v_isRecordingDeps_3271_ = lean_ctor_get_uint8(v___y_3253_, sizeof(void*)*13 + 1);
v_synthCacheRaw_x3f_3272_ = lean_ctor_get(v___y_3253_, 8);
v_declChangeLog_3273_ = lean_ctor_get(v___y_3253_, 9);
v_recordingConstGen_3274_ = lean_ctor_get(v___y_3253_, 10);
v_constAddedGens_3275_ = lean_ctor_get(v___y_3253_, 11);
v_constGen_3276_ = lean_ctor_get(v___y_3253_, 12);
v_isSharedCheck_3361_ = !lean_is_exclusive(v___y_3253_);
if (v_isSharedCheck_3361_ == 0)
{
lean_object* v_unused_3362_; 
v_unused_3362_ = lean_ctor_get(v___y_3253_, 0);
lean_dec(v_unused_3362_);
v___x_3278_ = v___y_3253_;
v_isShared_3279_ = v_isSharedCheck_3361_;
goto v_resetjp_3277_;
}
else
{
lean_inc(v_constGen_3276_);
lean_inc(v_constAddedGens_3275_);
lean_inc(v_recordingConstGen_3274_);
lean_inc(v_declChangeLog_3273_);
lean_inc(v_synthCacheRaw_x3f_3272_);
lean_inc(v_allRealizations_3269_);
lean_inc(v_localRealizationCtxMap_3268_);
lean_inc(v_importRealizationCtx_x3f_3267_);
lean_inc(v_asyncCtx_x3f_3266_);
lean_inc(v_asyncConstsMap_3265_);
lean_inc(v_checked_3264_);
lean_inc(v_serverBaseExts_3263_);
lean_dec(v___y_3253_);
v___x_3278_ = lean_box(0);
v_isShared_3279_ = v_isSharedCheck_3361_;
goto v_resetjp_3277_;
}
v_resetjp_3277_:
{
lean_object* v_public_3280_; lean_object* v___x_3282_; uint8_t v_isShared_3283_; uint8_t v_isSharedCheck_3359_; 
v_public_3280_ = lean_ctor_get(v_base_3260_, 1);
v_isSharedCheck_3359_ = !lean_is_exclusive(v_base_3260_);
if (v_isSharedCheck_3359_ == 0)
{
lean_object* v_unused_3360_; 
v_unused_3360_ = lean_ctor_get(v_base_3260_, 0);
lean_dec(v_unused_3360_);
v___x_3282_ = v_base_3260_;
v_isShared_3283_ = v_isSharedCheck_3359_;
goto v_resetjp_3281_;
}
else
{
lean_inc(v_public_3280_);
lean_dec(v_base_3260_);
v___x_3282_ = lean_box(0);
v_isShared_3283_ = v_isSharedCheck_3359_;
goto v_resetjp_3281_;
}
v_resetjp_3281_:
{
lean_object* v_constants_3284_; uint8_t v_quotInit_3285_; lean_object* v_diagnostics_3286_; lean_object* v_importedExtraConsts_3287_; lean_object* v_extensions_3288_; lean_object* v_irBaseExts_3289_; lean_object* v_extGens_3290_; lean_object* v_trackedGen_3291_; lean_object* v___x_3293_; uint8_t v_isShared_3294_; uint8_t v_isSharedCheck_3357_; 
v_constants_3284_ = lean_ctor_get(v_private_3261_, 0);
v_quotInit_3285_ = lean_ctor_get_uint8(v_private_3261_, sizeof(void*)*8);
v_diagnostics_3286_ = lean_ctor_get(v_private_3261_, 1);
v_importedExtraConsts_3287_ = lean_ctor_get(v_private_3261_, 2);
v_extensions_3288_ = lean_ctor_get(v_private_3261_, 3);
v_irBaseExts_3289_ = lean_ctor_get(v_private_3261_, 4);
v_extGens_3290_ = lean_ctor_get(v_private_3261_, 5);
v_trackedGen_3291_ = lean_ctor_get(v_private_3261_, 6);
v_isSharedCheck_3357_ = !lean_is_exclusive(v_private_3261_);
if (v_isSharedCheck_3357_ == 0)
{
lean_object* v_unused_3358_; 
v_unused_3358_ = lean_ctor_get(v_private_3261_, 7);
lean_dec(v_unused_3358_);
v___x_3293_ = v_private_3261_;
v_isShared_3294_ = v_isSharedCheck_3357_;
goto v_resetjp_3292_;
}
else
{
lean_inc(v_trackedGen_3291_);
lean_inc(v_extGens_3290_);
lean_inc(v_irBaseExts_3289_);
lean_inc(v_extensions_3288_);
lean_inc(v_importedExtraConsts_3287_);
lean_inc(v_diagnostics_3286_);
lean_inc(v_constants_3284_);
lean_dec(v_private_3261_);
v___x_3293_ = lean_box(0);
v_isShared_3294_ = v_isSharedCheck_3357_;
goto v_resetjp_3292_;
}
v_resetjp_3292_:
{
uint32_t v_trustLevel_3295_; lean_object* v_mainModule_3296_; uint8_t v_isModule_3297_; lean_object* v_regions_3298_; uint8_t v_importsPermanent_3299_; lean_object* v_modules_3300_; lean_object* v_moduleNames_3301_; lean_object* v_moduleName2Idx_3302_; lean_object* v_importAllModules_3303_; lean_object* v_moduleData_3304_; lean_object* v___x_3306_; uint8_t v_isShared_3307_; uint8_t v_isSharedCheck_3355_; 
v_trustLevel_3295_ = lean_ctor_get_uint32(v_header_3262_, sizeof(void*)*8);
v_mainModule_3296_ = lean_ctor_get(v_header_3262_, 0);
v_isModule_3297_ = lean_ctor_get_uint8(v_header_3262_, sizeof(void*)*8 + 4);
v_regions_3298_ = lean_ctor_get(v_header_3262_, 2);
v_importsPermanent_3299_ = lean_ctor_get_uint8(v_header_3262_, sizeof(void*)*8 + 5);
v_modules_3300_ = lean_ctor_get(v_header_3262_, 3);
v_moduleNames_3301_ = lean_ctor_get(v_header_3262_, 4);
v_moduleName2Idx_3302_ = lean_ctor_get(v_header_3262_, 5);
v_importAllModules_3303_ = lean_ctor_get(v_header_3262_, 6);
v_moduleData_3304_ = lean_ctor_get(v_header_3262_, 7);
v_isSharedCheck_3355_ = !lean_is_exclusive(v_header_3262_);
if (v_isSharedCheck_3355_ == 0)
{
lean_object* v_unused_3356_; 
v_unused_3356_ = lean_ctor_get(v_header_3262_, 1);
lean_dec(v_unused_3356_);
v___x_3306_ = v_header_3262_;
v_isShared_3307_ = v_isSharedCheck_3355_;
goto v_resetjp_3305_;
}
else
{
lean_inc(v_moduleData_3304_);
lean_inc(v_importAllModules_3303_);
lean_inc(v_moduleName2Idx_3302_);
lean_inc(v_moduleNames_3301_);
lean_inc(v_modules_3300_);
lean_inc(v_regions_3298_);
lean_inc(v_mainModule_3296_);
lean_dec(v_header_3262_);
v___x_3306_ = lean_box(0);
v_isShared_3307_ = v_isSharedCheck_3355_;
goto v_resetjp_3305_;
}
v_resetjp_3305_:
{
lean_object* v___x_3308_; lean_object* v_imports_3309_; lean_object* v___x_3311_; 
v___x_3308_ = lean_array_fget(v_moduleData_3255_, v___y_3251_);
lean_dec_ref(v_moduleData_3255_);
v_imports_3309_ = lean_ctor_get(v___x_3308_, 0);
lean_inc_ref(v_imports_3309_);
lean_dec(v___x_3308_);
if (v_isShared_3307_ == 0)
{
lean_ctor_set(v___x_3306_, 1, v_imports_3309_);
v___x_3311_ = v___x_3306_;
goto v_reusejp_3310_;
}
else
{
lean_object* v_reuseFailAlloc_3354_; 
v_reuseFailAlloc_3354_ = lean_alloc_ctor(0, 8, 6);
lean_ctor_set(v_reuseFailAlloc_3354_, 0, v_mainModule_3296_);
lean_ctor_set(v_reuseFailAlloc_3354_, 1, v_imports_3309_);
lean_ctor_set(v_reuseFailAlloc_3354_, 2, v_regions_3298_);
lean_ctor_set(v_reuseFailAlloc_3354_, 3, v_modules_3300_);
lean_ctor_set(v_reuseFailAlloc_3354_, 4, v_moduleNames_3301_);
lean_ctor_set(v_reuseFailAlloc_3354_, 5, v_moduleName2Idx_3302_);
lean_ctor_set(v_reuseFailAlloc_3354_, 6, v_importAllModules_3303_);
lean_ctor_set(v_reuseFailAlloc_3354_, 7, v_moduleData_3304_);
lean_ctor_set_uint32(v_reuseFailAlloc_3354_, sizeof(void*)*8, v_trustLevel_3295_);
lean_ctor_set_uint8(v_reuseFailAlloc_3354_, sizeof(void*)*8 + 4, v_isModule_3297_);
lean_ctor_set_uint8(v_reuseFailAlloc_3354_, sizeof(void*)*8 + 5, v_importsPermanent_3299_);
v___x_3311_ = v_reuseFailAlloc_3354_;
goto v_reusejp_3310_;
}
v_reusejp_3310_:
{
lean_object* v___x_3313_; 
if (v_isShared_3294_ == 0)
{
lean_ctor_set(v___x_3293_, 7, v___x_3311_);
v___x_3313_ = v___x_3293_;
goto v_reusejp_3312_;
}
else
{
lean_object* v_reuseFailAlloc_3353_; 
v_reuseFailAlloc_3353_ = lean_alloc_ctor(0, 8, 1);
lean_ctor_set(v_reuseFailAlloc_3353_, 0, v_constants_3284_);
lean_ctor_set(v_reuseFailAlloc_3353_, 1, v_diagnostics_3286_);
lean_ctor_set(v_reuseFailAlloc_3353_, 2, v_importedExtraConsts_3287_);
lean_ctor_set(v_reuseFailAlloc_3353_, 3, v_extensions_3288_);
lean_ctor_set(v_reuseFailAlloc_3353_, 4, v_irBaseExts_3289_);
lean_ctor_set(v_reuseFailAlloc_3353_, 5, v_extGens_3290_);
lean_ctor_set(v_reuseFailAlloc_3353_, 6, v_trackedGen_3291_);
lean_ctor_set(v_reuseFailAlloc_3353_, 7, v___x_3311_);
lean_ctor_set_uint8(v_reuseFailAlloc_3353_, sizeof(void*)*8, v_quotInit_3285_);
v___x_3313_ = v_reuseFailAlloc_3353_;
goto v_reusejp_3312_;
}
v_reusejp_3312_:
{
lean_object* v___x_3315_; 
if (v_isShared_3283_ == 0)
{
lean_ctor_set(v___x_3282_, 0, v___x_3313_);
v___x_3315_ = v___x_3282_;
goto v_reusejp_3314_;
}
else
{
lean_object* v_reuseFailAlloc_3352_; 
v_reuseFailAlloc_3352_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3352_, 0, v___x_3313_);
lean_ctor_set(v_reuseFailAlloc_3352_, 1, v_public_3280_);
v___x_3315_ = v_reuseFailAlloc_3352_;
goto v_reusejp_3314_;
}
v_reusejp_3314_:
{
lean_object* v___x_3317_; 
if (v_isShared_3279_ == 0)
{
lean_ctor_set(v___x_3278_, 0, v___x_3315_);
v___x_3317_ = v___x_3278_;
goto v_reusejp_3316_;
}
else
{
lean_object* v_reuseFailAlloc_3351_; 
v_reuseFailAlloc_3351_ = lean_alloc_ctor(0, 13, 2);
lean_ctor_set(v_reuseFailAlloc_3351_, 0, v___x_3315_);
lean_ctor_set(v_reuseFailAlloc_3351_, 1, v_serverBaseExts_3263_);
lean_ctor_set(v_reuseFailAlloc_3351_, 2, v_checked_3264_);
lean_ctor_set(v_reuseFailAlloc_3351_, 3, v_asyncConstsMap_3265_);
lean_ctor_set(v_reuseFailAlloc_3351_, 4, v_asyncCtx_x3f_3266_);
lean_ctor_set(v_reuseFailAlloc_3351_, 5, v_importRealizationCtx_x3f_3267_);
lean_ctor_set(v_reuseFailAlloc_3351_, 6, v_localRealizationCtxMap_3268_);
lean_ctor_set(v_reuseFailAlloc_3351_, 7, v_allRealizations_3269_);
lean_ctor_set(v_reuseFailAlloc_3351_, 8, v_synthCacheRaw_x3f_3272_);
lean_ctor_set(v_reuseFailAlloc_3351_, 9, v_declChangeLog_3273_);
lean_ctor_set(v_reuseFailAlloc_3351_, 10, v_recordingConstGen_3274_);
lean_ctor_set(v_reuseFailAlloc_3351_, 11, v_constAddedGens_3275_);
lean_ctor_set(v_reuseFailAlloc_3351_, 12, v_constGen_3276_);
lean_ctor_set_uint8(v_reuseFailAlloc_3351_, sizeof(void*)*13, v_isExporting_3270_);
lean_ctor_set_uint8(v_reuseFailAlloc_3351_, sizeof(void*)*13 + 1, v_isRecordingDeps_3271_);
v___x_3317_ = v_reuseFailAlloc_3351_;
goto v_reusejp_3316_;
}
v_reusejp_3316_:
{
lean_object* v___x_3318_; lean_object* v___x_3319_; lean_object* v___x_3320_; lean_object* v___x_3321_; lean_object* v___x_3322_; lean_object* v___x_3323_; lean_object* v___x_3324_; lean_object* v___x_3325_; uint16_t v___x_3326_; uint8_t v___x_3327_; lean_object* v___x_3328_; lean_object* v___x_3329_; lean_object* v___x_3330_; lean_object* v___x_3331_; lean_object* v___x_3332_; lean_object* v___x_3333_; lean_object* v___x_3334_; lean_object* v___x_3335_; lean_object* v___x_3336_; lean_object* v___x_3337_; lean_object* v___x_3338_; lean_object* v___x_3339_; lean_object* v___x_3340_; lean_object* v___x_3341_; lean_object* v___x_3342_; lean_object* v___x_3343_; lean_object* v___x_3344_; lean_object* v_env_3345_; uint8_t v___x_3346_; uint16_t v___x_3347_; uint16_t v___x_3348_; uint16_t v___x_3349_; uint8_t v___x_3350_; 
v___x_3318_ = l_Lean_Compiler_LCNF_postponedCompileDeclsExt;
v___x_3319_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_2919_, v___x_3318_, v___x_3317_, v___y_3251_, v___x_3248_);
lean_dec(v___y_3251_);
v___x_3320_ = l_Lean_instInhabitedFileMap_default;
v___x_3321_ = lean_unsigned_to_nat(1000u);
v___x_3322_ = l_Lean_Core_getMaxHeartbeats(v___x_2944_);
v___x_3323_ = l_Lean_firstFrontendMacroScope;
v___x_3324_ = lean_box(0);
v___x_3325_ = lean_box(0);
v___x_3326_ = l_Lean_OptionFlags_ofOptions(v___x_2944_);
v___x_3327_ = 0;
v___x_3328_ = lean_obj_once(&l_main___closed__24, &l_main___closed__24_once, _init_l_main___closed__24);
v___x_3329_ = ((lean_object*)(l_main___closed__27));
lean_inc_n(v___y_3252_, 3);
v___x_3330_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3330_, 0, v___y_3252_);
lean_ctor_set(v___x_3330_, 1, v___x_3245_);
lean_ctor_set(v___x_3330_, 2, v___x_2912_);
v___x_3331_ = lean_obj_once(&l_main___closed__28, &l_main___closed__28_once, _init_l_main___closed__28);
v___x_3332_ = lean_obj_once(&l_main___closed__30, &l_main___closed__30_once, _init_l_main___closed__30);
v___x_3333_ = ((lean_object*)(l_main___closed__31));
v___x_3334_ = l_Lean_Options_empty;
v___x_3335_ = lean_obj_once(&l_main___closed__32, &l_main___closed__32_once, _init_l_main___closed__32);
v___x_3336_ = lean_obj_once(&l_main___closed__33, &l_main___closed__33_once, _init_l_main___closed__33);
v___x_3337_ = lean_obj_once(&l_main___closed__34, &l_main___closed__34_once, _init_l_main___closed__34);
lean_inc_ref(v___x_3330_);
v___x_3338_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_3338_, 0, v___x_3317_);
lean_ctor_set(v___x_3338_, 1, v___x_3328_);
lean_ctor_set(v___x_3338_, 2, v___x_3329_);
lean_ctor_set(v___x_3338_, 3, v___x_3330_);
lean_ctor_set(v___x_3338_, 4, v___x_3331_);
lean_ctor_set(v___x_3338_, 5, v___x_3332_);
lean_ctor_set(v___x_3338_, 6, v___x_3335_);
lean_ctor_set(v___x_3338_, 7, v___x_3336_);
lean_ctor_set(v___x_3338_, 8, v___x_3337_);
lean_ctor_set(v___x_3338_, 9, v___x_3333_);
v___x_3339_ = lean_st_mk_ref(v___x_3338_);
v___x_3340_ = l_Lean_inheritedTraceOptions;
v___x_3341_ = lean_st_ref_get(v___x_3340_);
lean_inc(v___x_3341_);
lean_inc(v___x_3322_);
lean_inc_ref(v___x_2944_);
lean_inc(v_head_2902_);
v___x_3342_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_3342_, 0, v_head_2902_);
lean_ctor_set(v___x_3342_, 1, v___x_3320_);
lean_ctor_set(v___x_3342_, 2, v___x_2944_);
lean_ctor_set(v___x_3342_, 3, v___x_3321_);
lean_ctor_set(v___x_3342_, 4, v___y_3252_);
lean_ctor_set(v___x_3342_, 5, v___x_2912_);
lean_ctor_set(v___x_3342_, 6, v___x_2943_);
lean_ctor_set(v___x_3342_, 7, v___x_3322_);
lean_ctor_set(v___x_3342_, 8, v___y_3252_);
lean_ctor_set(v___x_3342_, 9, v___x_3323_);
lean_ctor_set(v___x_3342_, 10, v___x_3324_);
lean_ctor_set(v___x_3342_, 11, v___x_3341_);
v___x_3343_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_3343_, 0, v___x_3342_);
lean_ctor_set(v___x_3343_, 1, v___x_2943_);
lean_ctor_set(v___x_3343_, 2, v___x_3325_);
lean_ctor_set_uint16(v___x_3343_, sizeof(void*)*3, v___x_3326_);
lean_ctor_set_uint8(v___x_3343_, sizeof(void*)*3 + 2, v___x_2927_);
lean_ctor_set_uint8(v___x_3343_, sizeof(void*)*3 + 3, v___x_3327_);
lean_ctor_set_uint8(v___x_3343_, sizeof(void*)*3 + 4, v___x_2927_);
v___x_3344_ = lean_st_ref_get(v___x_3339_);
v_env_3345_ = lean_ctor_get(v___x_3344_, 0);
lean_inc_ref(v_env_3345_);
lean_dec(v___x_3344_);
v___x_3346_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_3345_);
lean_dec_ref(v_env_3345_);
v___x_3347_ = 512;
v___x_3348_ = lean_uint16_land(v___x_3326_, v___x_3347_);
v___x_3349_ = 0;
v___x_3350_ = lean_uint16_dec_eq(v___x_3348_, v___x_3349_);
if (v___x_3350_ == 0)
{
if (v___x_3346_ == 0)
{
lean_dec(v___x_3341_);
lean_dec(v___x_3322_);
v___y_3176_ = v___x_3257_;
v___y_3177_ = v___x_3324_;
v___y_3178_ = v___x_3323_;
v___y_3179_ = v___x_3334_;
v___y_3180_ = v___x_3332_;
v___y_3181_ = v___y_3250_;
v___y_3182_ = v___x_2912_;
v___y_3183_ = v___x_3325_;
v___y_3184_ = v___x_3320_;
v___y_3185_ = v___x_3327_;
v___y_3186_ = v___x_3318_;
v___y_3187_ = v___x_3329_;
v___y_3188_ = v___x_3343_;
v___y_3189_ = v___x_3335_;
v___y_3190_ = v___x_3257_;
v___y_3191_ = v___x_3330_;
v___y_3192_ = v___x_3332_;
v___y_3193_ = v___x_3336_;
v___y_3194_ = v___x_3337_;
v___y_3195_ = v___x_3333_;
v___y_3196_ = v___x_3339_;
v___y_3197_ = v___x_3319_;
v___y_3198_ = v___x_3334_;
v___y_3199_ = v___x_3328_;
v___y_3200_ = v___y_3252_;
v___y_3201_ = v___x_3326_;
v___y_3202_ = v___x_3331_;
goto v___jp_3175_;
}
else
{
lean_dec_ref_known(v___x_3343_, 3);
lean_inc(v_head_2902_);
lean_inc_n(v___y_3252_, 2);
lean_inc(v___x_3339_);
v___y_3113_ = v___x_3257_;
v___y_3114_ = v___x_3324_;
v___y_3115_ = v___x_3323_;
v___y_3116_ = v___x_3334_;
v___y_3117_ = v___x_3332_;
v___y_3118_ = v___y_3250_;
v___y_3119_ = v___x_2912_;
v___y_3120_ = v___x_3325_;
v___y_3121_ = v___x_3327_;
v___y_3122_ = v___x_3320_;
v___y_3123_ = v___x_3318_;
v___y_3124_ = v___x_3329_;
v___y_3125_ = v___x_3335_;
v___y_3126_ = v___x_3330_;
v___y_3127_ = v___x_3332_;
v___y_3128_ = v___x_3336_;
v___y_3129_ = v___x_3337_;
v___y_3130_ = v___x_3333_;
v___y_3131_ = v___x_3339_;
v___y_3132_ = v___x_3319_;
v___y_3133_ = v___x_3334_;
v___y_3134_ = v___y_3252_;
v___y_3135_ = v___x_3328_;
v___y_3136_ = v___x_3326_;
v___y_3137_ = v___x_3331_;
v_fileName_3138_ = v_head_2902_;
v_fileMap_3139_ = v___x_3320_;
v_currNamespace_3140_ = v___y_3252_;
v_openDecls_3141_ = v___x_2912_;
v_initHeartbeats_3142_ = v___x_2943_;
v_maxHeartbeats_3143_ = v___x_3322_;
v_quotContext_3144_ = v___y_3252_;
v_currMacroScope_3145_ = v___x_3323_;
v_cancelTk_x3f_3146_ = v___x_3324_;
v_inheritedTraceOptions_3147_ = v___x_3341_;
v_currRecDepth_3148_ = v___x_2943_;
v_ref_3149_ = v___x_3325_;
v_suppressElabErrors_3150_ = v___x_2927_;
v_checkDeprecated_3151_ = v___x_3327_;
v_isRecordingDeps_3152_ = v___x_2927_;
v___y_3153_ = v___x_3339_;
goto v___jp_3112_;
}
}
else
{
if (v___x_3346_ == 0)
{
lean_dec_ref_known(v___x_3343_, 3);
lean_inc(v_head_2902_);
lean_inc_n(v___y_3252_, 2);
lean_inc(v___x_3339_);
v___y_3113_ = v___x_3257_;
v___y_3114_ = v___x_3324_;
v___y_3115_ = v___x_3323_;
v___y_3116_ = v___x_3334_;
v___y_3117_ = v___x_3332_;
v___y_3118_ = v___y_3250_;
v___y_3119_ = v___x_2912_;
v___y_3120_ = v___x_3325_;
v___y_3121_ = v___x_3327_;
v___y_3122_ = v___x_3320_;
v___y_3123_ = v___x_3318_;
v___y_3124_ = v___x_3329_;
v___y_3125_ = v___x_3335_;
v___y_3126_ = v___x_3330_;
v___y_3127_ = v___x_3332_;
v___y_3128_ = v___x_3336_;
v___y_3129_ = v___x_3337_;
v___y_3130_ = v___x_3333_;
v___y_3131_ = v___x_3339_;
v___y_3132_ = v___x_3319_;
v___y_3133_ = v___x_3334_;
v___y_3134_ = v___y_3252_;
v___y_3135_ = v___x_3328_;
v___y_3136_ = v___x_3326_;
v___y_3137_ = v___x_3331_;
v_fileName_3138_ = v_head_2902_;
v_fileMap_3139_ = v___x_3320_;
v_currNamespace_3140_ = v___y_3252_;
v_openDecls_3141_ = v___x_2912_;
v_initHeartbeats_3142_ = v___x_2943_;
v_maxHeartbeats_3143_ = v___x_3322_;
v_quotContext_3144_ = v___y_3252_;
v_currMacroScope_3145_ = v___x_3323_;
v_cancelTk_x3f_3146_ = v___x_3324_;
v_inheritedTraceOptions_3147_ = v___x_3341_;
v_currRecDepth_3148_ = v___x_2943_;
v_ref_3149_ = v___x_3325_;
v_suppressElabErrors_3150_ = v___x_2927_;
v_checkDeprecated_3151_ = v___x_3327_;
v_isRecordingDeps_3152_ = v___x_2927_;
v___y_3153_ = v___x_3339_;
goto v___jp_3112_;
}
else
{
lean_dec(v___x_3341_);
lean_dec(v___x_3322_);
v___y_3176_ = v___x_3257_;
v___y_3177_ = v___x_3324_;
v___y_3178_ = v___x_3323_;
v___y_3179_ = v___x_3334_;
v___y_3180_ = v___x_3332_;
v___y_3181_ = v___y_3250_;
v___y_3182_ = v___x_2912_;
v___y_3183_ = v___x_3325_;
v___y_3184_ = v___x_3320_;
v___y_3185_ = v___x_3327_;
v___y_3186_ = v___x_3318_;
v___y_3187_ = v___x_3329_;
v___y_3188_ = v___x_3343_;
v___y_3189_ = v___x_3335_;
v___y_3190_ = v___x_2927_;
v___y_3191_ = v___x_3330_;
v___y_3192_ = v___x_3332_;
v___y_3193_ = v___x_3336_;
v___y_3194_ = v___x_3337_;
v___y_3195_ = v___x_3333_;
v___y_3196_ = v___x_3339_;
v___y_3197_ = v___x_3319_;
v___y_3198_ = v___x_3334_;
v___y_3199_ = v___x_3328_;
v___y_3200_ = v___y_3252_;
v___y_3201_ = v___x_3326_;
v___y_3202_ = v___x_3331_;
goto v___jp_3175_;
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
v___jp_3363_:
{
lean_object* v___x_3373_; 
if (v_isShared_2901_ == 0)
{
lean_ctor_set_tag(v___x_2900_, 0);
lean_ctor_set(v___x_2900_, 1, v___y_3371_);
lean_ctor_set(v___x_2900_, 0, v___y_3368_);
v___x_3373_ = v___x_2900_;
goto v_reusejp_3372_;
}
else
{
lean_object* v_reuseFailAlloc_3379_; 
v_reuseFailAlloc_3379_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3379_, 0, v___y_3368_);
lean_ctor_set(v_reuseFailAlloc_3379_, 1, v___y_3371_);
v___x_3373_ = v_reuseFailAlloc_3379_;
goto v_reusejp_3372_;
}
v_reusejp_3372_:
{
lean_object* v___f_3374_; lean_object* v___x_3375_; 
v___f_3374_ = lean_alloc_closure((void*)(l_main___lam__3___boxed), 2, 1);
lean_closure_set(v___f_3374_, 0, v___x_3373_);
v___x_3375_ = lean_box(0);
if (v___y_3365_ == 0)
{
lean_object* v___x_3376_; 
lean_inc(v___y_3367_);
lean_inc_ref(v___y_3370_);
v___x_3376_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore___redArg(v___y_3370_, v___y_3369_, v___f_3374_, v___x_3375_, v___y_3367_, v___x_2940_);
v___y_3250_ = v___y_3364_;
v___y_3251_ = v___y_3366_;
v___y_3252_ = v___y_3367_;
v___y_3253_ = v___x_3376_;
goto v___jp_3249_;
}
else
{
lean_object* v___x_3377_; lean_object* v___x_3378_; 
lean_inc_ref_n(v___y_3370_, 2);
v___x_3377_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite___redArg(v___y_3370_, v___y_3369_);
lean_dec_ref(v___y_3369_);
lean_inc(v___y_3367_);
v___x_3378_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore___redArg(v___y_3370_, v___x_3377_, v___f_3374_, v___x_3375_, v___y_3367_, v___x_2940_);
v___y_3250_ = v___y_3364_;
v___y_3251_ = v___y_3366_;
v___y_3252_ = v___y_3367_;
v___y_3253_ = v___x_3378_;
goto v___jp_3249_;
}
}
}
v___jp_3380_:
{
lean_object* v___x_3385_; lean_object* v_toEnvExtension_3386_; lean_object* v_asyncMode_3387_; uint8_t v_logWrites_3388_; lean_object* v___x_3389_; lean_object* v_importedEntries_3390_; lean_object* v_state_3391_; lean_object* v___x_3392_; lean_object* v___x_3393_; uint8_t v___x_3394_; 
v___x_3385_ = l_Lean_IR_declMapExt;
v_toEnvExtension_3386_ = lean_ctor_get(v___x_3385_, 0);
v_asyncMode_3387_ = lean_ctor_get(v_toEnvExtension_3386_, 2);
v_logWrites_3388_ = lean_ctor_get_uint8(v_toEnvExtension_3386_, sizeof(void*)*6);
lean_inc(v___y_3383_);
v___x_3389_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_2916_, v_toEnvExtension_3386_, v___y_3384_, v_asyncMode_3387_, v___y_3383_, v___x_2927_);
v_importedEntries_3390_ = lean_ctor_get(v___x_3389_, 0);
lean_inc_ref(v_importedEntries_3390_);
v_state_3391_ = lean_ctor_get(v___x_3389_, 1);
lean_inc(v_state_3391_);
lean_dec(v___x_3389_);
v___x_3392_ = lean_array_get_borrowed(v___x_2917_, v_importedEntries_3390_, v___y_3382_);
v___x_3393_ = lean_array_get_size(v___x_3392_);
v___x_3394_ = lean_nat_dec_lt(v___x_2943_, v___x_3393_);
if (v___x_3394_ == 0)
{
v___y_3364_ = v___y_3381_;
v___y_3365_ = v_logWrites_3388_;
v___y_3366_ = v___y_3382_;
v___y_3367_ = v___y_3383_;
v___y_3368_ = v_importedEntries_3390_;
v___y_3369_ = v___y_3384_;
v___y_3370_ = v_toEnvExtension_3386_;
v___y_3371_ = v_state_3391_;
goto v___jp_3363_;
}
else
{
size_t v___x_3395_; size_t v___x_3396_; lean_object* v___x_3397_; 
v___x_3395_ = ((size_t)0ULL);
v___x_3396_ = lean_usize_of_nat(v___x_3393_);
v___x_3397_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__18(v___y_3384_, v___x_3392_, v___x_3395_, v___x_3396_, v_state_3391_);
v___y_3364_ = v___y_3381_;
v___y_3365_ = v_logWrites_3388_;
v___y_3366_ = v___y_3382_;
v___y_3367_ = v___y_3383_;
v___y_3368_ = v_importedEntries_3390_;
v___y_3369_ = v___y_3384_;
v___y_3370_ = v_toEnvExtension_3386_;
v___y_3371_ = v___x_3397_;
goto v___jp_3363_;
}
}
v___jp_3398_:
{
uint8_t v___x_3405_; 
v___x_3405_ = lean_nat_dec_lt(v___x_2943_, v___y_3402_);
if (v___x_3405_ == 0)
{
lean_dec(v___y_3402_);
lean_dec_ref(v___y_3400_);
v___y_3381_ = v___y_3399_;
v___y_3382_ = v___y_3401_;
v___y_3383_ = v___y_3403_;
v___y_3384_ = v___y_3404_;
goto v___jp_3380_;
}
else
{
size_t v___x_3406_; size_t v___x_3407_; lean_object* v___x_3408_; 
v___x_3406_ = ((size_t)0ULL);
v___x_3407_ = lean_usize_of_nat(v___y_3402_);
lean_dec(v___y_3402_);
v___x_3408_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__19(v___y_3400_, v___x_3406_, v___x_3407_, v___y_3404_);
lean_dec_ref(v___y_3400_);
v___y_3381_ = v___y_3399_;
v___y_3382_ = v___y_3401_;
v___y_3383_ = v___y_3403_;
v___y_3384_ = v___x_3408_;
goto v___jp_3380_;
}
}
v___jp_3409_:
{
lean_object* v___x_3415_; uint8_t v___x_3416_; 
v___x_3415_ = lean_array_get_size(v___y_3414_);
v___x_3416_ = lean_nat_dec_lt(v___x_2943_, v___x_3415_);
if (v___x_3416_ == 0)
{
v___y_3399_ = v___y_3410_;
v___y_3400_ = v___y_3414_;
v___y_3401_ = v___y_3412_;
v___y_3402_ = v___x_3415_;
v___y_3403_ = v___y_3413_;
v___y_3404_ = v___y_3411_;
goto v___jp_3398_;
}
else
{
size_t v___x_3417_; size_t v___x_3418_; lean_object* v___x_3419_; 
v___x_3417_ = ((size_t)0ULL);
v___x_3418_ = lean_usize_of_nat(v___x_3415_);
v___x_3419_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__20(v___y_3414_, v___x_3417_, v___x_3418_, v___y_3411_);
v___y_3399_ = v___y_3410_;
v___y_3400_ = v___y_3414_;
v___y_3401_ = v___y_3412_;
v___y_3402_ = v___x_3415_;
v___y_3403_ = v___y_3413_;
v___y_3404_ = v___x_3419_;
goto v___jp_3398_;
}
}
v___jp_3420_:
{
lean_object* v___x_3423_; lean_object* v_ext_3424_; lean_object* v___y_3425_; uint8_t v___y_3426_; 
v___x_3423_ = l_Lean_Compiler_CSimp_ext;
v_ext_3424_ = lean_ctor_get(v___x_3423_, 1);
lean_inc_ref(v_ext_3424_);
lean_inc(v___y_3421_);
{
struct lean_results_1 _res = l_main___elam__0___redArg(v___y_3421_, v___x_2927_, v___x_2911_, v_ext_3424_, v___y_3422_);
v___y_3425_ = _res.v0;
v___y_3426_ = _res.v1;
}
if (v___y_3426_ == 0)
{
lean_object* v___x_3427_; lean_object* v_ext_3428_; lean_object* v___y_3429_; uint8_t v___y_3430_; 
v___x_3427_ = l_Lean_Meta_instanceExtension;
v_ext_3428_ = lean_ctor_get(v___x_3427_, 1);
lean_inc_ref(v_ext_3428_);
lean_inc(v___y_3421_);
{
struct lean_results_1 _res = l_main___elam__0___redArg(v___y_3421_, v___x_2927_, v___x_2911_, v_ext_3428_, v___y_3425_);
v___y_3429_ = _res.v0;
v___y_3430_ = _res.v1;
}
if (v___y_3430_ == 0)
{
lean_object* v___x_3431_; lean_object* v___y_3432_; uint8_t v___y_3433_; 
v___x_3431_ = l_Lean_classExtension;
lean_inc(v___y_3421_);
{
struct lean_results_1 _res = l_main___elam__0___redArg(v___y_3421_, v___x_2927_, v___x_2913_, v___x_3431_, v___y_3429_);
v___y_3432_ = _res.v0;
v___y_3433_ = _res.v1;
}
if (v___y_3433_ == 0)
{
lean_object* v___x_3434_; lean_object* v___y_3435_; uint8_t v___y_3436_; 
v___x_3434_ = l_Lean_Meta_Match_Extension_extension;
lean_inc(v___y_3421_);
{
struct lean_results_1 _res = l_main___elam__0___redArg(v___y_3421_, v___x_2927_, v___x_2914_, v___x_3434_, v___y_3432_);
v___y_3435_ = _res.v0;
v___y_3436_ = _res.v1;
}
if (v___y_3436_ == 0)
{
lean_object* v___x_3437_; 
v___x_3437_ = l_Lean_Environment_getModuleIdx_x3f(v___y_3435_, v_name_2922_);
if (lean_obj_tag(v___x_3437_) == 1)
{
lean_object* v_val_3438_; lean_object* v___x_3439_; lean_object* v___x_3440_; lean_object* v___x_3441_; lean_object* v___x_3442_; uint8_t v___x_3443_; 
lean_del_object(v___x_3241_);
v_val_3438_ = lean_ctor_get(v___x_3437_, 0);
lean_inc(v_val_3438_);
lean_dec_ref_known(v___x_3437_, 1);
v___x_3439_ = l_Lean_Compiler_LCNF_impureSigExt;
v___x_3440_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_2915_, v___x_3439_, v___y_3435_, v_val_3438_, v___x_3248_);
v___x_3441_ = lean_array_get_size(v___x_3440_);
v___x_3442_ = ((lean_object*)(l_main___closed__35));
v___x_3443_ = lean_nat_dec_lt(v___x_2943_, v___x_3441_);
if (v___x_3443_ == 0)
{
lean_dec_ref(v___x_3440_);
lean_inc(v___y_3421_);
v___y_3410_ = v___y_3421_;
v___y_3411_ = v___y_3435_;
v___y_3412_ = v_val_3438_;
v___y_3413_ = v___y_3421_;
v___y_3414_ = v___x_3442_;
goto v___jp_3409_;
}
else
{
size_t v___x_3444_; size_t v___x_3445_; lean_object* v___x_3446_; 
v___x_3444_ = ((size_t)0ULL);
v___x_3445_ = lean_usize_of_nat(v___x_3441_);
v___x_3446_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__21(v___y_3435_, v___x_3440_, v___x_3444_, v___x_3445_, v___x_3442_);
lean_dec_ref(v___x_3440_);
lean_inc(v___y_3421_);
v___y_3410_ = v___y_3421_;
v___y_3411_ = v___y_3435_;
v___y_3412_ = v_val_3438_;
v___y_3413_ = v___y_3421_;
v___y_3414_ = v___x_3446_;
goto v___jp_3409_;
}
}
else
{
lean_object* v___x_3447_; lean_object* v___x_3448_; lean_object* v___x_3449_; lean_object* v___x_3450_; lean_object* v___x_3451_; lean_object* v___x_3452_; lean_object* v___x_3454_; 
lean_dec(v___x_3437_);
lean_dec(v___y_3435_);
lean_dec(v___y_3421_);
lean_dec_ref(v___x_2944_);
lean_del_object(v___x_2937_);
lean_dec(v_fst_2934_);
lean_dec(v_head_2906_);
lean_del_object(v___x_2904_);
lean_dec(v_head_2902_);
lean_del_object(v___x_2900_);
v___x_3447_ = ((lean_object*)(l_main___closed__36));
v___x_3448_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_2922_, v___x_2940_);
v___x_3449_ = lean_string_append(v___x_3447_, v___x_3448_);
lean_dec_ref(v___x_3448_);
v___x_3450_ = ((lean_object*)(l_main___closed__37));
v___x_3451_ = lean_string_append(v___x_3449_, v___x_3450_);
v___x_3452_ = lean_mk_io_user_error(v___x_3451_);
if (v_isShared_3242_ == 0)
{
lean_ctor_set_tag(v___x_3241_, 1);
lean_ctor_set(v___x_3241_, 0, v___x_3452_);
v___x_3454_ = v___x_3241_;
goto v_reusejp_3453_;
}
else
{
lean_object* v_reuseFailAlloc_3455_; 
v_reuseFailAlloc_3455_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3455_, 0, v___x_3452_);
v___x_3454_ = v_reuseFailAlloc_3455_;
goto v_reusejp_3453_;
}
v_reusejp_3453_:
{
return v___x_3454_;
}
}
}
else
{
lean_object* v___x_3457_; 
lean_dec(v___y_3421_);
lean_dec_ref(v___x_2944_);
lean_del_object(v___x_2937_);
lean_dec(v_fst_2934_);
lean_dec(v_name_2922_);
lean_dec(v_head_2906_);
lean_del_object(v___x_2904_);
lean_dec(v_head_2902_);
lean_del_object(v___x_2900_);
if (v_isShared_3242_ == 0)
{
lean_ctor_set_tag(v___x_3241_, 1);
lean_ctor_set(v___x_3241_, 0, v___y_3435_);
v___x_3457_ = v___x_3241_;
goto v_reusejp_3456_;
}
else
{
lean_object* v_reuseFailAlloc_3458_; 
v_reuseFailAlloc_3458_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3458_, 0, v___y_3435_);
v___x_3457_ = v_reuseFailAlloc_3458_;
goto v_reusejp_3456_;
}
v_reusejp_3456_:
{
return v___x_3457_;
}
}
}
else
{
lean_object* v___x_3460_; 
lean_dec(v___y_3421_);
lean_dec_ref(v___x_2944_);
lean_del_object(v___x_2937_);
lean_dec(v_fst_2934_);
lean_dec(v_name_2922_);
lean_dec(v_head_2906_);
lean_del_object(v___x_2904_);
lean_dec(v_head_2902_);
lean_del_object(v___x_2900_);
if (v_isShared_3242_ == 0)
{
lean_ctor_set_tag(v___x_3241_, 1);
lean_ctor_set(v___x_3241_, 0, v___y_3432_);
v___x_3460_ = v___x_3241_;
goto v_reusejp_3459_;
}
else
{
lean_object* v_reuseFailAlloc_3461_; 
v_reuseFailAlloc_3461_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3461_, 0, v___y_3432_);
v___x_3460_ = v_reuseFailAlloc_3461_;
goto v_reusejp_3459_;
}
v_reusejp_3459_:
{
return v___x_3460_;
}
}
}
else
{
lean_object* v___x_3463_; 
lean_dec(v___y_3421_);
lean_dec_ref(v___x_2944_);
lean_del_object(v___x_2937_);
lean_dec(v_fst_2934_);
lean_dec(v_name_2922_);
lean_dec(v_head_2906_);
lean_del_object(v___x_2904_);
lean_dec(v_head_2902_);
lean_del_object(v___x_2900_);
if (v_isShared_3242_ == 0)
{
lean_ctor_set_tag(v___x_3241_, 1);
lean_ctor_set(v___x_3241_, 0, v___y_3429_);
v___x_3463_ = v___x_3241_;
goto v_reusejp_3462_;
}
else
{
lean_object* v_reuseFailAlloc_3464_; 
v_reuseFailAlloc_3464_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3464_, 0, v___y_3429_);
v___x_3463_ = v_reuseFailAlloc_3464_;
goto v_reusejp_3462_;
}
v_reusejp_3462_:
{
return v___x_3463_;
}
}
}
else
{
lean_object* v___x_3466_; 
lean_dec(v___y_3421_);
lean_dec_ref(v___x_2944_);
lean_del_object(v___x_2937_);
lean_dec(v_fst_2934_);
lean_dec(v_name_2922_);
lean_dec(v_head_2906_);
lean_del_object(v___x_2904_);
lean_dec(v_head_2902_);
lean_del_object(v___x_2900_);
if (v_isShared_3242_ == 0)
{
lean_ctor_set_tag(v___x_3241_, 1);
lean_ctor_set(v___x_3241_, 0, v___y_3425_);
v___x_3466_ = v___x_3241_;
goto v_reusejp_3465_;
}
else
{
lean_object* v_reuseFailAlloc_3467_; 
v_reuseFailAlloc_3467_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3467_, 0, v___y_3425_);
v___x_3466_ = v_reuseFailAlloc_3467_;
goto v_reusejp_3465_;
}
v_reusejp_3465_:
{
return v___x_3466_;
}
}
}
v___jp_3468_:
{
lean_object* v___x_3470_; lean_object* v___x_3471_; lean_object* v___x_3472_; lean_object* v___x_3473_; lean_object* v___x_3474_; lean_object* v___f_3475_; lean_object* v___x_3476_; lean_object* v___x_3477_; lean_object* v___y_3478_; uint8_t v___y_3479_; 
v___x_3470_ = l_Lean_instInhabitedImportState_default;
v___x_3471_ = lean_box(v___x_3248_);
v___x_3472_ = lean_box(v___y_3469_);
v___x_3473_ = lean_box(v___x_2940_);
v___x_3474_ = lean_box(v___x_2927_);
lean_inc_ref(v___x_2944_);
lean_inc(v_name_2922_);
v___f_3475_ = lean_alloc_closure((void*)(l_main___lam__1___boxed), 10, 9);
lean_closure_set(v___f_3475_, 0, v___x_3470_);
lean_closure_set(v___f_3475_, 1, v___x_3247_);
lean_closure_set(v___f_3475_, 2, v___x_3471_);
lean_closure_set(v___f_3475_, 3, v_importArts_2924_);
lean_closure_set(v___f_3475_, 4, v___x_3472_);
lean_closure_set(v___f_3475_, 5, v___x_3473_);
lean_closure_set(v___f_3475_, 6, v___x_3474_);
lean_closure_set(v___f_3475_, 7, v_name_2922_);
lean_closure_set(v___f_3475_, 8, v___x_2944_);
v___x_3476_ = lean_alloc_closure((void*)(l_Lean_withImporting___boxed), 3, 2);
lean_closure_set(v___x_3476_, 0, lean_box(0));
lean_closure_set(v___x_3476_, 1, v___f_3475_);
v___x_3477_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_profileitIOUnsafe___redArg(v___x_3243_, v___x_2944_, v___x_3476_, v___x_3477_);
v___y_3478_ = _res.v0;
v___y_3479_ = _res.v1;
}
if (v___y_3479_ == 0)
{
lean_object* v___x_3480_; lean_object* v_toEnvExtension_3481_; lean_object* v_asyncMode_3482_; uint8_t v_logWrites_3483_; lean_object* v___x_3484_; 
v___x_3480_ = l___private_Lean_Compiler_ModPkgExt_0__Lean_modPkgExt;
v_toEnvExtension_3481_ = lean_ctor_get(v___x_3480_, 0);
v_asyncMode_3482_ = lean_ctor_get(v_toEnvExtension_3481_, 2);
v_logWrites_3483_ = lean_ctor_get_uint8(v_toEnvExtension_3481_, sizeof(void*)*6);
lean_inc(v_name_2922_);
v___x_3484_ = l_Lean_Environment_setMainModule(v___y_3478_, v_name_2922_);
if (v_logWrites_3483_ == 0)
{
lean_object* v___x_3485_; 
lean_inc_ref(v_toEnvExtension_3481_);
v___x_3485_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore___redArg(v_toEnvExtension_3481_, v___x_3484_, v___f_2926_, v_asyncMode_3482_, v___x_3477_, v___x_2940_);
v___y_3421_ = v___x_3477_;
v___y_3422_ = v___x_3485_;
goto v___jp_3420_;
}
else
{
lean_object* v___x_3486_; lean_object* v___x_3487_; 
lean_inc_ref_n(v_toEnvExtension_3481_, 2);
v___x_3486_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite___redArg(v_toEnvExtension_3481_, v___x_3484_);
lean_dec_ref(v___x_3484_);
v___x_3487_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore___redArg(v_toEnvExtension_3481_, v___x_3486_, v___f_2926_, v_asyncMode_3482_, v___x_3477_, v___x_2940_);
v___y_3421_ = v___x_3477_;
v___y_3422_ = v___x_3487_;
goto v___jp_3420_;
}
}
else
{
lean_object* v___x_3488_; 
lean_del_object(v___x_3241_);
lean_dec_ref(v___x_2944_);
lean_del_object(v___x_2937_);
lean_dec(v_fst_2934_);
lean_dec_ref(v___f_2926_);
lean_dec(v_name_2922_);
lean_dec(v_head_2906_);
lean_del_object(v___x_2904_);
lean_dec(v_head_2902_);
lean_del_object(v___x_2900_);
v___x_3488_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3488_, 0, v___y_3478_);
return v___x_3488_;
}
}
}
}
else
{
lean_object* v_a_3492_; lean_object* v___x_3494_; uint8_t v_isShared_3495_; uint8_t v_isSharedCheck_3499_; 
lean_dec_ref(v___x_2944_);
lean_del_object(v___x_2937_);
lean_dec(v_fst_2934_);
lean_dec_ref(v___f_2926_);
lean_dec(v_importArts_2924_);
lean_dec(v_name_2922_);
lean_dec(v_head_2906_);
lean_del_object(v___x_2904_);
lean_dec(v_head_2902_);
lean_del_object(v___x_2900_);
v_a_3492_ = lean_ctor_get(v___x_3239_, 0);
v_isSharedCheck_3499_ = !lean_is_exclusive(v___x_3239_);
if (v_isSharedCheck_3499_ == 0)
{
v___x_3494_ = v___x_3239_;
v_isShared_3495_ = v_isSharedCheck_3499_;
goto v_resetjp_3493_;
}
else
{
lean_inc(v_a_3492_);
lean_dec(v___x_3239_);
v___x_3494_ = lean_box(0);
v_isShared_3495_ = v_isSharedCheck_3499_;
goto v_resetjp_3493_;
}
v_resetjp_3493_:
{
lean_object* v___x_3497_; 
if (v_isShared_3495_ == 0)
{
v___x_3497_ = v___x_3494_;
goto v_reusejp_3496_;
}
else
{
lean_object* v_reuseFailAlloc_3498_; 
v_reuseFailAlloc_3498_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3498_, 0, v_a_3492_);
v___x_3497_ = v_reuseFailAlloc_3498_;
goto v_reusejp_3496_;
}
v_reusejp_3496_:
{
return v___x_3497_;
}
}
}
v___jp_2945_:
{
lean_object* v___x_2968_; lean_object* v_messages_2969_; lean_object* v_env_2970_; lean_object* v___x_2972_; uint8_t v_isShared_2973_; uint8_t v_isSharedCheck_3055_; 
v___x_2968_ = lean_st_ref_get(v___y_2956_);
lean_dec(v___y_2956_);
v_messages_2969_ = lean_ctor_get(v___x_2968_, 7);
v_env_2970_ = lean_ctor_get(v___x_2968_, 0);
v_isSharedCheck_3055_ = !lean_is_exclusive(v___x_2968_);
if (v_isSharedCheck_3055_ == 0)
{
lean_object* v_unused_3056_; lean_object* v_unused_3057_; lean_object* v_unused_3058_; lean_object* v_unused_3059_; lean_object* v_unused_3060_; lean_object* v_unused_3061_; lean_object* v_unused_3062_; lean_object* v_unused_3063_; 
v_unused_3056_ = lean_ctor_get(v___x_2968_, 9);
lean_dec(v_unused_3056_);
v_unused_3057_ = lean_ctor_get(v___x_2968_, 8);
lean_dec(v_unused_3057_);
v_unused_3058_ = lean_ctor_get(v___x_2968_, 6);
lean_dec(v_unused_3058_);
v_unused_3059_ = lean_ctor_get(v___x_2968_, 5);
lean_dec(v_unused_3059_);
v_unused_3060_ = lean_ctor_get(v___x_2968_, 4);
lean_dec(v_unused_3060_);
v_unused_3061_ = lean_ctor_get(v___x_2968_, 3);
lean_dec(v_unused_3061_);
v_unused_3062_ = lean_ctor_get(v___x_2968_, 2);
lean_dec(v_unused_3062_);
v_unused_3063_ = lean_ctor_get(v___x_2968_, 1);
lean_dec(v_unused_3063_);
v___x_2972_ = v___x_2968_;
v_isShared_2973_ = v_isSharedCheck_3055_;
goto v_resetjp_2971_;
}
else
{
lean_inc(v_messages_2969_);
lean_inc(v_env_2970_);
lean_dec(v___x_2968_);
v___x_2972_ = lean_box(0);
v_isShared_2973_ = v_isSharedCheck_3055_;
goto v_resetjp_2971_;
}
v_resetjp_2971_:
{
lean_object* v_unreported_2974_; lean_object* v___x_2975_; lean_object* v___y_2976_; uint8_t v___y_2977_; 
v_unreported_2974_ = lean_ctor_get(v_messages_2969_, 1);
v___x_2975_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00main_spec__9(v_unreported_2974_, v___x_2975_);
v___y_2976_ = _res.v0;
v___y_2977_ = _res.v1;
}
if (v___y_2977_ == 0)
{
uint8_t v___x_2978_; 
lean_dec(v___y_2976_);
v___x_2978_ = l_Lean_MessageLog_hasErrors(v_messages_2969_);
lean_dec_ref(v_messages_2969_);
if (v___x_2978_ == 0)
{
lean_object* v___x_2979_; lean_object* v___x_2980_; lean_object* v___y_2981_; uint8_t v___y_2982_; 
v___x_2979_ = ((lean_object*)(l_main___closed__13));
lean_inc(v_head_2902_);
v___x_2980_ = l_System_FilePath_addExtension(v_head_2902_, v___x_2979_);
lean_inc_ref(v_env_2970_);
{
struct lean_results_1 _res = l___private_LeanIR_0__mkIRSigData(v_env_2970_);
v___y_2981_ = _res.v0;
v___y_2982_ = _res.v1;
}
if (v___y_2982_ == 0)
{
lean_object* v___y_2983_; uint8_t v___y_2984_; 
lean_inc_ref(v_env_2970_);
{
struct lean_results_1 _res = l___private_LeanIR_0__mkIRData(v_env_2970_);
v___y_2983_ = _res.v0;
v___y_2984_ = _res.v1;
}
if (v___y_2984_ == 0)
{
lean_object* v___x_2985_; lean_object* v___x_2986_; lean_object* v___x_2987_; lean_object* v___x_2989_; 
v___x_2985_ = l_Lean_Environment_mainModule(v_env_2970_);
v___x_2986_ = ((lean_object*)(l_main___closed__15));
v___x_2987_ = l_Lean_Name_append(v___x_2985_, v___x_2986_);
if (v_isShared_2938_ == 0)
{
lean_ctor_set(v___x_2937_, 1, v___y_2981_);
lean_ctor_set(v___x_2937_, 0, v___x_2980_);
v___x_2989_ = v___x_2937_;
goto v_reusejp_2988_;
}
else
{
lean_object* v_reuseFailAlloc_3049_; 
v_reuseFailAlloc_3049_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3049_, 0, v___x_2980_);
lean_ctor_set(v_reuseFailAlloc_3049_, 1, v___y_2981_);
v___x_2989_ = v_reuseFailAlloc_3049_;
goto v_reusejp_2988_;
}
v_reusejp_2988_:
{
lean_object* v___x_2991_; 
lean_inc(v_head_2902_);
if (v_isShared_2905_ == 0)
{
lean_ctor_set_tag(v___x_2904_, 0);
lean_ctor_set(v___x_2904_, 1, v___y_2983_);
v___x_2991_ = v___x_2904_;
goto v_reusejp_2990_;
}
else
{
lean_object* v_reuseFailAlloc_3048_; 
v_reuseFailAlloc_3048_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3048_, 0, v_head_2902_);
lean_ctor_set(v_reuseFailAlloc_3048_, 1, v___y_2983_);
v___x_2991_ = v_reuseFailAlloc_3048_;
goto v_reusejp_2990_;
}
v_reusejp_2990_:
{
lean_object* v___x_2992_; lean_object* v___x_2993_; lean_object* v___x_2994_; lean_object* v___x_2995_; lean_object* v___y_2996_; uint8_t v___y_2997_; 
v___x_2992_ = lean_unsigned_to_nat(2u);
v___x_2993_ = lean_mk_empty_array_with_capacity(v___x_2992_);
v___x_2994_ = lean_array_push(v___x_2993_, v___x_2989_);
v___x_2995_ = lean_array_push(v___x_2994_, v___x_2991_);
{
struct lean_results_1 _res = l_Lean_saveModuleDataParts(v___x_2987_, v___x_2995_);
v___y_2996_ = _res.v0;
v___y_2997_ = _res.v1;
}
lean_dec(v___x_2987_);
if (v___y_2997_ == 0)
{
uint8_t v___x_2998_; lean_object* v___x_2999_; 
lean_dec(v___y_2996_);
v___x_2998_ = 1;
v___x_2999_ = lean_io_prim_handle_mk(v_head_2906_, v___x_2998_);
if (lean_ptr_tag(v___x_2999_) == 0)
{
lean_object* v_a_3000_; lean_object* v___x_3002_; uint8_t v_isShared_3003_; uint8_t v_isSharedCheck_3028_; 
lean_dec(v_head_2906_);
v_a_3000_ = lean_ctor_get(v___x_2999_, 0);
v_isSharedCheck_3028_ = !lean_is_exclusive(v___x_2999_);
if (v_isSharedCheck_3028_ == 0)
{
v___x_3002_ = v___x_2999_;
v_isShared_3003_ = v_isSharedCheck_3028_;
goto v_resetjp_3001_;
}
else
{
lean_inc(v_a_3000_);
lean_dec(v___x_2999_);
v___x_3002_ = lean_box(0);
v_isShared_3003_ = v_isSharedCheck_3028_;
goto v_resetjp_3001_;
}
v_resetjp_3001_:
{
lean_object* v___x_3004_; lean_object* v___x_3005_; uint16_t v___x_3006_; lean_object* v___x_3008_; 
v___x_3004_ = ((lean_object*)(l_main___closed__16));
v___x_3005_ = l_Lean_Core_getMaxHeartbeats(v___y_2960_);
v___x_3006_ = l_Lean_OptionFlags_ofOptions(v___y_2960_);
lean_inc_ref(v___y_2965_);
lean_inc_ref(v___y_2966_);
lean_inc_ref(v___y_2964_);
lean_inc_ref(v___y_2958_);
lean_inc_ref(v___y_2961_);
lean_inc_ref(v___y_2967_);
lean_inc_ref(v___y_2957_);
lean_inc(v___y_2963_);
lean_inc_ref(v_env_2970_);
if (v_isShared_2973_ == 0)
{
lean_ctor_set(v___x_2972_, 9, v___y_2965_);
lean_ctor_set(v___x_2972_, 8, v___y_2966_);
lean_ctor_set(v___x_2972_, 7, v___y_2964_);
lean_ctor_set(v___x_2972_, 6, v___y_2958_);
lean_ctor_set(v___x_2972_, 5, v___y_2961_);
lean_ctor_set(v___x_2972_, 4, v___y_2967_);
lean_ctor_set(v___x_2972_, 3, v___y_2959_);
lean_ctor_set(v___x_2972_, 2, v___y_2957_);
lean_ctor_set(v___x_2972_, 1, v___y_2963_);
v___x_3008_ = v___x_2972_;
goto v_reusejp_3007_;
}
else
{
lean_object* v_reuseFailAlloc_3027_; 
v_reuseFailAlloc_3027_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3027_, 0, v_env_2970_);
lean_ctor_set(v_reuseFailAlloc_3027_, 1, v___y_2963_);
lean_ctor_set(v_reuseFailAlloc_3027_, 2, v___y_2957_);
lean_ctor_set(v_reuseFailAlloc_3027_, 3, v___y_2959_);
lean_ctor_set(v_reuseFailAlloc_3027_, 4, v___y_2967_);
lean_ctor_set(v_reuseFailAlloc_3027_, 5, v___y_2961_);
lean_ctor_set(v_reuseFailAlloc_3027_, 6, v___y_2958_);
lean_ctor_set(v_reuseFailAlloc_3027_, 7, v___y_2964_);
lean_ctor_set(v_reuseFailAlloc_3027_, 8, v___y_2966_);
lean_ctor_set(v_reuseFailAlloc_3027_, 9, v___y_2965_);
v___x_3008_ = v_reuseFailAlloc_3027_;
goto v_reusejp_3007_;
}
v_reusejp_3007_:
{
lean_object* v___x_3009_; lean_object* v___x_3010_; lean_object* v___x_3011_; lean_object* v___x_3012_; lean_object* v___x_3013_; lean_object* v___f_3014_; lean_object* v___y_3015_; uint8_t v___y_3016_; 
v___x_3009_ = lean_box(v___x_3006_);
v___x_3010_ = lean_box(v___y_2946_);
v___x_3011_ = lean_box(v___x_2927_);
v___x_3012_ = lean_box(v___y_2954_);
v___x_3013_ = lean_box(v___x_2978_);
lean_inc_ref(v___y_2950_);
lean_inc_ref(v___y_2949_);
v___f_3014_ = lean_alloc_closure((void*)(l_main___lam__2___boxed), 20, 19);
lean_closure_set(v___f_3014_, 0, v___x_3008_);
lean_closure_set(v___f_3014_, 1, v___y_2949_);
lean_closure_set(v___f_3014_, 2, v___x_3009_);
lean_closure_set(v___f_3014_, 3, v_name_2922_);
lean_closure_set(v___f_3014_, 4, v_a_3000_);
lean_closure_set(v___f_3014_, 5, v___x_3010_);
lean_closure_set(v___f_3014_, 6, v___y_2950_);
lean_closure_set(v___f_3014_, 7, v_head_2902_);
lean_closure_set(v___f_3014_, 8, v___y_2955_);
lean_closure_set(v___f_3014_, 9, v___y_2951_);
lean_closure_set(v___f_3014_, 10, v___y_2952_);
lean_closure_set(v___f_3014_, 11, v___x_3005_);
lean_closure_set(v___f_3014_, 12, v___y_2948_);
lean_closure_set(v___f_3014_, 13, v___y_2947_);
lean_closure_set(v___f_3014_, 14, v___x_2943_);
lean_closure_set(v___f_3014_, 15, v___y_2953_);
lean_closure_set(v___f_3014_, 16, v___x_3011_);
lean_closure_set(v___f_3014_, 17, v___x_3012_);
lean_closure_set(v___f_3014_, 18, v___x_3013_);
{
struct lean_results_1 _res = l_Lean_profileitIOUnsafe___redArg(v___x_3004_, v___x_2944_, v___f_3014_, v___y_2962_);
v___y_3015_ = _res.v0;
v___y_3016_ = _res.v1;
}
lean_dec_ref(v___x_2944_);
if (v___y_3016_ == 0)
{
lean_object* v___x_3017_; uint8_t v___x_3018_; 
lean_dec(v___y_3015_);
v___x_3017_ = lean_display_cumulative_profiling_times();
v___x_3018_ = lean_unbox(v_fst_2934_);
lean_dec(v_fst_2934_);
if (v___x_3018_ == 0)
{
lean_del_object(v___x_3002_);
lean_dec_ref(v_env_2970_);
goto v___jp_2893_;
}
else
{
lean_object* v___y_3019_; uint8_t v___y_3020_; 
{
struct lean_results_1 _res = l_Lean_Environment_displayStats(v_env_2970_);
v___y_3019_ = _res.v0;
v___y_3020_ = _res.v1;
}
lean_dec_ref(v_env_2970_);
if (v___y_3020_ == 0)
{
lean_dec(v___y_3019_);
lean_del_object(v___x_3002_);
goto v___jp_2893_;
}
else
{
lean_object* v___x_3022_; 
if (v_isShared_3003_ == 0)
{
lean_ctor_set_tag(v___x_3002_, 1);
lean_ctor_set(v___x_3002_, 0, v___y_3019_);
v___x_3022_ = v___x_3002_;
goto v_reusejp_3021_;
}
else
{
lean_object* v_reuseFailAlloc_3023_; 
v_reuseFailAlloc_3023_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3023_, 0, v___y_3019_);
v___x_3022_ = v_reuseFailAlloc_3023_;
goto v_reusejp_3021_;
}
v_reusejp_3021_:
{
return v___x_3022_;
}
}
}
}
else
{
lean_object* v___x_3025_; 
lean_dec_ref(v_env_2970_);
lean_dec(v_fst_2934_);
if (v_isShared_3003_ == 0)
{
lean_ctor_set_tag(v___x_3002_, 1);
lean_ctor_set(v___x_3002_, 0, v___y_3015_);
v___x_3025_ = v___x_3002_;
goto v_reusejp_3024_;
}
else
{
lean_object* v_reuseFailAlloc_3026_; 
v_reuseFailAlloc_3026_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3026_, 0, v___y_3015_);
v___x_3025_ = v_reuseFailAlloc_3026_;
goto v_reusejp_3024_;
}
v_reusejp_3024_:
{
return v___x_3025_;
}
}
}
}
}
else
{
lean_object* v___x_3030_; uint8_t v_isShared_3031_; uint8_t v_isSharedCheck_3045_; 
lean_del_object(v___x_2972_);
lean_dec_ref(v_env_2970_);
lean_dec(v___y_2962_);
lean_dec_ref(v___y_2959_);
lean_dec_ref(v___y_2955_);
lean_dec(v___y_2953_);
lean_dec(v___y_2952_);
lean_dec(v___y_2951_);
lean_dec(v___y_2948_);
lean_dec(v___y_2947_);
lean_dec_ref(v___x_2944_);
lean_dec(v_fst_2934_);
lean_dec(v_name_2922_);
lean_dec(v_head_2902_);
v_isSharedCheck_3045_ = !lean_is_exclusive(v___x_2999_);
if (v_isSharedCheck_3045_ == 0)
{
lean_object* v_unused_3046_; 
v_unused_3046_ = lean_ctor_get(v___x_2999_, 0);
lean_dec(v_unused_3046_);
v___x_3030_ = v___x_2999_;
v_isShared_3031_ = v_isSharedCheck_3045_;
goto v_resetjp_3029_;
}
else
{
lean_dec(v___x_2999_);
v___x_3030_ = lean_box(0);
v_isShared_3031_ = v_isSharedCheck_3045_;
goto v_resetjp_3029_;
}
v_resetjp_3029_:
{
lean_object* v___x_3032_; lean_object* v___x_3033_; lean_object* v___x_3034_; lean_object* v___x_3035_; lean_object* v___y_3036_; uint8_t v___y_3037_; 
v___x_3032_ = ((lean_object*)(l_main___closed__17));
v___x_3033_ = lean_string_append(v___x_3032_, v_head_2906_);
lean_dec(v_head_2906_);
v___x_3034_ = ((lean_object*)(l___private_LeanIR_0__setConfigOption___closed__1));
v___x_3035_ = lean_string_append(v___x_3033_, v___x_3034_);
{
struct lean_results_1 _res = l_IO_eprintln___at___00main_spec__8(v___x_3035_);
v___y_3036_ = _res.v0;
v___y_3037_ = _res.v1;
}
if (v___y_3037_ == 0)
{
lean_object* v___x_3038_; lean_object* v___x_3040_; 
lean_dec(v___y_3036_);
v___x_3038_ = l_main___boxed__const__1;
if (v_isShared_3031_ == 0)
{
lean_ctor_set_tag(v___x_3030_, 0);
lean_ctor_set(v___x_3030_, 0, v___x_3038_);
v___x_3040_ = v___x_3030_;
goto v_reusejp_3039_;
}
else
{
lean_object* v_reuseFailAlloc_3041_; 
v_reuseFailAlloc_3041_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3041_, 0, v___x_3038_);
v___x_3040_ = v_reuseFailAlloc_3041_;
goto v_reusejp_3039_;
}
v_reusejp_3039_:
{
return v___x_3040_;
}
}
else
{
lean_object* v___x_3043_; 
if (v_isShared_3031_ == 0)
{
lean_ctor_set(v___x_3030_, 0, v___y_3036_);
v___x_3043_ = v___x_3030_;
goto v_reusejp_3042_;
}
else
{
lean_object* v_reuseFailAlloc_3044_; 
v_reuseFailAlloc_3044_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3044_, 0, v___y_3036_);
v___x_3043_ = v_reuseFailAlloc_3044_;
goto v_reusejp_3042_;
}
v_reusejp_3042_:
{
return v___x_3043_;
}
}
}
}
}
else
{
lean_object* v___x_3047_; 
lean_del_object(v___x_2972_);
lean_dec_ref(v_env_2970_);
lean_dec(v___y_2962_);
lean_dec_ref(v___y_2959_);
lean_dec_ref(v___y_2955_);
lean_dec(v___y_2953_);
lean_dec(v___y_2952_);
lean_dec(v___y_2951_);
lean_dec(v___y_2948_);
lean_dec(v___y_2947_);
lean_dec_ref(v___x_2944_);
lean_dec(v_fst_2934_);
lean_dec(v_name_2922_);
lean_dec(v_head_2906_);
lean_dec(v_head_2902_);
v___x_3047_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3047_, 0, v___y_2996_);
return v___x_3047_;
}
}
}
}
else
{
lean_object* v___x_3050_; 
lean_dec(v___y_2981_);
lean_dec_ref(v___x_2980_);
lean_del_object(v___x_2972_);
lean_dec_ref(v_env_2970_);
lean_dec(v___y_2962_);
lean_dec_ref(v___y_2959_);
lean_dec_ref(v___y_2955_);
lean_dec(v___y_2953_);
lean_dec(v___y_2952_);
lean_dec(v___y_2951_);
lean_dec(v___y_2948_);
lean_dec(v___y_2947_);
lean_dec_ref(v___x_2944_);
lean_del_object(v___x_2937_);
lean_dec(v_fst_2934_);
lean_dec(v_name_2922_);
lean_dec(v_head_2906_);
lean_del_object(v___x_2904_);
lean_dec(v_head_2902_);
v___x_3050_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3050_, 0, v___y_2983_);
return v___x_3050_;
}
}
else
{
lean_object* v___x_3051_; 
lean_dec_ref(v___x_2980_);
lean_del_object(v___x_2972_);
lean_dec_ref(v_env_2970_);
lean_dec(v___y_2962_);
lean_dec_ref(v___y_2959_);
lean_dec_ref(v___y_2955_);
lean_dec(v___y_2953_);
lean_dec(v___y_2952_);
lean_dec(v___y_2951_);
lean_dec(v___y_2948_);
lean_dec(v___y_2947_);
lean_dec_ref(v___x_2944_);
lean_del_object(v___x_2937_);
lean_dec(v_fst_2934_);
lean_dec(v_name_2922_);
lean_dec(v_head_2906_);
lean_del_object(v___x_2904_);
lean_dec(v_head_2902_);
v___x_3051_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3051_, 0, v___y_2981_);
return v___x_3051_;
}
}
else
{
lean_object* v___x_3052_; lean_object* v___x_3053_; 
lean_del_object(v___x_2972_);
lean_dec_ref(v_env_2970_);
lean_dec(v___y_2962_);
lean_dec_ref(v___y_2959_);
lean_dec_ref(v___y_2955_);
lean_dec(v___y_2953_);
lean_dec(v___y_2952_);
lean_dec(v___y_2951_);
lean_dec(v___y_2948_);
lean_dec(v___y_2947_);
lean_dec_ref(v___x_2944_);
lean_del_object(v___x_2937_);
lean_dec(v_fst_2934_);
lean_dec(v_name_2922_);
lean_dec(v_head_2906_);
lean_del_object(v___x_2904_);
lean_dec(v_head_2902_);
v___x_3052_ = l_main___boxed__const__1;
v___x_3053_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3053_, 0, v___x_3052_);
return v___x_3053_;
}
}
else
{
lean_object* v___x_3054_; 
lean_del_object(v___x_2972_);
lean_dec_ref(v_env_2970_);
lean_dec_ref(v_messages_2969_);
lean_dec(v___y_2962_);
lean_dec_ref(v___y_2959_);
lean_dec_ref(v___y_2955_);
lean_dec(v___y_2953_);
lean_dec(v___y_2952_);
lean_dec(v___y_2951_);
lean_dec(v___y_2948_);
lean_dec(v___y_2947_);
lean_dec_ref(v___x_2944_);
lean_del_object(v___x_2937_);
lean_dec(v_fst_2934_);
lean_dec(v_name_2922_);
lean_dec(v_head_2906_);
lean_del_object(v___x_2904_);
lean_dec(v_head_2902_);
v___x_3054_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3054_, 0, v___y_2976_);
return v___x_3054_;
}
}
}
v___jp_3064_:
{
lean_object* v___x_3099_; lean_object* v___x_3100_; lean_object* v___x_3101_; size_t v_sz_3102_; size_t v___x_3103_; lean_object* v___y_3104_; uint8_t v___y_3105_; 
lean_inc_ref(v___y_3079_);
v___x_3099_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_3099_, 0, v___y_3098_);
lean_ctor_set(v___x_3099_, 1, v_nextMacroScope_3089_);
lean_ctor_set(v___x_3099_, 2, v_ngen_3090_);
lean_ctor_set(v___x_3099_, 3, v_auxDeclNGen_3091_);
lean_ctor_set(v___x_3099_, 4, v_traceState_3092_);
lean_ctor_set(v___x_3099_, 5, v___y_3079_);
lean_ctor_set(v___x_3099_, 6, v_recordedDeps_3093_);
lean_ctor_set(v___x_3099_, 7, v_messages_3094_);
lean_ctor_set(v___x_3099_, 8, v_infoState_3095_);
lean_ctor_set(v___x_3099_, 9, v_snapshotTasks_3096_);
v___x_3100_ = lean_st_ref_put(v___y_3075_, v___x_3099_);
v___x_3101_ = lean_box(0);
v_sz_3102_ = lean_array_size(v___y_3085_);
v___x_3103_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__14(v___y_3085_, v_sz_3102_, v___x_3103_, v___x_3101_, v___y_3080_, v___y_3075_);
v___y_3104_ = _res.v0;
v___y_3105_ = _res.v1;
}
lean_dec_ref(v___y_3085_);
if (v___y_3105_ == 0)
{
lean_dec(v___y_3104_);
lean_dec_ref(v___y_3080_);
lean_dec(v___y_3075_);
v___y_2946_ = v___y_3065_;
v___y_2947_ = v___y_3066_;
v___y_2948_ = v___y_3067_;
v___y_2949_ = v___y_3068_;
v___y_2950_ = v___y_3069_;
v___y_2951_ = v___y_3070_;
v___y_2952_ = v___y_3071_;
v___y_2953_ = v___y_3072_;
v___y_2954_ = v___y_3074_;
v___y_2955_ = v___y_3073_;
v___y_2956_ = v___y_3084_;
v___y_2957_ = v___y_3076_;
v___y_2958_ = v___y_3077_;
v___y_2959_ = v___y_3078_;
v___y_2960_ = v___y_3086_;
v___y_2961_ = v___y_3079_;
v___y_2962_ = v___y_3087_;
v___y_2963_ = v___y_3088_;
v___y_2964_ = v___y_3081_;
v___y_2965_ = v___y_3083_;
v___y_2966_ = v___y_3082_;
v___y_2967_ = v___y_3097_;
goto v___jp_2945_;
}
else
{
uint8_t v___x_3106_; 
v___x_3106_ = l_Lean_Exception_isInterrupt(v___y_3104_);
if (v___x_3106_ == 0)
{
lean_object* v___x_3107_; lean_object* v___y_3108_; uint8_t v___y_3109_; 
v___x_3107_ = l_Lean_Exception_toMessageData(v___y_3104_);
lean_dec(v___y_3104_);
{
struct lean_results_1 _res = l_Lean_logError___at___00main_spec__15(v___x_3107_, v___y_3080_, v___y_3075_);
v___y_3108_ = _res.v0;
v___y_3109_ = _res.v1;
}
lean_dec(v___y_3075_);
lean_dec_ref(v___y_3080_);
lean_dec(v___y_3108_);
if (v___y_3109_ == 0)
{
v___y_2946_ = v___y_3065_;
v___y_2947_ = v___y_3066_;
v___y_2948_ = v___y_3067_;
v___y_2949_ = v___y_3068_;
v___y_2950_ = v___y_3069_;
v___y_2951_ = v___y_3070_;
v___y_2952_ = v___y_3071_;
v___y_2953_ = v___y_3072_;
v___y_2954_ = v___y_3074_;
v___y_2955_ = v___y_3073_;
v___y_2956_ = v___y_3084_;
v___y_2957_ = v___y_3076_;
v___y_2958_ = v___y_3077_;
v___y_2959_ = v___y_3078_;
v___y_2960_ = v___y_3086_;
v___y_2961_ = v___y_3079_;
v___y_2962_ = v___y_3087_;
v___y_2963_ = v___y_3088_;
v___y_2964_ = v___y_3081_;
v___y_2965_ = v___y_3083_;
v___y_2966_ = v___y_3082_;
v___y_2967_ = v___y_3097_;
goto v___jp_2945_;
}
else
{
lean_object* v___x_3110_; lean_object* v___x_3111_; 
lean_dec(v___y_3087_);
lean_dec(v___y_3084_);
lean_dec_ref(v___y_3078_);
lean_dec_ref(v___y_3073_);
lean_dec(v___y_3072_);
lean_dec(v___y_3071_);
lean_dec(v___y_3070_);
lean_dec(v___y_3067_);
lean_dec(v___y_3066_);
lean_dec_ref(v___x_2944_);
lean_del_object(v___x_2937_);
lean_dec(v_fst_2934_);
lean_dec(v_name_2922_);
lean_dec(v_head_2906_);
lean_del_object(v___x_2904_);
lean_dec(v_head_2902_);
v___x_3110_ = lean_obj_once(&l_main___closed__21, &l_main___closed__21_once, _init_l_main___closed__21);
{
struct lean_results_1 _res = l_panic___at___00main_spec__7(v___x_3110_);
v___x_3111_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3111_, 0, _res.v0);
}
return v___x_3111_;
}
}
else
{
lean_dec(v___y_3104_);
lean_dec_ref(v___y_3080_);
lean_dec(v___y_3075_);
v___y_2946_ = v___y_3065_;
v___y_2947_ = v___y_3066_;
v___y_2948_ = v___y_3067_;
v___y_2949_ = v___y_3068_;
v___y_2950_ = v___y_3069_;
v___y_2951_ = v___y_3070_;
v___y_2952_ = v___y_3071_;
v___y_2953_ = v___y_3072_;
v___y_2954_ = v___y_3074_;
v___y_2955_ = v___y_3073_;
v___y_2956_ = v___y_3084_;
v___y_2957_ = v___y_3076_;
v___y_2958_ = v___y_3077_;
v___y_2959_ = v___y_3078_;
v___y_2960_ = v___y_3086_;
v___y_2961_ = v___y_3079_;
v___y_2962_ = v___y_3087_;
v___y_2963_ = v___y_3088_;
v___y_2964_ = v___y_3081_;
v___y_2965_ = v___y_3083_;
v___y_2966_ = v___y_3082_;
v___y_2967_ = v___y_3097_;
goto v___jp_2945_;
}
}
}
v___jp_3112_:
{
lean_object* v___x_3154_; lean_object* v___x_3155_; lean_object* v___x_3156_; lean_object* v___x_3157_; lean_object* v___x_3158_; lean_object* v_env_3159_; lean_object* v_nextMacroScope_3160_; lean_object* v_ngen_3161_; lean_object* v_auxDeclNGen_3162_; lean_object* v_traceState_3163_; lean_object* v_recordedDeps_3164_; lean_object* v_messages_3165_; lean_object* v_infoState_3166_; lean_object* v_snapshotTasks_3167_; lean_object* v___x_3168_; uint8_t v___x_3169_; 
v___x_3154_ = l_Lean_maxRecDepth;
v___x_3155_ = l_Lean_Option_get___at___00main_spec__10(v___x_2944_, v___x_3154_);
lean_inc_ref(v___x_2944_);
v___x_3156_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_3156_, 0, v_fileName_3138_);
lean_ctor_set(v___x_3156_, 1, v_fileMap_3139_);
lean_ctor_set(v___x_3156_, 2, v___x_2944_);
lean_ctor_set(v___x_3156_, 3, v___x_3155_);
lean_ctor_set(v___x_3156_, 4, v_currNamespace_3140_);
lean_ctor_set(v___x_3156_, 5, v_openDecls_3141_);
lean_ctor_set(v___x_3156_, 6, v_initHeartbeats_3142_);
lean_ctor_set(v___x_3156_, 7, v_maxHeartbeats_3143_);
lean_ctor_set(v___x_3156_, 8, v_quotContext_3144_);
lean_ctor_set(v___x_3156_, 9, v_currMacroScope_3145_);
lean_ctor_set(v___x_3156_, 10, v_cancelTk_x3f_3146_);
lean_ctor_set(v___x_3156_, 11, v_inheritedTraceOptions_3147_);
v___x_3157_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_3157_, 0, v___x_3156_);
lean_ctor_set(v___x_3157_, 1, v_currRecDepth_3148_);
lean_ctor_set(v___x_3157_, 2, v_ref_3149_);
lean_ctor_set_uint16(v___x_3157_, sizeof(void*)*3, v___y_3136_);
lean_ctor_set_uint8(v___x_3157_, sizeof(void*)*3 + 2, v_suppressElabErrors_3150_);
lean_ctor_set_uint8(v___x_3157_, sizeof(void*)*3 + 3, v_checkDeprecated_3151_);
lean_ctor_set_uint8(v___x_3157_, sizeof(void*)*3 + 4, v_isRecordingDeps_3152_);
v___x_3158_ = lean_st_ref_take(v___y_3153_);
v_env_3159_ = lean_ctor_get(v___x_3158_, 0);
lean_inc_ref(v_env_3159_);
v_nextMacroScope_3160_ = lean_ctor_get(v___x_3158_, 1);
lean_inc(v_nextMacroScope_3160_);
v_ngen_3161_ = lean_ctor_get(v___x_3158_, 2);
lean_inc_ref(v_ngen_3161_);
v_auxDeclNGen_3162_ = lean_ctor_get(v___x_3158_, 3);
lean_inc_ref(v_auxDeclNGen_3162_);
v_traceState_3163_ = lean_ctor_get(v___x_3158_, 4);
lean_inc_ref(v_traceState_3163_);
v_recordedDeps_3164_ = lean_ctor_get(v___x_3158_, 6);
lean_inc_ref(v_recordedDeps_3164_);
v_messages_3165_ = lean_ctor_get(v___x_3158_, 7);
lean_inc_ref(v_messages_3165_);
v_infoState_3166_ = lean_ctor_get(v___x_3158_, 8);
lean_inc_ref(v_infoState_3166_);
v_snapshotTasks_3167_ = lean_ctor_get(v___x_3158_, 9);
lean_inc_ref(v_snapshotTasks_3167_);
lean_dec(v___x_3158_);
v___x_3168_ = lean_array_get_size(v___y_3132_);
v___x_3169_ = lean_nat_dec_lt(v___x_2943_, v___x_3168_);
if (v___x_3169_ == 0)
{
lean_object* v___x_3170_; 
lean_inc_ref(v___y_3123_);
v___x_3170_ = l_Lean_SimplePersistentEnvExtension_setState___redArg(v___y_3123_, v_env_3159_, v___x_2918_);
v___y_3065_ = v___y_3113_;
v___y_3066_ = v___y_3114_;
v___y_3067_ = v___y_3115_;
v___y_3068_ = v___y_3116_;
v___y_3069_ = v___y_3117_;
v___y_3070_ = v___y_3118_;
v___y_3071_ = v___y_3119_;
v___y_3072_ = v___y_3120_;
v___y_3073_ = v___y_3122_;
v___y_3074_ = v___y_3121_;
v___y_3075_ = v___y_3153_;
v___y_3076_ = v___y_3124_;
v___y_3077_ = v___y_3125_;
v___y_3078_ = v___y_3126_;
v___y_3079_ = v___y_3127_;
v___y_3080_ = v___x_3157_;
v___y_3081_ = v___y_3128_;
v___y_3082_ = v___y_3129_;
v___y_3083_ = v___y_3130_;
v___y_3084_ = v___y_3131_;
v___y_3085_ = v___y_3132_;
v___y_3086_ = v___y_3133_;
v___y_3087_ = v___y_3134_;
v___y_3088_ = v___y_3135_;
v_nextMacroScope_3089_ = v_nextMacroScope_3160_;
v_ngen_3090_ = v_ngen_3161_;
v_auxDeclNGen_3091_ = v_auxDeclNGen_3162_;
v_traceState_3092_ = v_traceState_3163_;
v_recordedDeps_3093_ = v_recordedDeps_3164_;
v_messages_3094_ = v_messages_3165_;
v_infoState_3095_ = v_infoState_3166_;
v_snapshotTasks_3096_ = v_snapshotTasks_3167_;
v___y_3097_ = v___y_3137_;
v___y_3098_ = v___x_3170_;
goto v___jp_3064_;
}
else
{
size_t v___x_3171_; size_t v___x_3172_; lean_object* v___x_3173_; lean_object* v___x_3174_; 
v___x_3171_ = ((size_t)0ULL);
v___x_3172_ = lean_usize_of_nat(v___x_3168_);
v___x_3173_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__16(v___y_3132_, v___x_3171_, v___x_3172_, v___x_2918_);
lean_inc_ref(v___y_3123_);
v___x_3174_ = l_Lean_SimplePersistentEnvExtension_setState___redArg(v___y_3123_, v_env_3159_, v___x_3173_);
v___y_3065_ = v___y_3113_;
v___y_3066_ = v___y_3114_;
v___y_3067_ = v___y_3115_;
v___y_3068_ = v___y_3116_;
v___y_3069_ = v___y_3117_;
v___y_3070_ = v___y_3118_;
v___y_3071_ = v___y_3119_;
v___y_3072_ = v___y_3120_;
v___y_3073_ = v___y_3122_;
v___y_3074_ = v___y_3121_;
v___y_3075_ = v___y_3153_;
v___y_3076_ = v___y_3124_;
v___y_3077_ = v___y_3125_;
v___y_3078_ = v___y_3126_;
v___y_3079_ = v___y_3127_;
v___y_3080_ = v___x_3157_;
v___y_3081_ = v___y_3128_;
v___y_3082_ = v___y_3129_;
v___y_3083_ = v___y_3130_;
v___y_3084_ = v___y_3131_;
v___y_3085_ = v___y_3132_;
v___y_3086_ = v___y_3133_;
v___y_3087_ = v___y_3134_;
v___y_3088_ = v___y_3135_;
v_nextMacroScope_3089_ = v_nextMacroScope_3160_;
v_ngen_3090_ = v_ngen_3161_;
v_auxDeclNGen_3091_ = v_auxDeclNGen_3162_;
v_traceState_3092_ = v_traceState_3163_;
v_recordedDeps_3093_ = v_recordedDeps_3164_;
v_messages_3094_ = v_messages_3165_;
v_infoState_3095_ = v_infoState_3166_;
v_snapshotTasks_3096_ = v_snapshotTasks_3167_;
v___y_3097_ = v___y_3137_;
v___y_3098_ = v___x_3174_;
goto v___jp_3064_;
}
}
v___jp_3175_:
{
lean_object* v___x_3203_; lean_object* v_env_3204_; lean_object* v_nextMacroScope_3205_; lean_object* v_ngen_3206_; lean_object* v_auxDeclNGen_3207_; lean_object* v_traceState_3208_; lean_object* v_recordedDeps_3209_; lean_object* v_messages_3210_; lean_object* v_infoState_3211_; lean_object* v_snapshotTasks_3212_; lean_object* v___x_3214_; uint8_t v_isShared_3215_; uint8_t v_isSharedCheck_3237_; 
v___x_3203_ = lean_st_ref_take(v___y_3196_);
v_env_3204_ = lean_ctor_get(v___x_3203_, 0);
v_nextMacroScope_3205_ = lean_ctor_get(v___x_3203_, 1);
v_ngen_3206_ = lean_ctor_get(v___x_3203_, 2);
v_auxDeclNGen_3207_ = lean_ctor_get(v___x_3203_, 3);
v_traceState_3208_ = lean_ctor_get(v___x_3203_, 4);
v_recordedDeps_3209_ = lean_ctor_get(v___x_3203_, 6);
v_messages_3210_ = lean_ctor_get(v___x_3203_, 7);
v_infoState_3211_ = lean_ctor_get(v___x_3203_, 8);
v_snapshotTasks_3212_ = lean_ctor_get(v___x_3203_, 9);
v_isSharedCheck_3237_ = !lean_is_exclusive(v___x_3203_);
if (v_isSharedCheck_3237_ == 0)
{
lean_object* v_unused_3238_; 
v_unused_3238_ = lean_ctor_get(v___x_3203_, 5);
lean_dec(v_unused_3238_);
v___x_3214_ = v___x_3203_;
v_isShared_3215_ = v_isSharedCheck_3237_;
goto v_resetjp_3213_;
}
else
{
lean_inc(v_snapshotTasks_3212_);
lean_inc(v_infoState_3211_);
lean_inc(v_messages_3210_);
lean_inc(v_recordedDeps_3209_);
lean_inc(v_traceState_3208_);
lean_inc(v_auxDeclNGen_3207_);
lean_inc(v_ngen_3206_);
lean_inc(v_nextMacroScope_3205_);
lean_inc(v_env_3204_);
lean_dec(v___x_3203_);
v___x_3214_ = lean_box(0);
v_isShared_3215_ = v_isSharedCheck_3237_;
goto v_resetjp_3213_;
}
v_resetjp_3213_:
{
lean_object* v___x_3216_; lean_object* v___x_3218_; 
v___x_3216_ = l_Lean_Kernel_enableDiag(v_env_3204_, v___y_3190_);
lean_inc_ref(v___y_3192_);
if (v_isShared_3215_ == 0)
{
lean_ctor_set(v___x_3214_, 5, v___y_3192_);
lean_ctor_set(v___x_3214_, 0, v___x_3216_);
v___x_3218_ = v___x_3214_;
goto v_reusejp_3217_;
}
else
{
lean_object* v_reuseFailAlloc_3236_; 
v_reuseFailAlloc_3236_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3236_, 0, v___x_3216_);
lean_ctor_set(v_reuseFailAlloc_3236_, 1, v_nextMacroScope_3205_);
lean_ctor_set(v_reuseFailAlloc_3236_, 2, v_ngen_3206_);
lean_ctor_set(v_reuseFailAlloc_3236_, 3, v_auxDeclNGen_3207_);
lean_ctor_set(v_reuseFailAlloc_3236_, 4, v_traceState_3208_);
lean_ctor_set(v_reuseFailAlloc_3236_, 5, v___y_3192_);
lean_ctor_set(v_reuseFailAlloc_3236_, 6, v_recordedDeps_3209_);
lean_ctor_set(v_reuseFailAlloc_3236_, 7, v_messages_3210_);
lean_ctor_set(v_reuseFailAlloc_3236_, 8, v_infoState_3211_);
lean_ctor_set(v_reuseFailAlloc_3236_, 9, v_snapshotTasks_3212_);
v___x_3218_ = v_reuseFailAlloc_3236_;
goto v_reusejp_3217_;
}
v_reusejp_3217_:
{
lean_object* v___x_3219_; lean_object* v_toCold_3220_; lean_object* v_currRecDepth_3221_; lean_object* v_ref_3222_; uint8_t v_suppressElabErrors_3223_; uint8_t v_checkDeprecated_3224_; uint8_t v_isRecordingDeps_3225_; lean_object* v_fileName_3226_; lean_object* v_fileMap_3227_; lean_object* v_currNamespace_3228_; lean_object* v_openDecls_3229_; lean_object* v_initHeartbeats_3230_; lean_object* v_maxHeartbeats_3231_; lean_object* v_quotContext_3232_; lean_object* v_currMacroScope_3233_; lean_object* v_cancelTk_x3f_3234_; lean_object* v_inheritedTraceOptions_3235_; 
v___x_3219_ = lean_st_ref_put(v___y_3196_, v___x_3218_);
v_toCold_3220_ = lean_ctor_get(v___y_3188_, 0);
lean_inc_ref(v_toCold_3220_);
v_currRecDepth_3221_ = lean_ctor_get(v___y_3188_, 1);
lean_inc(v_currRecDepth_3221_);
v_ref_3222_ = lean_ctor_get(v___y_3188_, 2);
lean_inc(v_ref_3222_);
v_suppressElabErrors_3223_ = lean_ctor_get_uint8(v___y_3188_, sizeof(void*)*3 + 2);
v_checkDeprecated_3224_ = lean_ctor_get_uint8(v___y_3188_, sizeof(void*)*3 + 3);
v_isRecordingDeps_3225_ = lean_ctor_get_uint8(v___y_3188_, sizeof(void*)*3 + 4);
lean_dec_ref(v___y_3188_);
v_fileName_3226_ = lean_ctor_get(v_toCold_3220_, 0);
lean_inc_ref(v_fileName_3226_);
v_fileMap_3227_ = lean_ctor_get(v_toCold_3220_, 1);
lean_inc_ref(v_fileMap_3227_);
v_currNamespace_3228_ = lean_ctor_get(v_toCold_3220_, 4);
lean_inc(v_currNamespace_3228_);
v_openDecls_3229_ = lean_ctor_get(v_toCold_3220_, 5);
lean_inc(v_openDecls_3229_);
v_initHeartbeats_3230_ = lean_ctor_get(v_toCold_3220_, 6);
lean_inc(v_initHeartbeats_3230_);
v_maxHeartbeats_3231_ = lean_ctor_get(v_toCold_3220_, 7);
lean_inc(v_maxHeartbeats_3231_);
v_quotContext_3232_ = lean_ctor_get(v_toCold_3220_, 8);
lean_inc(v_quotContext_3232_);
v_currMacroScope_3233_ = lean_ctor_get(v_toCold_3220_, 9);
lean_inc(v_currMacroScope_3233_);
v_cancelTk_x3f_3234_ = lean_ctor_get(v_toCold_3220_, 10);
lean_inc(v_cancelTk_x3f_3234_);
v_inheritedTraceOptions_3235_ = lean_ctor_get(v_toCold_3220_, 11);
lean_inc_ref(v_inheritedTraceOptions_3235_);
lean_dec_ref(v_toCold_3220_);
lean_inc(v___y_3196_);
v___y_3113_ = v___y_3176_;
v___y_3114_ = v___y_3177_;
v___y_3115_ = v___y_3178_;
v___y_3116_ = v___y_3179_;
v___y_3117_ = v___y_3180_;
v___y_3118_ = v___y_3181_;
v___y_3119_ = v___y_3182_;
v___y_3120_ = v___y_3183_;
v___y_3121_ = v___y_3185_;
v___y_3122_ = v___y_3184_;
v___y_3123_ = v___y_3186_;
v___y_3124_ = v___y_3187_;
v___y_3125_ = v___y_3189_;
v___y_3126_ = v___y_3191_;
v___y_3127_ = v___y_3192_;
v___y_3128_ = v___y_3193_;
v___y_3129_ = v___y_3194_;
v___y_3130_ = v___y_3195_;
v___y_3131_ = v___y_3196_;
v___y_3132_ = v___y_3197_;
v___y_3133_ = v___y_3198_;
v___y_3134_ = v___y_3200_;
v___y_3135_ = v___y_3199_;
v___y_3136_ = v___y_3201_;
v___y_3137_ = v___y_3202_;
v_fileName_3138_ = v_fileName_3226_;
v_fileMap_3139_ = v_fileMap_3227_;
v_currNamespace_3140_ = v_currNamespace_3228_;
v_openDecls_3141_ = v_openDecls_3229_;
v_initHeartbeats_3142_ = v_initHeartbeats_3230_;
v_maxHeartbeats_3143_ = v_maxHeartbeats_3231_;
v_quotContext_3144_ = v_quotContext_3232_;
v_currMacroScope_3145_ = v_currMacroScope_3233_;
v_cancelTk_x3f_3146_ = v_cancelTk_x3f_3234_;
v_inheritedTraceOptions_3147_ = v_inheritedTraceOptions_3235_;
v_currRecDepth_3148_ = v_currRecDepth_3221_;
v_ref_3149_ = v_ref_3222_;
v_suppressElabErrors_3150_ = v_suppressElabErrors_3223_;
v_checkDeprecated_3151_ = v_checkDeprecated_3224_;
v_isRecordingDeps_3152_ = v_isRecordingDeps_3225_;
v___y_3153_ = v___y_3196_;
goto v___jp_3112_;
}
}
}
}
}
else
{
lean_object* v___x_3501_; 
lean_dec_ref(v___f_2926_);
lean_dec(v_importArts_2924_);
lean_dec(v_name_2922_);
lean_dec(v_head_2906_);
lean_del_object(v___x_2904_);
lean_dec(v_head_2902_);
lean_del_object(v___x_2900_);
v___x_3501_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3501_, 0, v___y_2932_);
return v___x_3501_;
}
}
}
else
{
lean_object* v___x_3503_; 
lean_del_object(v___x_2909_);
lean_dec(v_tail_2907_);
lean_dec(v_head_2906_);
lean_del_object(v___x_2904_);
lean_dec(v_head_2902_);
lean_del_object(v___x_2900_);
v___x_3503_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3503_, 0, v___y_2920_);
return v___x_3503_;
}
}
}
}
}
else
{
lean_dec_ref_known(v_tail_2896_, 2);
lean_dec(v_tail_2897_);
lean_dec_ref_known(v_args_2884_, 2);
goto v___jp_2886_;
}
}
else
{
lean_dec(v_tail_2896_);
lean_dec_ref_known(v_args_2884_, 2);
goto v___jp_2886_;
}
}
else
{
lean_dec(v_args_2884_);
goto v___jp_2886_;
}
v___jp_2886_:
{
lean_object* v___x_2887_; lean_object* v___y_2888_; uint8_t v___y_2889_; 
v___x_2887_ = ((lean_object*)(l_main___closed__0));
{
struct lean_results_1 _res = l_IO_println___at___00main_spec__1(v___x_2887_);
v___y_2888_ = _res.v0;
v___y_2889_ = _res.v1;
}
if (v___y_2889_ == 0)
{
lean_object* v___x_2890_; lean_object* v___x_2891_; 
lean_dec(v___y_2888_);
v___x_2890_ = l_main___boxed__const__1;
v___x_2891_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2891_, 0, v___x_2890_);
return v___x_2891_;
}
else
{
lean_object* v___x_2892_; 
v___x_2892_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2892_, 0, v___y_2888_);
return v___x_2892_;
}
}
v___jp_2893_:
{
lean_object* v___x_2894_; lean_object* v___x_2895_; 
v___x_2894_ = l_main___boxed__const__2;
v___x_2895_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2895_, 0, v___x_2894_);
return v___x_2895_;
}
}
}
LEAN_EXPORT lean_object* l_main___boxed(lean_object* v_args_3509_, lean_object* v_a_3510_){
_start:
{
lean_object* v_res_3511_; 
v_res_3511_ = _lean_main(v_args_3509_);
return v_res_3511_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00main_spec__2(lean_object* v_as_3512_, lean_object* v_as_x27_3513_, lean_object* v_b_3514_, lean_object* v_a_3515_){
_start:
{
return l_List_forIn_x27_loop___at___00main_spec__2___redArg(v_as_x27_3513_, v_b_3514_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__2___boxed(lean_object* v_as_3519_, lean_object* v_as_x27_3520_, lean_object* v_b_3521_, lean_object* v_a_3522_, lean_object* v___y_3523_){
_start:
{
lean_object* v_res_3524_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00main_spec__2(v_as_3519_, v_as_x27_3520_, v_b_3521_, v_a_3522_);
v_res_3524_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3524_, 0, _res.v0);
}
lean_dec(v_as_x27_3520_);
lean_dec(v_as_3519_);
return v_res_3524_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21(lean_object* v___y_3525_, lean_object* v___y_3526_){
_start:
{
return l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg(v___y_3526_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___boxed(lean_object* v___y_3530_, lean_object* v___y_3531_, lean_object* v___y_3532_){
_start:
{
lean_object* v_res_3533_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21(v___y_3530_, v___y_3531_);
v_res_3533_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3533_, 0, _res.v0);
}
lean_dec(v___y_3531_);
lean_dec_ref(v___y_3530_);
return v_res_3533_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00main_spec__17(lean_object* v_00_u03b2_3534_, lean_object* v_x_3535_, lean_object* v_x_3536_, lean_object* v_x_3537_){
_start:
{
lean_object* v___x_3538_; 
v___x_3538_ = l_Lean_PersistentHashMap_insert___at___00main_spec__17___redArg(v_x_3535_, v_x_3536_, v_x_3537_);
return v___x_3538_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00main_spec__6_spec__9(lean_object* v_00_u03b2_3539_, lean_object* v_a_3540_, lean_object* v_x_3541_){
_start:
{
uint8_t v___x_3542_; 
v___x_3542_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00main_spec__6_spec__9___redArg(v_a_3540_, v_x_3541_);
return v___x_3542_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00main_spec__6_spec__9___boxed(lean_object* v_00_u03b2_3543_, lean_object* v_a_3544_, lean_object* v_x_3545_){
_start:
{
uint8_t v_res_3546_; lean_object* v_r_3547_; 
v_res_3546_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00main_spec__6_spec__9(v_00_u03b2_3543_, v_a_3544_, v_x_3545_);
lean_dec(v_x_3545_);
lean_dec(v_a_3544_);
v_r_3547_ = lean_box(v_res_3546_);
return v_r_3547_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22(lean_object* v_00_u03b2_3548_, lean_object* v_m_3549_, lean_object* v_a_3550_, lean_object* v_fallback_3551_){
_start:
{
lean_object* v___x_3552_; 
v___x_3552_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22___redArg(v_m_3549_, v_a_3550_, v_fallback_3551_);
return v___x_3552_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22___boxed(lean_object* v_00_u03b2_3553_, lean_object* v_m_3554_, lean_object* v_a_3555_, lean_object* v_fallback_3556_){
_start:
{
lean_object* v_res_3557_; 
v_res_3557_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22(v_00_u03b2_3553_, v_m_3554_, v_a_3555_, v_fallback_3556_);
lean_dec(v_fallback_3556_);
lean_dec_ref(v_a_3555_);
lean_dec_ref(v_m_3554_);
return v_res_3557_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23(lean_object* v_00_u03b2_3558_, lean_object* v_m_3559_, lean_object* v_a_3560_, lean_object* v_b_3561_){
_start:
{
lean_object* v___x_3562_; 
v___x_3562_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23___redArg(v_m_3559_, v_a_3560_, v_b_3561_);
return v___x_3562_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26(lean_object* v_n_3563_, lean_object* v_as_3564_, size_t v_lo_3565_, size_t v_hi_3566_, size_t v_i_3567_, size_t v_k_3568_, lean_object* v_hli_3569_, lean_object* v_hik_3570_, lean_object* v_hkh_3571_, lean_object* v_hhn_3572_){
_start:
{
lean_object* v___x_3573_; 
v___x_3573_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26___redArg(v_as_3564_, v_lo_3565_, v_hi_3566_, v_i_3567_, v_k_3568_);
return v___x_3573_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26___boxed(lean_object* v_n_3574_, lean_object* v_as_3575_, lean_object* v_lo_3576_, lean_object* v_hi_3577_, lean_object* v_i_3578_, lean_object* v_k_3579_, lean_object* v_hli_3580_, lean_object* v_hik_3581_, lean_object* v_hkh_3582_, lean_object* v_hhn_3583_){
_start:
{
size_t v_lo_boxed_3584_; size_t v_hi_boxed_3585_; size_t v_i_boxed_3586_; size_t v_k_boxed_3587_; lean_object* v_res_3588_; 
v_lo_boxed_3584_ = lean_unbox_usize(v_lo_3576_);
lean_dec(v_lo_3576_);
v_hi_boxed_3585_ = lean_unbox_usize(v_hi_3577_);
lean_dec(v_hi_3577_);
v_i_boxed_3586_ = lean_unbox_usize(v_i_3578_);
lean_dec(v_i_3578_);
v_k_boxed_3587_ = lean_unbox_usize(v_k_3579_);
lean_dec(v_k_3579_);
v_res_3588_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26(v_n_3574_, v_as_3575_, v_lo_boxed_3584_, v_hi_boxed_3585_, v_i_boxed_3586_, v_k_boxed_3587_, v_hli_3580_, v_hik_3581_, v_hkh_3582_, v_hhn_3583_);
lean_dec(v_n_3574_);
return v_res_3588_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38(lean_object* v_00_u03b2_3589_, lean_object* v_x_3590_, size_t v_x_3591_, size_t v_x_3592_, lean_object* v_x_3593_, lean_object* v_x_3594_){
_start:
{
lean_object* v___x_3595_; 
v___x_3595_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38___redArg(v_x_3590_, v_x_3591_, v_x_3592_, v_x_3593_, v_x_3594_);
return v___x_3595_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38___boxed(lean_object* v_00_u03b2_3596_, lean_object* v_x_3597_, lean_object* v_x_3598_, lean_object* v_x_3599_, lean_object* v_x_3600_, lean_object* v_x_3601_){
_start:
{
size_t v_x_39419__boxed_3602_; size_t v_x_39420__boxed_3603_; lean_object* v_res_3604_; 
v_x_39419__boxed_3602_ = lean_unbox_usize(v_x_3598_);
lean_dec(v_x_3598_);
v_x_39420__boxed_3603_ = lean_unbox_usize(v_x_3599_);
lean_dec(v_x_3599_);
v_res_3604_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38(v_00_u03b2_3596_, v_x_3597_, v_x_39419__boxed_3602_, v_x_39420__boxed_3603_, v_x_3600_, v_x_3601_);
return v_res_3604_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22_spec__26(lean_object* v_00_u03b2_3605_, lean_object* v_a_3606_, lean_object* v_fallback_3607_, lean_object* v_x_3608_){
_start:
{
lean_object* v___x_3609_; 
v___x_3609_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22_spec__26___redArg(v_a_3606_, v_fallback_3607_, v_x_3608_);
return v___x_3609_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22_spec__26___boxed(lean_object* v_00_u03b2_3610_, lean_object* v_a_3611_, lean_object* v_fallback_3612_, lean_object* v_x_3613_){
_start:
{
lean_object* v_res_3614_; 
v_res_3614_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22_spec__26(v_00_u03b2_3610_, v_a_3611_, v_fallback_3612_, v_x_3613_);
lean_dec(v_x_3613_);
lean_dec(v_fallback_3612_);
lean_dec_ref(v_a_3611_);
return v_res_3614_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__28(lean_object* v_00_u03b2_3615_, lean_object* v_a_3616_, lean_object* v_x_3617_){
_start:
{
uint8_t v___x_3618_; 
v___x_3618_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__28___redArg(v_a_3616_, v_x_3617_);
return v___x_3618_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__28___boxed(lean_object* v_00_u03b2_3619_, lean_object* v_a_3620_, lean_object* v_x_3621_){
_start:
{
uint8_t v_res_3622_; lean_object* v_r_3623_; 
v_res_3622_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__28(v_00_u03b2_3619_, v_a_3620_, v_x_3621_);
lean_dec(v_x_3621_);
lean_dec_ref(v_a_3620_);
v_r_3623_ = lean_box(v_res_3622_);
return v_r_3623_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29(lean_object* v_00_u03b2_3624_, lean_object* v_data_3625_){
_start:
{
lean_object* v___x_3626_; 
v___x_3626_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29___redArg(v_data_3625_);
return v___x_3626_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__30(lean_object* v_00_u03b2_3627_, lean_object* v_a_3628_, lean_object* v_b_3629_, lean_object* v_x_3630_){
_start:
{
lean_object* v___x_3631_; 
v___x_3631_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__30___redArg(v_a_3628_, v_b_3629_, v_x_3630_);
return v___x_3631_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32_spec__44(lean_object* v_as_3632_, size_t v_sz_3633_, size_t v_i_3634_, lean_object* v_b_3635_, lean_object* v___y_3636_, lean_object* v___y_3637_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32_spec__44___redArg(v_as_3632_, v_sz_3633_, v_i_3634_, v_b_3635_, v___y_3636_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32_spec__44___boxed(lean_object* v_as_3641_, lean_object* v_sz_3642_, lean_object* v_i_3643_, lean_object* v_b_3644_, lean_object* v___y_3645_, lean_object* v___y_3646_, lean_object* v___y_3647_){
_start:
{
size_t v_sz_boxed_3648_; size_t v_i_boxed_3649_; lean_object* v_res_3650_; 
v_sz_boxed_3648_ = lean_unbox_usize(v_sz_3642_);
lean_dec(v_sz_3642_);
v_i_boxed_3649_ = lean_unbox_usize(v_i_3643_);
lean_dec(v_i_3643_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32_spec__44(v_as_3641_, v_sz_boxed_3648_, v_i_boxed_3649_, v_b_3644_, v___y_3645_, v___y_3646_);
v_res_3650_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3650_, 0, _res.v0);
}
lean_dec(v___y_3646_);
lean_dec_ref(v___y_3645_);
lean_dec_ref(v_as_3641_);
return v_res_3650_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__52(lean_object* v_00_u03b2_3651_, lean_object* v_n_3652_, lean_object* v_k_3653_, lean_object* v_v_3654_){
_start:
{
lean_object* v___x_3655_; 
v___x_3655_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__52___redArg(v_n_3652_, v_k_3653_, v_v_3654_);
return v___x_3655_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__53(lean_object* v_00_u03b2_3656_, size_t v_depth_3657_, lean_object* v_keys_3658_, lean_object* v_vals_3659_, lean_object* v_heq_3660_, lean_object* v_i_3661_, lean_object* v_entries_3662_){
_start:
{
lean_object* v___x_3663_; 
v___x_3663_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__53___redArg(v_depth_3657_, v_keys_3658_, v_vals_3659_, v_i_3661_, v_entries_3662_);
return v___x_3663_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__53___boxed(lean_object* v_00_u03b2_3664_, lean_object* v_depth_3665_, lean_object* v_keys_3666_, lean_object* v_vals_3667_, lean_object* v_heq_3668_, lean_object* v_i_3669_, lean_object* v_entries_3670_){
_start:
{
size_t v_depth_boxed_3671_; lean_object* v_res_3672_; 
v_depth_boxed_3671_ = lean_unbox_usize(v_depth_3665_);
lean_dec(v_depth_3665_);
v_res_3672_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__53(v_00_u03b2_3664_, v_depth_boxed_3671_, v_keys_3666_, v_vals_3667_, v_heq_3668_, v_i_3669_, v_entries_3670_);
lean_dec_ref(v_vals_3667_);
lean_dec_ref(v_keys_3666_);
return v_res_3672_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29_spec__41(lean_object* v_00_u03b2_3673_, lean_object* v_i_3674_, lean_object* v_source_3675_, lean_object* v_target_3676_){
_start:
{
lean_object* v___x_3677_; 
v___x_3677_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29_spec__41___redArg(v_i_3674_, v_source_3675_, v_target_3676_);
return v___x_3677_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33_spec__48(uint8_t v___x_3678_, lean_object* v_as_3679_, size_t v_sz_3680_, size_t v_i_3681_, lean_object* v_b_3682_, lean_object* v___y_3683_, lean_object* v___y_3684_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33_spec__48___redArg(v___x_3678_, v_as_3679_, v_sz_3680_, v_i_3681_, v_b_3682_, v___y_3683_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33_spec__48___boxed(lean_object* v___x_3688_, lean_object* v_as_3689_, lean_object* v_sz_3690_, lean_object* v_i_3691_, lean_object* v_b_3692_, lean_object* v___y_3693_, lean_object* v___y_3694_, lean_object* v___y_3695_){
_start:
{
uint8_t v___x_39474__boxed_3696_; size_t v_sz_boxed_3697_; size_t v_i_boxed_3698_; lean_object* v_res_3699_; 
v___x_39474__boxed_3696_ = lean_unbox(v___x_3688_);
v_sz_boxed_3697_ = lean_unbox_usize(v_sz_3690_);
lean_dec(v_sz_3690_);
v_i_boxed_3698_ = lean_unbox_usize(v_i_3691_);
lean_dec(v_i_3691_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33_spec__48(v___x_39474__boxed_3696_, v_as_3689_, v_sz_boxed_3697_, v_i_boxed_3698_, v_b_3692_, v___y_3693_, v___y_3694_);
v_res_3699_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3699_, 0, _res.v0);
}
lean_dec(v___y_3694_);
lean_dec_ref(v___y_3693_);
lean_dec_ref(v_as_3689_);
return v_res_3699_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__42_spec__56(lean_object* v_as_3700_, size_t v_sz_3701_, size_t v_i_3702_, lean_object* v_b_3703_, lean_object* v___y_3704_, lean_object* v___y_3705_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__42_spec__56___redArg(v_as_3700_, v_sz_3701_, v_i_3702_, v_b_3703_, v___y_3704_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__42_spec__56___boxed(lean_object* v_as_3709_, lean_object* v_sz_3710_, lean_object* v_i_3711_, lean_object* v_b_3712_, lean_object* v___y_3713_, lean_object* v___y_3714_, lean_object* v___y_3715_){
_start:
{
size_t v_sz_boxed_3716_; size_t v_i_boxed_3717_; lean_object* v_res_3718_; 
v_sz_boxed_3716_ = lean_unbox_usize(v_sz_3710_);
lean_dec(v_sz_3710_);
v_i_boxed_3717_ = lean_unbox_usize(v_i_3711_);
lean_dec(v_i_3711_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__42_spec__56(v_as_3709_, v_sz_boxed_3716_, v_i_boxed_3717_, v_b_3712_, v___y_3713_, v___y_3714_);
v_res_3718_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3718_, 0, _res.v0);
}
lean_dec(v___y_3714_);
lean_dec_ref(v___y_3713_);
lean_dec_ref(v_as_3709_);
return v_res_3718_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__52_spec__64(lean_object* v_00_u03b2_3719_, lean_object* v_x_3720_, lean_object* v_x_3721_, lean_object* v_x_3722_, lean_object* v_x_3723_){
_start:
{
lean_object* v___x_3724_; 
v___x_3724_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__52_spec__64___redArg(v_x_3720_, v_x_3721_, v_x_3722_, v_x_3723_);
return v___x_3724_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29_spec__41_spec__51(lean_object* v_00_u03b2_3725_, lean_object* v_x_3726_, lean_object* v_x_3727_){
_start:
{
lean_object* v___x_3728_; 
v___x_3728_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29_spec__41_spec__51___redArg(v_x_3726_, v_x_3727_);
return v___x_3728_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56(uint8_t v___x_3729_, lean_object* v_as_3730_, size_t v_sz_3731_, size_t v_i_3732_, lean_object* v_b_3733_, lean_object* v___y_3734_, lean_object* v___y_3735_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56___redArg(v___x_3729_, v_as_3730_, v_sz_3731_, v_i_3732_, v_b_3733_, v___y_3734_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56___boxed(lean_object* v___x_3739_, lean_object* v_as_3740_, lean_object* v_sz_3741_, lean_object* v_i_3742_, lean_object* v_b_3743_, lean_object* v___y_3744_, lean_object* v___y_3745_, lean_object* v___y_3746_){
_start:
{
uint8_t v___x_39523__boxed_3747_; size_t v_sz_boxed_3748_; size_t v_i_boxed_3749_; lean_object* v_res_3750_; 
v___x_39523__boxed_3747_ = lean_unbox(v___x_3739_);
v_sz_boxed_3748_ = lean_unbox_usize(v_sz_3741_);
lean_dec(v_sz_3741_);
v_i_boxed_3749_ = lean_unbox_usize(v_i_3742_);
lean_dec(v_i_3742_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56(v___x_39523__boxed_3747_, v_as_3740_, v_sz_boxed_3748_, v_i_boxed_3749_, v_b_3743_, v___y_3744_, v___y_3745_);
v_res_3750_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3750_, 0, _res.v0);
}
lean_dec(v___y_3745_);
lean_dec_ref(v___y_3744_);
lean_dec_ref(v_as_3740_);
return v_res_3750_;
}
}
lean_object* runtime_initialize_Init(uint8_t builtin);
lean_object* runtime_initialize_Lean_CoreM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Util_ForEachExpr(uint8_t builtin);
lean_object* runtime_initialize_Lean_Util_Path(uint8_t builtin);
lean_object* runtime_initialize_Lean_Environment(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_Options(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_IR_CompilerM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_ModPkgExt(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_CSimpAttr(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_EmitC(uint8_t builtin);
lean_object* runtime_initialize_Lean_Language_Lean(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_PhaseExt(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_Main(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_ExprDefEq(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_LevelDefEq(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Match_MatchEqs(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_PreDefinition_Structural_Eqns(uint8_t builtin);
lean_object* runtime_initialize_Lean_Parser(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_LeanIR(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize();
res = runtime_initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_CoreM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_ForEachExpr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_Path(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Environment(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_Options(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_IR_CompilerM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_ModPkgExt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_CSimpAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_EmitC(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Language_Lean(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_PhaseExt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_ExprDefEq(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_LevelDefEq(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Match_MatchEqs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_PreDefinition_Structural_Eqns(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Parser(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_main___boxed__const__1 = _init_l_main___boxed__const__1();
lean_mark_persistent(l_main___boxed__const__1);
l_main___boxed__const__2 = _init_l_main___boxed__const__2();
lean_mark_persistent(l_main___boxed__const__2);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Init(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_LeanIR(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Lean_CoreM(uint8_t builtin);
lean_object* initialize_Lean_Util_ForEachExpr(uint8_t builtin);
lean_object* initialize_Lean_Util_Path(uint8_t builtin);
lean_object* initialize_Lean_Environment(uint8_t builtin);
lean_object* initialize_Lean_Compiler_Options(uint8_t builtin);
lean_object* initialize_Lean_Compiler_IR_CompilerM(uint8_t builtin);
lean_object* initialize_Lean_Compiler_ModPkgExt(uint8_t builtin);
lean_object* initialize_Lean_Compiler_CSimpAttr(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_EmitC(uint8_t builtin);
lean_object* initialize_Lean_Language_Lean(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_PhaseExt(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_Main(uint8_t builtin);
lean_object* initialize_Lean_Meta_ExprDefEq(uint8_t builtin);
lean_object* initialize_Lean_Meta_LevelDefEq(uint8_t builtin);
lean_object* initialize_Lean_Meta_Match_MatchEqs(uint8_t builtin);
lean_object* initialize_Lean_Elab_PreDefinition_Structural_Eqns(uint8_t builtin);
lean_object* initialize_Lean_Parser(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_LeanIR(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_CoreM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Util_ForEachExpr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Util_Path(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Environment(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_Options(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_IR_CompilerM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_ModPkgExt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_CSimpAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_EmitC(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Language_Lean(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_PhaseExt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_ExprDefEq(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_LevelDefEq(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Match_MatchEqs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_PreDefinition_Structural_Eqns(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Parser(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_LeanIR(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_LeanIR(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_LeanIR(builtin);
}
char ** lean_setup_args(int argc, char ** argv);
#if defined(WIN32) || defined(_WIN32)
#include <windows.h>
#endif
lean_object* run_main(int argc, char ** argv) {
    lean_object* in = lean_box(0);
    int i = argc;
    while (i > 1) {
      lean_object* n;
      i--;
      n = lean_alloc_ctor(1,2,0); lean_ctor_set(n, 0, lean_mk_string(argv[i])); lean_ctor_set(n, 1, in);
      in = n;
    }
    return _lean_main(in);
}
int main(int argc, char ** argv) {
#if defined(WIN32) || defined(_WIN32)
  SetErrorMode(SEM_FAILCRITICALERRORS);
  SetConsoleOutputCP(CP_UTF8);
#endif
  lean_object* res;
  argv = lean_setup_args(argc, argv);
  res = runtime_initialize_LeanIR(1 /* builtin */);
  lean_io_mark_end_initialization();
  if (lean_io_result_is_ok(res)) {
    lean_dec_ref(res);
    lean_init_task_manager();
    res = lean_run_main(&run_main, argc, argv);
  }
  lean_finalize_task_manager();
  if (lean_io_result_is_ok(res)) {
    int ret = lean_unbox_uint32(lean_io_result_get_value(res));
    lean_dec_ref(res);
    lean_finalize_for_exit_with_code(ret);
    return ret;
  } else {
    lean_io_result_show_error(res);
    lean_dec_ref(res);
    lean_finalize_for_exit_with_code(1);
    return 1;
  }
}
#ifdef __cplusplus
}
#endif
