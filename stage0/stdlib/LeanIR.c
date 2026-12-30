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
lean_object* l_Lean_Compiler_LCNF_resumeCompilation(lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Core_getAndEmptyMessageLog___redArg(lean_object*);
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
lean_object* l_Lean_getOptionDecls();
lean_object* l_Lean_Language_Lean_setOption(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* lean_string_append(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Name_isPrefixOf(lean_object*, lean_object*);
lean_object* lean_ir_export_entries(lean_object*);
lean_object* l_Lean_mkModuleData(lean_object*, uint8_t, lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* lean_get_ir_extra_const_names(lean_object*, uint8_t, uint8_t);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* lean_mk_io_user_error(lean_object*);
lean_object* lean_io_get_num_heartbeats();
lean_object* lean_st_mk_ref(lean_object*);
extern lean_object* l_Lean_maxRecDepth;
lean_object* l_Lean_Compiler_LCNF_emitC(lean_object*, lean_object*, lean_object*);
lean_object* lean_string_to_utf8(lean_object*);
lean_object* lean_io_prim_handle_write(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_toString(lean_object*);
lean_object* l_Lean_InternalExceptionId_getName(lean_object*);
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
lean_object* l_Lean_ModuleSetup_load(lean_object*);
lean_object* l_Lean_LeanOptions_toOptions(lean_object*);
extern lean_object* l_Lean_Compiler_compiler_inLeanIR;
extern lean_object* l_Lean_maxHeartbeats;
uint8_t l_Lean_MessageLog_hasErrors(lean_object*);
lean_object* l_System_FilePath_addExtension(lean_object*, lean_object*);
lean_object* l_Lean_Environment_mainModule(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
lean_object* l_Lean_saveModuleDataParts(lean_object*, lean_object*);
lean_object* lean_io_prim_handle_mk(lean_object*, uint8_t);
lean_object* l_Lean_Core_getMaxHeartbeats(lean_object*);
uint16_t l_Lean_OptionFlags_ofOptions(lean_object*);
lean_object* l_Lean_profileitIOUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_display_cumulative_profiling_times();
lean_object* l_Lean_Environment_displayStats(lean_object*);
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
lean_object* l_Lean_importModulesCore(lean_object*, uint8_t, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*);
lean_object* l_Lean_finalizeImport(lean_object*, lean_object*, lean_object*, uint32_t, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t);
lean_object* l_Lean_withImporting___boxed(lean_object*, lean_object*, lean_object*);
extern lean_object* l___private_Lean_Compiler_ModPkgExt_0__Lean_modPkgExt;
lean_object* l_Lean_Environment_setMainModule(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanIR_0__mkIRSigData(lean_object*);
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
LEAN_EXPORT lean_object* l___private_LeanIR_0__mkIRData(lean_object*);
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
LEAN_EXPORT lean_object* l___private_LeanIR_0__setConfigOption(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanIR_0__setConfigOption___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_LeanIR_0__setConfigOption_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_LeanIR_0__setConfigOption_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_main___elam__0___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_main___elam__0___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_main___elam__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_main___elam__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_main___elam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_main___elam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00main_spec__7___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00main_spec__7___closed__0;
LEAN_EXPORT lean_object* l_panic___at___00main_spec__7(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00main_spec__7___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00main_spec__10(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00main_spec__10___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_main___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_modify___at___00Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00main_spec__6_spec__10(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00main_spec__6_spec__9___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00main_spec__6_spec__9___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00main_spec__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_main___lam__1(lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_main___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_main___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "internal exception "};
static const lean_object* l_main___lam__2___closed__0 = (const lean_object*)&l_main___lam__2___closed__0_value;
static const lean_string_object l_main___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "internal exception #"};
static const lean_object* l_main___lam__2___closed__1 = (const lean_object*)&l_main___lam__2___closed__1_value;
static const lean_string_object l_main___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = " (unknown)"};
static const lean_object* l_main___lam__2___closed__2 = (const lean_object*)&l_main___lam__2___closed__2_value;
LEAN_EXPORT lean_object* l_main___lam__2(lean_object*, lean_object*, uint16_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t);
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
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__2___redArg(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_IO_eprint___at___00IO_eprintln___at___00main_spec__8_spec__13(lean_object*);
LEAN_EXPORT lean_object* l_IO_eprint___at___00IO_eprintln___at___00main_spec__8_spec__13___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_eprintln___at___00main_spec__8(lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logError___at___00main_spec__15(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logError___at___00main_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_print___at___00IO_println___at___00main_spec__1_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_IO_print___at___00IO_println___at___00main_spec__1_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_println___at___00main_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_IO_println___at___00main_spec__1___boxed(lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18_spec__33___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18_spec__33___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18_spec__33___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18_spec__33(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18_spec__33___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__17(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__17___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16_spec__20___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16_spec__20___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16_spec__20___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16_spec__20(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16_spec__20___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00main_spec__9(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00main_spec__9___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32_spec__44___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32_spec__44___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__42_spec__56___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__42_spec__56___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__42(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__42___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__41(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__41___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00main_spec__13(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00main_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__25___lam__0(uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__25___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__25(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56___redArg(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__45(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__45___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33_spec__48___redArg(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33_spec__48___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg(lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___at___00main_spec__11(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___at___00main_spec__11___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__12(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__14(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32_spec__44(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32_spec__44___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__52(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__53(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__53___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29_spec__41(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33_spec__48(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33_spec__48___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__42_spec__56(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__42_spec__56___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__52_spec__64(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29_spec__41_spec__51(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanIR_0__mkIRSigData(lean_object* v_env_1_){
_start:
{
uint8_t v___x_3_; lean_object* v___x_4_; lean_object* v___x_5_; 
v___x_3_ = 0;
v___x_4_ = lean_box(0);
lean_inc_ref(v_env_1_);
v___x_5_ = l_Lean_mkModuleData(v_env_1_, v___x_3_, v___x_4_);
if (lean_ptr_tag(v___x_5_) == 0)
{
lean_object* v_a_6_; lean_object* v___x_8_; uint8_t v_isShared_9_; uint8_t v_isSharedCheck_30_; 
v_a_6_ = lean_ctor_get(v___x_5_, 0);
v_isSharedCheck_30_ = !lean_is_exclusive(v___x_5_);
if (v_isSharedCheck_30_ == 0)
{
v___x_8_ = v___x_5_;
v_isShared_9_ = v_isSharedCheck_30_;
goto v_resetjp_7_;
}
else
{
lean_inc(v_a_6_);
lean_dec(v___x_5_);
v___x_8_ = lean_box(0);
v_isShared_9_ = v_isSharedCheck_30_;
goto v_resetjp_7_;
}
v_resetjp_7_:
{
uint8_t v_isModule_10_; lean_object* v_imports_11_; lean_object* v_constNames_12_; lean_object* v_constants_13_; lean_object* v_entries_14_; lean_object* v___x_16_; uint8_t v_isShared_17_; uint8_t v_isSharedCheck_26_; 
v_isModule_10_ = lean_ctor_get_uint8(v_a_6_, sizeof(void*)*7);
v_imports_11_ = lean_ctor_get(v_a_6_, 0);
v_constNames_12_ = lean_ctor_get(v_a_6_, 1);
v_constants_13_ = lean_ctor_get(v_a_6_, 2);
v_entries_14_ = lean_ctor_get(v_a_6_, 4);
v_isSharedCheck_26_ = !lean_is_exclusive(v_a_6_);
if (v_isSharedCheck_26_ == 0)
{
lean_object* v_unused_27_; lean_object* v_unused_28_; lean_object* v_unused_29_; 
v_unused_27_ = lean_ctor_get(v_a_6_, 6);
lean_dec(v_unused_27_);
v_unused_28_ = lean_ctor_get(v_a_6_, 5);
lean_dec(v_unused_28_);
v_unused_29_ = lean_ctor_get(v_a_6_, 3);
lean_dec(v_unused_29_);
v___x_16_ = v_a_6_;
v_isShared_17_ = v_isSharedCheck_26_;
goto v_resetjp_15_;
}
else
{
lean_inc(v_entries_14_);
lean_inc(v_constants_13_);
lean_inc(v_constNames_12_);
lean_inc(v_imports_11_);
lean_dec(v_a_6_);
v___x_16_ = lean_box(0);
v_isShared_17_ = v_isSharedCheck_26_;
goto v_resetjp_15_;
}
v_resetjp_15_:
{
uint8_t v___x_18_; lean_object* v___x_19_; lean_object* v___x_21_; 
v___x_18_ = 0;
v___x_19_ = lean_get_ir_extra_const_names(v_env_1_, v___x_3_, v___x_18_);
if (v_isShared_17_ == 0)
{
lean_ctor_set(v___x_16_, 6, v___x_4_);
lean_ctor_set(v___x_16_, 5, v___x_4_);
lean_ctor_set(v___x_16_, 3, v___x_19_);
v___x_21_ = v___x_16_;
goto v_reusejp_20_;
}
else
{
lean_object* v_reuseFailAlloc_25_; 
v_reuseFailAlloc_25_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_25_, 0, v_imports_11_);
lean_ctor_set(v_reuseFailAlloc_25_, 1, v_constNames_12_);
lean_ctor_set(v_reuseFailAlloc_25_, 2, v_constants_13_);
lean_ctor_set(v_reuseFailAlloc_25_, 3, v___x_19_);
lean_ctor_set(v_reuseFailAlloc_25_, 4, v_entries_14_);
lean_ctor_set(v_reuseFailAlloc_25_, 5, v___x_4_);
lean_ctor_set(v_reuseFailAlloc_25_, 6, v___x_4_);
lean_ctor_set_uint8(v_reuseFailAlloc_25_, sizeof(void*)*7, v_isModule_10_);
v___x_21_ = v_reuseFailAlloc_25_;
goto v_reusejp_20_;
}
v_reusejp_20_:
{
lean_object* v___x_23_; 
if (v_isShared_9_ == 0)
{
lean_ctor_set(v___x_8_, 0, v___x_21_);
v___x_23_ = v___x_8_;
goto v_reusejp_22_;
}
else
{
lean_object* v_reuseFailAlloc_24_; 
v_reuseFailAlloc_24_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_24_, 0, v___x_21_);
v___x_23_ = v_reuseFailAlloc_24_;
goto v_reusejp_22_;
}
v_reusejp_22_:
{
return v___x_23_;
}
}
}
}
}
else
{
lean_dec_ref(v_env_1_);
return v___x_5_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanIR_0__mkIRSigData___boxed(lean_object* v_env_31_, lean_object* v_a_32_){
_start:
{
lean_object* v_res_33_; 
v_res_33_ = l___private_LeanIR_0__mkIRSigData(v_env_31_);
return v_res_33_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_LeanIR_0__mkIRData_spec__1_spec__1(lean_object* v_a_34_, lean_object* v_as_35_, size_t v_i_36_, size_t v_stop_37_){
_start:
{
uint8_t v___x_38_; 
v___x_38_ = lean_usize_dec_eq(v_i_36_, v_stop_37_);
if (v___x_38_ == 0)
{
lean_object* v___x_39_; uint8_t v___x_40_; 
v___x_39_ = lean_array_uget_borrowed(v_as_35_, v_i_36_);
v___x_40_ = lean_name_eq(v_a_34_, v___x_39_);
if (v___x_40_ == 0)
{
size_t v___x_41_; size_t v___x_42_; 
v___x_41_ = ((size_t)1ULL);
v___x_42_ = lean_usize_add(v_i_36_, v___x_41_);
v_i_36_ = v___x_42_;
goto _start;
}
else
{
return v___x_40_;
}
}
else
{
uint8_t v___x_44_; 
v___x_44_ = 0;
return v___x_44_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_LeanIR_0__mkIRData_spec__1_spec__1___boxed(lean_object* v_a_45_, lean_object* v_as_46_, lean_object* v_i_47_, lean_object* v_stop_48_){
_start:
{
size_t v_i_boxed_49_; size_t v_stop_boxed_50_; uint8_t v_res_51_; lean_object* v_r_52_; 
v_i_boxed_49_ = lean_unbox_usize(v_i_47_);
lean_dec(v_i_47_);
v_stop_boxed_50_ = lean_unbox_usize(v_stop_48_);
lean_dec(v_stop_48_);
v_res_51_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_LeanIR_0__mkIRData_spec__1_spec__1(v_a_45_, v_as_46_, v_i_boxed_49_, v_stop_boxed_50_);
lean_dec_ref(v_as_46_);
lean_dec(v_a_45_);
v_r_52_ = lean_box(v_res_51_);
return v_r_52_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00__private_LeanIR_0__mkIRData_spec__1(lean_object* v_as_53_, lean_object* v_a_54_){
_start:
{
lean_object* v___x_55_; lean_object* v___x_56_; uint8_t v___x_57_; 
v___x_55_ = lean_unsigned_to_nat(0u);
v___x_56_ = lean_array_get_size(v_as_53_);
v___x_57_ = lean_nat_dec_lt(v___x_55_, v___x_56_);
if (v___x_57_ == 0)
{
return v___x_57_;
}
else
{
size_t v___x_58_; size_t v___x_59_; uint8_t v___x_60_; 
v___x_58_ = ((size_t)0ULL);
v___x_59_ = lean_usize_of_nat(v___x_56_);
v___x_60_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_LeanIR_0__mkIRData_spec__1_spec__1(v_a_54_, v_as_53_, v___x_58_, v___x_59_);
return v___x_60_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00__private_LeanIR_0__mkIRData_spec__1___boxed(lean_object* v_as_61_, lean_object* v_a_62_){
_start:
{
uint8_t v_res_63_; lean_object* v_r_64_; 
v_res_63_ = l_Array_contains___at___00__private_LeanIR_0__mkIRData_spec__1(v_as_61_, v_a_62_);
lean_dec(v_a_62_);
lean_dec_ref(v_as_61_);
v_r_64_ = lean_box(v_res_63_);
return v_r_64_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_LeanIR_0__mkIRData_spec__2(lean_object* v_irExtNames_65_, lean_object* v_as_66_, size_t v_i_67_, size_t v_stop_68_, lean_object* v_b_69_){
_start:
{
lean_object* v___y_71_; uint8_t v___x_75_; 
v___x_75_ = lean_usize_dec_eq(v_i_67_, v_stop_68_);
if (v___x_75_ == 0)
{
lean_object* v___x_76_; lean_object* v_fst_77_; uint8_t v___x_78_; 
v___x_76_ = lean_array_uget_borrowed(v_as_66_, v_i_67_);
v_fst_77_ = lean_ctor_get(v___x_76_, 0);
v___x_78_ = l_Array_contains___at___00__private_LeanIR_0__mkIRData_spec__1(v_irExtNames_65_, v_fst_77_);
if (v___x_78_ == 0)
{
lean_object* v___x_79_; 
lean_inc(v___x_76_);
v___x_79_ = lean_array_push(v_b_69_, v___x_76_);
v___y_71_ = v___x_79_;
goto v___jp_70_;
}
else
{
v___y_71_ = v_b_69_;
goto v___jp_70_;
}
}
else
{
return v_b_69_;
}
v___jp_70_:
{
size_t v___x_72_; size_t v___x_73_; 
v___x_72_ = ((size_t)1ULL);
v___x_73_ = lean_usize_add(v_i_67_, v___x_72_);
v_i_67_ = v___x_73_;
v_b_69_ = v___y_71_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_LeanIR_0__mkIRData_spec__2___boxed(lean_object* v_irExtNames_80_, lean_object* v_as_81_, lean_object* v_i_82_, lean_object* v_stop_83_, lean_object* v_b_84_){
_start:
{
size_t v_i_boxed_85_; size_t v_stop_boxed_86_; lean_object* v_res_87_; 
v_i_boxed_85_ = lean_unbox_usize(v_i_82_);
lean_dec(v_i_82_);
v_stop_boxed_86_ = lean_unbox_usize(v_stop_83_);
lean_dec(v_stop_83_);
v_res_87_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_LeanIR_0__mkIRData_spec__2(v_irExtNames_80_, v_as_81_, v_i_boxed_85_, v_stop_boxed_86_, v_b_84_);
lean_dec_ref(v_as_81_);
lean_dec_ref(v_irExtNames_80_);
return v_res_87_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_LeanIR_0__mkIRData_spec__0(size_t v_sz_88_, size_t v_i_89_, lean_object* v_bs_90_){
_start:
{
uint8_t v___x_91_; 
v___x_91_ = lean_usize_dec_lt(v_i_89_, v_sz_88_);
if (v___x_91_ == 0)
{
return v_bs_90_;
}
else
{
lean_object* v_v_92_; lean_object* v_fst_93_; lean_object* v___x_94_; lean_object* v_bs_x27_95_; size_t v___x_96_; size_t v___x_97_; lean_object* v___x_98_; 
v_v_92_ = lean_array_uget_borrowed(v_bs_90_, v_i_89_);
v_fst_93_ = lean_ctor_get(v_v_92_, 0);
lean_inc(v_fst_93_);
v___x_94_ = lean_unsigned_to_nat(0u);
v_bs_x27_95_ = lean_array_uset(v_bs_90_, v_i_89_, v___x_94_);
v___x_96_ = ((size_t)1ULL);
v___x_97_ = lean_usize_add(v_i_89_, v___x_96_);
v___x_98_ = lean_array_uset(v_bs_x27_95_, v_i_89_, v_fst_93_);
v_i_89_ = v___x_97_;
v_bs_90_ = v___x_98_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_LeanIR_0__mkIRData_spec__0___boxed(lean_object* v_sz_100_, lean_object* v_i_101_, lean_object* v_bs_102_){
_start:
{
size_t v_sz_boxed_103_; size_t v_i_boxed_104_; lean_object* v_res_105_; 
v_sz_boxed_103_ = lean_unbox_usize(v_sz_100_);
lean_dec(v_sz_100_);
v_i_boxed_104_ = lean_unbox_usize(v_i_101_);
lean_dec(v_i_101_);
v_res_105_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_LeanIR_0__mkIRData_spec__0(v_sz_boxed_103_, v_i_boxed_104_, v_bs_102_);
return v_res_105_;
}
}
LEAN_EXPORT lean_object* l___private_LeanIR_0__mkIRData(lean_object* v_env_110_){
_start:
{
lean_object* v_irEntries_112_; size_t v_sz_113_; size_t v___x_114_; lean_object* v_irExtNames_115_; uint8_t v___x_116_; lean_object* v___x_117_; lean_object* v___x_118_; 
lean_inc_ref_n(v_env_110_, 2);
v_irEntries_112_ = lean_ir_export_entries(v_env_110_);
v_sz_113_ = lean_array_size(v_irEntries_112_);
v___x_114_ = ((size_t)0ULL);
lean_inc_ref(v_irEntries_112_);
v_irExtNames_115_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_LeanIR_0__mkIRData_spec__0(v_sz_113_, v___x_114_, v_irEntries_112_);
v___x_116_ = 2;
v___x_117_ = lean_box(0);
v___x_118_ = l_Lean_mkModuleData(v_env_110_, v___x_116_, v___x_117_);
if (lean_ptr_tag(v___x_118_) == 0)
{
lean_object* v_a_119_; lean_object* v___x_121_; uint8_t v_isShared_122_; uint8_t v_isSharedCheck_143_; 
v_a_119_ = lean_ctor_get(v___x_118_, 0);
v_isSharedCheck_143_ = !lean_is_exclusive(v___x_118_);
if (v_isSharedCheck_143_ == 0)
{
v___x_121_ = v___x_118_;
v_isShared_122_ = v_isSharedCheck_143_;
goto v_resetjp_120_;
}
else
{
lean_inc(v_a_119_);
lean_dec(v___x_118_);
v___x_121_ = lean_box(0);
v_isShared_122_ = v_isSharedCheck_143_;
goto v_resetjp_120_;
}
v_resetjp_120_:
{
lean_object* v___y_124_; lean_object* v_entries_136_; lean_object* v___x_137_; lean_object* v___x_138_; lean_object* v___x_139_; uint8_t v___x_140_; 
v_entries_136_ = lean_ctor_get(v_a_119_, 4);
lean_inc_ref(v_entries_136_);
lean_dec(v_a_119_);
v___x_137_ = lean_unsigned_to_nat(0u);
v___x_138_ = lean_array_get_size(v_entries_136_);
v___x_139_ = ((lean_object*)(l___private_LeanIR_0__mkIRData___closed__1));
v___x_140_ = lean_nat_dec_lt(v___x_137_, v___x_138_);
if (v___x_140_ == 0)
{
lean_dec_ref(v_entries_136_);
lean_dec_ref(v_irExtNames_115_);
v___y_124_ = v___x_139_;
goto v___jp_123_;
}
else
{
size_t v___x_141_; lean_object* v___x_142_; 
v___x_141_ = lean_usize_of_nat(v___x_138_);
v___x_142_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_LeanIR_0__mkIRData_spec__2(v_irExtNames_115_, v_entries_136_, v___x_114_, v___x_141_, v___x_139_);
lean_dec_ref(v_entries_136_);
lean_dec_ref(v_irExtNames_115_);
v___y_124_ = v___x_142_;
goto v___jp_123_;
}
v___jp_123_:
{
lean_object* v___x_125_; uint8_t v_isModule_126_; lean_object* v_imports_127_; lean_object* v___x_128_; uint8_t v___x_129_; lean_object* v___x_130_; lean_object* v___x_131_; lean_object* v___x_132_; lean_object* v___x_134_; 
v___x_125_ = l_Lean_Environment_header(v_env_110_);
v_isModule_126_ = lean_ctor_get_uint8(v___x_125_, sizeof(void*)*8 + 4);
v_imports_127_ = lean_ctor_get(v___x_125_, 1);
lean_inc_ref(v_imports_127_);
lean_dec_ref(v___x_125_);
v___x_128_ = ((lean_object*)(l___private_LeanIR_0__mkIRData___closed__0));
v___x_129_ = 1;
v___x_130_ = lean_get_ir_extra_const_names(v_env_110_, v___x_116_, v___x_129_);
v___x_131_ = l_Array_append___redArg(v_irEntries_112_, v___y_124_);
lean_dec_ref(v___y_124_);
v___x_132_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v___x_132_, 0, v_imports_127_);
lean_ctor_set(v___x_132_, 1, v___x_128_);
lean_ctor_set(v___x_132_, 2, v___x_128_);
lean_ctor_set(v___x_132_, 3, v___x_130_);
lean_ctor_set(v___x_132_, 4, v___x_131_);
lean_ctor_set(v___x_132_, 5, v___x_117_);
lean_ctor_set(v___x_132_, 6, v___x_117_);
lean_ctor_set_uint8(v___x_132_, sizeof(void*)*7, v_isModule_126_);
if (v_isShared_122_ == 0)
{
lean_ctor_set(v___x_121_, 0, v___x_132_);
v___x_134_ = v___x_121_;
goto v_reusejp_133_;
}
else
{
lean_object* v_reuseFailAlloc_135_; 
v_reuseFailAlloc_135_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_135_, 0, v___x_132_);
v___x_134_ = v_reuseFailAlloc_135_;
goto v_reusejp_133_;
}
v_reusejp_133_:
{
return v___x_134_;
}
}
}
}
else
{
lean_dec_ref(v_irExtNames_115_);
lean_dec_ref(v_irEntries_112_);
lean_dec_ref(v_env_110_);
return v___x_118_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanIR_0__mkIRData___boxed(lean_object* v_env_144_, lean_object* v_a_145_){
_start:
{
lean_object* v_res_146_; 
v_res_146_ = l___private_LeanIR_0__mkIRData(v_env_144_);
return v_res_146_;
}
}
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00__private_LeanIR_0__setConfigOption_spec__0___redArg(lean_object* v_s_148_){
_start:
{
lean_object* v___x_149_; lean_object* v___x_150_; uint8_t v___x_151_; 
v___x_149_ = lean_string_utf8_byte_size(v_s_148_);
v___x_150_ = lean_unsigned_to_nat(2u);
v___x_151_ = lean_nat_dec_le(v___x_150_, v___x_149_);
if (v___x_151_ == 0)
{
lean_object* v___x_152_; 
lean_dec_ref(v_s_148_);
v___x_152_ = lean_box(0);
return v___x_152_;
}
else
{
lean_object* v___x_153_; lean_object* v___x_154_; uint8_t v___x_155_; 
v___x_153_ = ((lean_object*)(l_String_dropPrefix_x3f___at___00__private_LeanIR_0__setConfigOption_spec__0___redArg___closed__0));
v___x_154_ = lean_unsigned_to_nat(0u);
v___x_155_ = lean_string_memcmp(v_s_148_, v___x_153_, v___x_154_, v___x_154_, v___x_150_);
if (v___x_155_ == 0)
{
lean_object* v___x_156_; 
lean_dec_ref(v_s_148_);
v___x_156_ = lean_box(0);
return v___x_156_;
}
else
{
lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; lean_object* v___x_160_; 
lean_inc_ref(v_s_148_);
v___x_157_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_157_, 0, v_s_148_);
lean_ctor_set(v___x_157_, 1, v___x_154_);
lean_ctor_set(v___x_157_, 2, v___x_149_);
v___x_158_ = l_String_Slice_pos_x21(v___x_157_, v___x_150_);
lean_dec_ref_known(v___x_157_, 3);
v___x_159_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_159_, 0, v_s_148_);
lean_ctor_set(v___x_159_, 1, v___x_158_);
lean_ctor_set(v___x_159_, 2, v___x_149_);
v___x_160_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_160_, 0, v___x_159_);
return v___x_160_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00__private_LeanIR_0__setConfigOption_spec__0(lean_object* v_s_161_, lean_object* v_pat_162_){
_start:
{
lean_object* v___x_163_; 
v___x_163_ = l_String_dropPrefix_x3f___at___00__private_LeanIR_0__setConfigOption_spec__0___redArg(v_s_161_);
return v___x_163_;
}
}
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00__private_LeanIR_0__setConfigOption_spec__0___boxed(lean_object* v_s_164_, lean_object* v_pat_165_){
_start:
{
lean_object* v_res_166_; 
v_res_166_ = l_String_dropPrefix_x3f___at___00__private_LeanIR_0__setConfigOption_spec__0(v_s_164_, v_pat_165_);
lean_dec_ref(v_pat_165_);
return v_res_166_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_LeanIR_0__setConfigOption_spec__1___redArg(lean_object* v_val_167_, lean_object* v_a_168_, lean_object* v_b_169_){
_start:
{
lean_object* v_str_170_; lean_object* v_startInclusive_171_; lean_object* v_endExclusive_172_; lean_object* v___x_173_; uint8_t v_decide_174_; 
v_str_170_ = lean_ctor_get(v_val_167_, 0);
v_startInclusive_171_ = lean_ctor_get(v_val_167_, 1);
v_endExclusive_172_ = lean_ctor_get(v_val_167_, 2);
v___x_173_ = lean_nat_sub(v_endExclusive_172_, v_startInclusive_171_);
v_decide_174_ = lean_nat_dec_eq(v_a_168_, v___x_173_);
lean_dec(v___x_173_);
if (v_decide_174_ == 0)
{
lean_object* v___x_175_; uint32_t v___x_176_; uint32_t v___x_177_; uint8_t v___x_178_; 
v___x_175_ = lean_nat_add(v_startInclusive_171_, v_a_168_);
v___x_176_ = lean_string_utf8_get_fast(v_str_170_, v___x_175_);
v___x_177_ = 61;
v___x_178_ = lean_uint32_dec_eq(v___x_176_, v___x_177_);
if (v___x_178_ == 0)
{
lean_object* v___x_179_; lean_object* v___x_180_; lean_object* v___x_181_; 
lean_dec(v_a_168_);
v___x_179_ = lean_box(0);
v___x_180_ = lean_string_utf8_next_fast(v_str_170_, v___x_175_);
lean_dec(v___x_175_);
v___x_181_ = lean_nat_sub(v___x_180_, v_startInclusive_171_);
v_a_168_ = v___x_181_;
v_b_169_ = v___x_179_;
goto _start;
}
else
{
lean_object* v___x_183_; 
lean_dec(v___x_175_);
v___x_183_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_183_, 0, v_a_168_);
return v___x_183_;
}
}
else
{
lean_dec(v_a_168_);
lean_inc(v_b_169_);
return v_b_169_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_LeanIR_0__setConfigOption_spec__1___redArg___boxed(lean_object* v_val_184_, lean_object* v_a_185_, lean_object* v_b_186_){
_start:
{
lean_object* v_res_187_; 
v_res_187_ = l_WellFounded_opaqueFix_u2083___at___00__private_LeanIR_0__setConfigOption_spec__1___redArg(v_val_184_, v_a_185_, v_b_186_);
lean_dec(v_b_186_);
lean_dec_ref(v_val_184_);
return v_res_187_;
}
}
LEAN_EXPORT lean_object* l___private_LeanIR_0__setConfigOption(lean_object* v_opts_195_, lean_object* v_arg_196_){
_start:
{
lean_object* v___x_198_; 
lean_inc_ref(v_arg_196_);
v___x_198_ = l_String_dropPrefix_x3f___at___00__private_LeanIR_0__setConfigOption_spec__0___redArg(v_arg_196_);
if (lean_obj_tag(v___x_198_) == 1)
{
lean_object* v_val_199_; lean_object* v___x_201_; uint8_t v_isShared_202_; uint8_t v_isSharedCheck_263_; 
lean_dec_ref(v_arg_196_);
v_val_199_ = lean_ctor_get(v___x_198_, 0);
v_isSharedCheck_263_ = !lean_is_exclusive(v___x_198_);
if (v_isSharedCheck_263_ == 0)
{
v___x_201_ = v___x_198_;
v_isShared_202_ = v_isSharedCheck_263_;
goto v_resetjp_200_;
}
else
{
lean_inc(v_val_199_);
lean_dec(v___x_198_);
v___x_201_ = lean_box(0);
v_isShared_202_ = v_isSharedCheck_263_;
goto v_resetjp_200_;
}
v_resetjp_200_:
{
lean_object* v___y_204_; lean_object* v_searcher_256_; lean_object* v___x_257_; lean_object* v___x_258_; 
v_searcher_256_ = lean_unsigned_to_nat(0u);
v___x_257_ = lean_box(0);
v___x_258_ = l_WellFounded_opaqueFix_u2083___at___00__private_LeanIR_0__setConfigOption_spec__1___redArg(v_val_199_, v_searcher_256_, v___x_257_);
if (!lean_is_scalar(v___x_258_))
{
lean_object* v_val_262_; 
v_val_262_ = lean_ctor_get(v___x_258_, 0);
lean_inc(v_val_262_);
lean_dec_ref_known(v___x_258_, 1);
v___y_204_ = v_val_262_;
goto v___jp_203_;
}
else
{
lean_object* v_startInclusive_259_; lean_object* v_endExclusive_260_; lean_object* v___x_261_; 
v_startInclusive_259_ = lean_ctor_get(v_val_199_, 1);
v_endExclusive_260_ = lean_ctor_get(v_val_199_, 2);
v___x_261_ = lean_nat_sub(v_endExclusive_260_, v_startInclusive_259_);
v___y_204_ = v___x_261_;
goto v___jp_203_;
}
v___jp_203_:
{
lean_object* v_str_205_; lean_object* v_startInclusive_206_; lean_object* v_endExclusive_207_; lean_object* v___x_209_; uint8_t v_isShared_210_; uint8_t v_isSharedCheck_255_; 
v_str_205_ = lean_ctor_get(v_val_199_, 0);
v_startInclusive_206_ = lean_ctor_get(v_val_199_, 1);
v_endExclusive_207_ = lean_ctor_get(v_val_199_, 2);
v_isSharedCheck_255_ = !lean_is_exclusive(v_val_199_);
if (v_isSharedCheck_255_ == 0)
{
v___x_209_ = v_val_199_;
v_isShared_210_ = v_isSharedCheck_255_;
goto v_resetjp_208_;
}
else
{
lean_inc(v_endExclusive_207_);
lean_inc(v_startInclusive_206_);
lean_inc(v_str_205_);
lean_dec(v_val_199_);
v___x_209_ = lean_box(0);
v_isShared_210_ = v_isSharedCheck_255_;
goto v_resetjp_208_;
}
v_resetjp_208_:
{
lean_object* v___x_211_; uint8_t v_decide_212_; 
v___x_211_ = lean_nat_sub(v_endExclusive_207_, v_startInclusive_206_);
v_decide_212_ = lean_nat_dec_eq(v___y_204_, v___x_211_);
lean_dec(v___x_211_);
if (v_decide_212_ == 0)
{
lean_object* v___x_213_; lean_object* v___x_215_; 
v___x_213_ = lean_nat_add(v_startInclusive_206_, v___y_204_);
lean_dec(v___y_204_);
lean_inc(v___x_213_);
lean_inc(v_startInclusive_206_);
lean_inc_ref(v_str_205_);
if (v_isShared_210_ == 0)
{
lean_ctor_set(v___x_209_, 2, v___x_213_);
v___x_215_ = v___x_209_;
goto v_reusejp_214_;
}
else
{
lean_object* v_reuseFailAlloc_250_; 
v_reuseFailAlloc_250_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_250_, 0, v_str_205_);
lean_ctor_set(v_reuseFailAlloc_250_, 1, v_startInclusive_206_);
lean_ctor_set(v_reuseFailAlloc_250_, 2, v___x_213_);
v___x_215_ = v_reuseFailAlloc_250_;
goto v_reusejp_214_;
}
v_reusejp_214_:
{
lean_object* v_name_216_; lean_object* v___x_217_; lean_object* v___x_218_; lean_object* v___x_219_; lean_object* v_val_220_; lean_object* v___x_221_; 
v_name_216_ = l_String_Slice_toName(v___x_215_);
lean_dec_ref(v___x_215_);
v___x_217_ = lean_string_utf8_next_fast(v_str_205_, v___x_213_);
lean_dec(v___x_213_);
v___x_218_ = lean_nat_sub(v___x_217_, v_startInclusive_206_);
v___x_219_ = lean_nat_add(v_startInclusive_206_, v___x_218_);
lean_dec(v___x_218_);
lean_dec(v_startInclusive_206_);
v_val_220_ = lean_string_utf8_extract_fast(v_str_205_, v___x_219_, v_endExclusive_207_);
lean_dec(v_endExclusive_207_);
lean_dec(v___x_219_);
lean_dec_ref(v_str_205_);
v___x_221_ = l_Lean_getOptionDecls();
if (lean_ptr_tag(v___x_221_) == 0)
{
lean_object* v_a_222_; lean_object* v___x_224_; uint8_t v_isShared_225_; uint8_t v_isSharedCheck_241_; 
v_a_222_ = lean_ctor_get(v___x_221_, 0);
v_isSharedCheck_241_ = !lean_is_exclusive(v___x_221_);
if (v_isSharedCheck_241_ == 0)
{
v___x_224_ = v___x_221_;
v_isShared_225_ = v_isSharedCheck_241_;
goto v_resetjp_223_;
}
else
{
lean_inc(v_a_222_);
lean_dec(v___x_221_);
v___x_224_ = lean_box(0);
v_isShared_225_ = v_isSharedCheck_241_;
goto v_resetjp_223_;
}
v_resetjp_223_:
{
lean_object* v___x_226_; 
v___x_226_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_a_222_, v_name_216_);
lean_dec(v_a_222_);
if (lean_obj_tag(v___x_226_) == 1)
{
lean_object* v_val_227_; lean_object* v___x_228_; 
lean_del_object(v___x_224_);
lean_del_object(v___x_201_);
v_val_227_ = lean_ctor_get(v___x_226_, 0);
lean_inc(v_val_227_);
lean_dec_ref_known(v___x_226_, 1);
v___x_228_ = l_Lean_Language_Lean_setOption(v_opts_195_, v_val_227_, v_name_216_, v_val_220_);
return v___x_228_;
}
else
{
lean_object* v___x_229_; uint8_t v___x_230_; lean_object* v___x_231_; lean_object* v___x_232_; lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v___x_236_; 
lean_dec(v___x_226_);
lean_dec_ref(v_val_220_);
lean_dec_ref(v_opts_195_);
v___x_229_ = ((lean_object*)(l___private_LeanIR_0__setConfigOption___closed__0));
v___x_230_ = 1;
v___x_231_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_216_, v___x_230_);
v___x_232_ = lean_string_append(v___x_229_, v___x_231_);
lean_dec_ref(v___x_231_);
v___x_233_ = ((lean_object*)(l___private_LeanIR_0__setConfigOption___closed__1));
v___x_234_ = lean_string_append(v___x_232_, v___x_233_);
if (v_isShared_202_ == 0)
{
lean_ctor_set_tag(v___x_201_, 18);
lean_ctor_set(v___x_201_, 0, v___x_234_);
v___x_236_ = v___x_201_;
goto v_reusejp_235_;
}
else
{
lean_object* v_reuseFailAlloc_240_; 
v_reuseFailAlloc_240_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_240_, 0, v___x_234_);
v___x_236_ = v_reuseFailAlloc_240_;
goto v_reusejp_235_;
}
v_reusejp_235_:
{
lean_object* v___x_238_; 
if (v_isShared_225_ == 0)
{
lean_ctor_set_tag(v___x_224_, 1);
lean_ctor_set(v___x_224_, 0, v___x_236_);
v___x_238_ = v___x_224_;
goto v_reusejp_237_;
}
else
{
lean_object* v_reuseFailAlloc_239_; 
v_reuseFailAlloc_239_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_239_, 0, v___x_236_);
v___x_238_ = v_reuseFailAlloc_239_;
goto v_reusejp_237_;
}
v_reusejp_237_:
{
return v___x_238_;
}
}
}
}
}
else
{
lean_object* v_a_242_; lean_object* v___x_244_; uint8_t v_isShared_245_; uint8_t v_isSharedCheck_249_; 
lean_dec_ref(v_val_220_);
lean_dec(v_name_216_);
lean_del_object(v___x_201_);
lean_dec_ref(v_opts_195_);
v_a_242_ = lean_ctor_get(v___x_221_, 0);
v_isSharedCheck_249_ = !lean_is_exclusive(v___x_221_);
if (v_isSharedCheck_249_ == 0)
{
v___x_244_ = v___x_221_;
v_isShared_245_ = v_isSharedCheck_249_;
goto v_resetjp_243_;
}
else
{
lean_inc(v_a_242_);
lean_dec(v___x_221_);
v___x_244_ = lean_box(0);
v_isShared_245_ = v_isSharedCheck_249_;
goto v_resetjp_243_;
}
v_resetjp_243_:
{
lean_object* v___x_247_; 
if (v_isShared_245_ == 0)
{
v___x_247_ = v___x_244_;
goto v_reusejp_246_;
}
else
{
lean_object* v_reuseFailAlloc_248_; 
v_reuseFailAlloc_248_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_248_, 0, v_a_242_);
v___x_247_ = v_reuseFailAlloc_248_;
goto v_reusejp_246_;
}
v_reusejp_246_:
{
return v___x_247_;
}
}
}
}
}
else
{
lean_object* v___x_251_; lean_object* v___x_253_; 
lean_del_object(v___x_209_);
lean_dec(v_endExclusive_207_);
lean_dec(v_startInclusive_206_);
lean_dec_ref(v_str_205_);
lean_dec(v___y_204_);
lean_dec_ref(v_opts_195_);
v___x_251_ = ((lean_object*)(l___private_LeanIR_0__setConfigOption___closed__3));
if (v_isShared_202_ == 0)
{
lean_ctor_set(v___x_201_, 0, v___x_251_);
v___x_253_ = v___x_201_;
goto v_reusejp_252_;
}
else
{
lean_object* v_reuseFailAlloc_254_; 
v_reuseFailAlloc_254_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_254_, 0, v___x_251_);
v___x_253_ = v_reuseFailAlloc_254_;
goto v_reusejp_252_;
}
v_reusejp_252_:
{
return v___x_253_;
}
}
}
}
}
}
else
{
lean_object* v___x_264_; lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v___x_267_; lean_object* v___x_268_; lean_object* v___x_269_; 
lean_dec(v___x_198_);
lean_dec_ref(v_opts_195_);
v___x_264_ = ((lean_object*)(l___private_LeanIR_0__setConfigOption___closed__4));
v___x_265_ = lean_string_append(v___x_264_, v_arg_196_);
lean_dec_ref(v_arg_196_);
v___x_266_ = ((lean_object*)(l___private_LeanIR_0__setConfigOption___closed__5));
v___x_267_ = lean_string_append(v___x_265_, v___x_266_);
v___x_268_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_268_, 0, v___x_267_);
v___x_269_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_269_, 0, v___x_268_);
return v___x_269_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanIR_0__setConfigOption___boxed(lean_object* v_opts_270_, lean_object* v_arg_271_, lean_object* v_a_272_){
_start:
{
lean_object* v_res_273_; 
v_res_273_ = l___private_LeanIR_0__setConfigOption(v_opts_270_, v_arg_271_);
return v_res_273_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_LeanIR_0__setConfigOption_spec__1(lean_object* v_val_274_, lean_object* v_inst_275_, lean_object* v_R_276_, lean_object* v_a_277_, lean_object* v_b_278_, lean_object* v_c_279_){
_start:
{
lean_object* v___x_280_; 
v___x_280_ = l_WellFounded_opaqueFix_u2083___at___00__private_LeanIR_0__setConfigOption_spec__1___redArg(v_val_274_, v_a_277_, v_b_278_);
return v___x_280_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_LeanIR_0__setConfigOption_spec__1___boxed(lean_object* v_val_281_, lean_object* v_inst_282_, lean_object* v_R_283_, lean_object* v_a_284_, lean_object* v_b_285_, lean_object* v_c_286_){
_start:
{
lean_object* v_res_287_; 
v_res_287_ = l_WellFounded_opaqueFix_u2083___at___00__private_LeanIR_0__setConfigOption_spec__1(v_val_281_, v_inst_282_, v_R_283_, v_a_284_, v_b_285_, v_c_286_);
lean_dec(v_b_285_);
lean_dec_ref(v_val_281_);
return v_res_287_;
}
}
LEAN_EXPORT lean_object* l_main___elam__0___redArg___lam__0(lean_object* v___x_288_, lean_object* v_x_289_){
_start:
{
lean_inc_ref(v___x_288_);
return v___x_288_;
}
}
LEAN_EXPORT lean_object* l_main___elam__0___redArg___lam__0___boxed(lean_object* v___x_290_, lean_object* v_x_291_){
_start:
{
lean_object* v_res_292_; 
v_res_292_ = l_main___elam__0___redArg___lam__0(v___x_290_, v_x_291_);
lean_dec_ref(v_x_291_);
lean_dec_ref(v___x_290_);
return v_res_292_;
}
}
LEAN_EXPORT lean_object* l_main___elam__0___redArg(lean_object* v___x_293_, uint8_t v___x_294_, lean_object* v_inst_295_, lean_object* v_ext_296_, lean_object* v_env_297_){
_start:
{
lean_object* v_toEnvExtension_299_; lean_object* v_addImportedFn_300_; lean_object* v_asyncMode_301_; lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v_importedEntries_304_; lean_object* v___x_306_; uint8_t v_isShared_307_; uint8_t v_isSharedCheck_335_; 
v_toEnvExtension_299_ = lean_ctor_get(v_ext_296_, 0);
lean_inc_ref(v_toEnvExtension_299_);
v_addImportedFn_300_ = lean_ctor_get(v_ext_296_, 2);
lean_inc_ref(v_addImportedFn_300_);
lean_dec_ref(v_ext_296_);
v_asyncMode_301_ = lean_ctor_get(v_toEnvExtension_299_, 2);
v___x_302_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v_inst_295_);
v___x_303_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_302_, v_toEnvExtension_299_, v_env_297_, v_asyncMode_301_, v___x_293_, v___x_294_);
lean_dec_ref(v___x_302_);
v_importedEntries_304_ = lean_ctor_get(v___x_303_, 0);
v_isSharedCheck_335_ = !lean_is_exclusive(v___x_303_);
if (v_isSharedCheck_335_ == 0)
{
lean_object* v_unused_336_; 
v_unused_336_ = lean_ctor_get(v___x_303_, 1);
lean_dec(v_unused_336_);
v___x_306_ = v___x_303_;
v_isShared_307_ = v_isSharedCheck_335_;
goto v_resetjp_305_;
}
else
{
lean_inc(v_importedEntries_304_);
lean_dec(v___x_303_);
v___x_306_ = lean_box(0);
v_isShared_307_ = v_isSharedCheck_335_;
goto v_resetjp_305_;
}
v_resetjp_305_:
{
lean_object* v___x_308_; lean_object* v___x_309_; lean_object* v___x_310_; 
v___x_308_ = l_Lean_Options_empty;
lean_inc_ref(v_env_297_);
v___x_309_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_309_, 0, v_env_297_);
lean_ctor_set(v___x_309_, 1, v___x_308_);
lean_inc_ref(v_importedEntries_304_);
v___x_310_ = lean_apply_3(v_addImportedFn_300_, v_importedEntries_304_, v___x_309_, lean_box(0));
if (lean_ptr_tag(v___x_310_) == 0)
{
lean_object* v_a_311_; lean_object* v___x_313_; uint8_t v_isShared_314_; uint8_t v_isSharedCheck_326_; 
v_a_311_ = lean_ctor_get(v___x_310_, 0);
v_isSharedCheck_326_ = !lean_is_exclusive(v___x_310_);
if (v_isSharedCheck_326_ == 0)
{
v___x_313_ = v___x_310_;
v_isShared_314_ = v_isSharedCheck_326_;
goto v_resetjp_312_;
}
else
{
lean_inc(v_a_311_);
lean_dec(v___x_310_);
v___x_313_ = lean_box(0);
v_isShared_314_ = v_isSharedCheck_326_;
goto v_resetjp_312_;
}
v_resetjp_312_:
{
lean_object* v___x_316_; 
if (v_isShared_307_ == 0)
{
lean_ctor_set(v___x_306_, 1, v_a_311_);
v___x_316_ = v___x_306_;
goto v_reusejp_315_;
}
else
{
lean_object* v_reuseFailAlloc_325_; 
v_reuseFailAlloc_325_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_325_, 0, v_importedEntries_304_);
lean_ctor_set(v_reuseFailAlloc_325_, 1, v_a_311_);
v___x_316_ = v_reuseFailAlloc_325_;
goto v_reusejp_315_;
}
v_reusejp_315_:
{
lean_object* v___f_317_; lean_object* v___x_318_; lean_object* v___x_319_; uint8_t v___x_320_; lean_object* v___x_321_; lean_object* v___x_323_; 
v___f_317_ = lean_alloc_closure((void*)(l_main___elam__0___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_317_, 0, v___x_316_);
v___x_318_ = lean_box(0);
v___x_319_ = lean_box(0);
v___x_320_ = 1;
v___x_321_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore___redArg(v_toEnvExtension_299_, v_env_297_, v___f_317_, v___x_318_, v___x_319_, v___x_320_);
if (v_isShared_314_ == 0)
{
lean_ctor_set(v___x_313_, 0, v___x_321_);
v___x_323_ = v___x_313_;
goto v_reusejp_322_;
}
else
{
lean_object* v_reuseFailAlloc_324_; 
v_reuseFailAlloc_324_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_324_, 0, v___x_321_);
v___x_323_ = v_reuseFailAlloc_324_;
goto v_reusejp_322_;
}
v_reusejp_322_:
{
return v___x_323_;
}
}
}
}
else
{
lean_object* v_a_327_; lean_object* v___x_329_; uint8_t v_isShared_330_; uint8_t v_isSharedCheck_334_; 
lean_del_object(v___x_306_);
lean_dec_ref(v_importedEntries_304_);
lean_dec_ref(v_toEnvExtension_299_);
lean_dec_ref(v_env_297_);
v_a_327_ = lean_ctor_get(v___x_310_, 0);
v_isSharedCheck_334_ = !lean_is_exclusive(v___x_310_);
if (v_isSharedCheck_334_ == 0)
{
v___x_329_ = v___x_310_;
v_isShared_330_ = v_isSharedCheck_334_;
goto v_resetjp_328_;
}
else
{
lean_inc(v_a_327_);
lean_dec(v___x_310_);
v___x_329_ = lean_box(0);
v_isShared_330_ = v_isSharedCheck_334_;
goto v_resetjp_328_;
}
v_resetjp_328_:
{
lean_object* v___x_332_; 
if (v_isShared_330_ == 0)
{
v___x_332_ = v___x_329_;
goto v_reusejp_331_;
}
else
{
lean_object* v_reuseFailAlloc_333_; 
v_reuseFailAlloc_333_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_333_, 0, v_a_327_);
v___x_332_ = v_reuseFailAlloc_333_;
goto v_reusejp_331_;
}
v_reusejp_331_:
{
return v___x_332_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_main___elam__0___redArg___boxed(lean_object* v___x_337_, lean_object* v___x_338_, lean_object* v_inst_339_, lean_object* v_ext_340_, lean_object* v_env_341_, lean_object* v___y_342_){
_start:
{
uint8_t v___x_34254__boxed_343_; lean_object* v_res_344_; 
v___x_34254__boxed_343_ = lean_unbox(v___x_338_);
v_res_344_ = l_main___elam__0___redArg(v___x_337_, v___x_34254__boxed_343_, v_inst_339_, v_ext_340_, v_env_341_);
return v_res_344_;
}
}
LEAN_EXPORT lean_object* l_main___elam__0(lean_object* v___x_345_, uint8_t v___x_346_, lean_object* v_00_u03b1_347_, lean_object* v_00_u03b2_348_, lean_object* v_00_u03c3_349_, lean_object* v_inst_350_, lean_object* v_ext_351_, lean_object* v_env_352_){
_start:
{
lean_object* v___x_354_; 
v___x_354_ = l_main___elam__0___redArg(v___x_345_, v___x_346_, v_inst_350_, v_ext_351_, v_env_352_);
return v___x_354_;
}
}
LEAN_EXPORT lean_object* l_main___elam__0___boxed(lean_object* v___x_355_, lean_object* v___x_356_, lean_object* v_00_u03b1_357_, lean_object* v_00_u03b2_358_, lean_object* v_00_u03c3_359_, lean_object* v_inst_360_, lean_object* v_ext_361_, lean_object* v_env_362_, lean_object* v___y_363_){
_start:
{
uint8_t v___x_34334__boxed_364_; lean_object* v_res_365_; 
v___x_34334__boxed_364_ = lean_unbox(v___x_356_);
v_res_365_ = l_main___elam__0(v___x_355_, v___x_34334__boxed_364_, v_00_u03b1_357_, v_00_u03b2_358_, v_00_u03c3_359_, v_inst_360_, v_ext_361_, v_env_362_);
return v_res_365_;
}
}
static lean_object* _init_l_panic___at___00main_spec__7___closed__0(void){
_start:
{
lean_object* v___x_366_; lean_object* v___x_367_; 
v___x_366_ = l_instInhabitedError;
v___x_367_ = lean_alloc_closure((void*)(l_instInhabitedEIO___aux__1___boxed), 4, 3);
lean_closure_set(v___x_367_, 0, lean_box(0));
lean_closure_set(v___x_367_, 1, lean_box(0));
lean_closure_set(v___x_367_, 2, v___x_366_);
return v___x_367_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00main_spec__7(lean_object* v_msg_368_){
_start:
{
lean_object* v___x_370_; lean_object* v___x_19785__overap_371_; lean_object* v___x_372_; 
v___x_370_ = lean_obj_once(&l_panic___at___00main_spec__7___closed__0, &l_panic___at___00main_spec__7___closed__0_once, _init_l_panic___at___00main_spec__7___closed__0);
v___x_19785__overap_371_ = lean_panic_fn_borrowed(v___x_370_, v_msg_368_);
v___x_372_ = lean_apply_1(v___x_19785__overap_371_, lean_box(0));
return v___x_372_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00main_spec__7___boxed(lean_object* v_msg_373_, lean_object* v___y_374_){
_start:
{
lean_object* v_res_375_; 
v_res_375_ = l_panic___at___00main_spec__7(v_msg_373_);
return v_res_375_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00main_spec__10(lean_object* v_opts_376_, lean_object* v_opt_377_){
_start:
{
lean_object* v_name_378_; lean_object* v_defValue_379_; lean_object* v_map_380_; lean_object* v___x_381_; 
v_name_378_ = lean_ctor_get(v_opt_377_, 0);
v_defValue_379_ = lean_ctor_get(v_opt_377_, 1);
v_map_380_ = lean_ctor_get(v_opts_376_, 0);
v___x_381_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_380_, v_name_378_);
if (!lean_is_scalar(v___x_381_))
{
lean_object* v_val_382_; 
v_val_382_ = lean_ctor_get(v___x_381_, 0);
lean_inc(v_val_382_);
lean_dec_ref_known(v___x_381_, 1);
if (lean_obj_tag(v_val_382_) == 3)
{
lean_object* v_v_383_; 
v_v_383_ = lean_ctor_get(v_val_382_, 0);
lean_inc(v_v_383_);
lean_dec_ref_known(v_val_382_, 1);
return v_v_383_;
}
else
{
lean_dec(v_val_382_);
lean_inc(v_defValue_379_);
return v_defValue_379_;
}
}
else
{
lean_inc(v_defValue_379_);
return v_defValue_379_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00main_spec__10___boxed(lean_object* v_opts_384_, lean_object* v_opt_385_){
_start:
{
lean_object* v_res_386_; 
v_res_386_ = l_Lean_Option_get___at___00main_spec__10(v_opts_384_, v_opt_385_);
lean_dec_ref(v_opt_385_);
lean_dec_ref(v_opts_384_);
return v_res_386_;
}
}
LEAN_EXPORT lean_object* l_main___lam__0(lean_object* v_package_x3f_387_, lean_object* v_ps_388_){
_start:
{
lean_object* v_importedEntries_389_; lean_object* v___x_391_; uint8_t v_isShared_392_; uint8_t v_isSharedCheck_396_; 
v_importedEntries_389_ = lean_ctor_get(v_ps_388_, 0);
v_isSharedCheck_396_ = !lean_is_exclusive(v_ps_388_);
if (v_isSharedCheck_396_ == 0)
{
lean_object* v_unused_397_; 
v_unused_397_ = lean_ctor_get(v_ps_388_, 1);
lean_dec(v_unused_397_);
v___x_391_ = v_ps_388_;
v_isShared_392_ = v_isSharedCheck_396_;
goto v_resetjp_390_;
}
else
{
lean_inc(v_importedEntries_389_);
lean_dec(v_ps_388_);
v___x_391_ = lean_box(0);
v_isShared_392_ = v_isSharedCheck_396_;
goto v_resetjp_390_;
}
v_resetjp_390_:
{
lean_object* v___x_394_; 
if (v_isShared_392_ == 0)
{
lean_ctor_set(v___x_391_, 1, v_package_x3f_387_);
v___x_394_ = v___x_391_;
goto v_reusejp_393_;
}
else
{
lean_object* v_reuseFailAlloc_395_; 
v_reuseFailAlloc_395_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_395_, 0, v_importedEntries_389_);
lean_ctor_set(v_reuseFailAlloc_395_, 1, v_package_x3f_387_);
v___x_394_ = v_reuseFailAlloc_395_;
goto v_reusejp_393_;
}
v_reusejp_393_:
{
return v___x_394_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_modify___at___00Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00main_spec__6_spec__10(lean_object* v_a_398_, lean_object* v_x_399_){
_start:
{
if (!lean_is_scalar(v_x_399_))
{
lean_object* v_key_400_; lean_object* v_value_401_; lean_object* v_tail_402_; lean_object* v___x_404_; uint8_t v_isShared_405_; uint8_t v_isSharedCheck_435_; 
v_key_400_ = lean_ctor_get(v_x_399_, 0);
v_value_401_ = lean_ctor_get(v_x_399_, 1);
v_tail_402_ = lean_ctor_get(v_x_399_, 2);
v_isSharedCheck_435_ = !lean_is_exclusive(v_x_399_);
if (v_isSharedCheck_435_ == 0)
{
v___x_404_ = v_x_399_;
v_isShared_405_ = v_isSharedCheck_435_;
goto v_resetjp_403_;
}
else
{
lean_inc(v_tail_402_);
lean_inc(v_value_401_);
lean_inc(v_key_400_);
lean_dec(v_x_399_);
v___x_404_ = lean_box(0);
v_isShared_405_ = v_isSharedCheck_435_;
goto v_resetjp_403_;
}
v_resetjp_403_:
{
uint8_t v___x_406_; 
v___x_406_ = lean_name_eq(v_key_400_, v_a_398_);
if (v___x_406_ == 0)
{
lean_object* v___x_407_; lean_object* v___x_409_; 
v___x_407_ = l_Std_DHashMap_Internal_AssocList_Const_modify___at___00Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00main_spec__6_spec__10(v_a_398_, v_tail_402_);
if (v_isShared_405_ == 0)
{
lean_ctor_set(v___x_404_, 2, v___x_407_);
v___x_409_ = v___x_404_;
goto v_reusejp_408_;
}
else
{
lean_object* v_reuseFailAlloc_410_; 
v_reuseFailAlloc_410_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_410_, 0, v_key_400_);
lean_ctor_set(v_reuseFailAlloc_410_, 1, v_value_401_);
lean_ctor_set(v_reuseFailAlloc_410_, 2, v___x_407_);
v___x_409_ = v_reuseFailAlloc_410_;
goto v_reusejp_408_;
}
v_reusejp_408_:
{
return v___x_409_;
}
}
else
{
lean_object* v_toEffectiveImport_411_; lean_object* v_parts_412_; lean_object* v_irParts_413_; uint8_t v_needsIRTrans_414_; lean_object* v___x_416_; uint8_t v_isShared_417_; uint8_t v_isSharedCheck_434_; 
lean_dec(v_key_400_);
v_toEffectiveImport_411_ = lean_ctor_get(v_value_401_, 0);
v_parts_412_ = lean_ctor_get(v_value_401_, 1);
v_irParts_413_ = lean_ctor_get(v_value_401_, 2);
v_needsIRTrans_414_ = lean_ctor_get_uint8(v_value_401_, sizeof(void*)*3);
v_isSharedCheck_434_ = !lean_is_exclusive(v_value_401_);
if (v_isSharedCheck_434_ == 0)
{
v___x_416_ = v_value_401_;
v_isShared_417_ = v_isSharedCheck_434_;
goto v_resetjp_415_;
}
else
{
lean_inc(v_irParts_413_);
lean_inc(v_parts_412_);
lean_inc(v_toEffectiveImport_411_);
lean_dec(v_value_401_);
v___x_416_ = lean_box(0);
v_isShared_417_ = v_isSharedCheck_434_;
goto v_resetjp_415_;
}
v_resetjp_415_:
{
lean_object* v_toImport_418_; uint8_t v_hasData_419_; lean_object* v___x_421_; uint8_t v_isShared_422_; uint8_t v_isSharedCheck_433_; 
v_toImport_418_ = lean_ctor_get(v_toEffectiveImport_411_, 0);
v_hasData_419_ = lean_ctor_get_uint8(v_toEffectiveImport_411_, sizeof(void*)*1 + 1);
v_isSharedCheck_433_ = !lean_is_exclusive(v_toEffectiveImport_411_);
if (v_isSharedCheck_433_ == 0)
{
v___x_421_ = v_toEffectiveImport_411_;
v_isShared_422_ = v_isSharedCheck_433_;
goto v_resetjp_420_;
}
else
{
lean_inc(v_toImport_418_);
lean_dec(v_toEffectiveImport_411_);
v___x_421_ = lean_box(0);
v_isShared_422_ = v_isSharedCheck_433_;
goto v_resetjp_420_;
}
v_resetjp_420_:
{
uint8_t v___x_423_; lean_object* v___x_425_; 
v___x_423_ = 0;
if (v_isShared_422_ == 0)
{
v___x_425_ = v___x_421_;
goto v_reusejp_424_;
}
else
{
lean_object* v_reuseFailAlloc_432_; 
v_reuseFailAlloc_432_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v_reuseFailAlloc_432_, 0, v_toImport_418_);
lean_ctor_set_uint8(v_reuseFailAlloc_432_, sizeof(void*)*1 + 1, v_hasData_419_);
v___x_425_ = v_reuseFailAlloc_432_;
goto v_reusejp_424_;
}
v_reusejp_424_:
{
lean_object* v___x_427_; 
lean_ctor_set_uint8(v___x_425_, sizeof(void*)*1, v___x_423_);
if (v_isShared_417_ == 0)
{
lean_ctor_set(v___x_416_, 0, v___x_425_);
v___x_427_ = v___x_416_;
goto v_reusejp_426_;
}
else
{
lean_object* v_reuseFailAlloc_431_; 
v_reuseFailAlloc_431_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_431_, 0, v___x_425_);
lean_ctor_set(v_reuseFailAlloc_431_, 1, v_parts_412_);
lean_ctor_set(v_reuseFailAlloc_431_, 2, v_irParts_413_);
lean_ctor_set_uint8(v_reuseFailAlloc_431_, sizeof(void*)*3, v_needsIRTrans_414_);
v___x_427_ = v_reuseFailAlloc_431_;
goto v_reusejp_426_;
}
v_reusejp_426_:
{
lean_object* v___x_429_; 
if (v_isShared_405_ == 0)
{
lean_ctor_set(v___x_404_, 1, v___x_427_);
lean_ctor_set(v___x_404_, 0, v_a_398_);
v___x_429_ = v___x_404_;
goto v_reusejp_428_;
}
else
{
lean_object* v_reuseFailAlloc_430_; 
v_reuseFailAlloc_430_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_430_, 0, v_a_398_);
lean_ctor_set(v_reuseFailAlloc_430_, 1, v___x_427_);
lean_ctor_set(v_reuseFailAlloc_430_, 2, v_tail_402_);
v___x_429_ = v_reuseFailAlloc_430_;
goto v_reusejp_428_;
}
v_reusejp_428_:
{
return v___x_429_;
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
lean_dec(v_a_398_);
return v_x_399_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00main_spec__6_spec__9___redArg(lean_object* v_a_436_, lean_object* v_x_437_){
_start:
{
if (!lean_is_scalar(v_x_437_))
{
lean_object* v_key_439_; lean_object* v_tail_440_; uint8_t v___x_441_; 
v_key_439_ = lean_ctor_get(v_x_437_, 0);
v_tail_440_ = lean_ctor_get(v_x_437_, 2);
v___x_441_ = lean_name_eq(v_key_439_, v_a_436_);
if (v___x_441_ == 0)
{
v_x_437_ = v_tail_440_;
goto _start;
}
else
{
return v___x_441_;
}
}
else
{
uint8_t v___x_438_; 
v___x_438_ = 0;
return v___x_438_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00main_spec__6_spec__9___redArg___boxed(lean_object* v_a_443_, lean_object* v_x_444_){
_start:
{
uint8_t v_res_445_; lean_object* v_r_446_; 
v_res_445_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00main_spec__6_spec__9___redArg(v_a_443_, v_x_444_);
lean_dec(v_x_444_);
lean_dec(v_a_443_);
v_r_446_ = lean_box(v_res_445_);
return v_r_446_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00main_spec__6(lean_object* v_m_447_, lean_object* v_a_448_){
_start:
{
lean_object* v_size_449_; lean_object* v_buckets_450_; lean_object* v___x_451_; uint64_t v___y_453_; 
v_size_449_ = lean_ctor_get(v_m_447_, 0);
v_buckets_450_ = lean_ctor_get(v_m_447_, 1);
v___x_451_ = lean_array_get_size(v_buckets_450_);
if (lean_obj_tag(v_a_448_) == 0)
{
uint64_t v___x_480_; 
v___x_480_ = 1723ULL;
v___y_453_ = v___x_480_;
goto v___jp_452_;
}
else
{
uint64_t v_hash_481_; 
v_hash_481_ = lean_ctor_get_uint64(v_a_448_, sizeof(void*)*2);
v___y_453_ = v_hash_481_;
goto v___jp_452_;
}
v___jp_452_:
{
uint64_t v___x_454_; uint64_t v___x_455_; uint64_t v_fold_456_; uint64_t v___x_457_; uint64_t v___x_458_; uint64_t v___x_459_; size_t v___x_460_; size_t v___x_461_; size_t v___x_462_; size_t v___x_463_; size_t v___x_464_; lean_object* v_bucket_465_; uint8_t v___x_466_; 
v___x_454_ = 32ULL;
v___x_455_ = lean_uint64_shift_right(v___y_453_, v___x_454_);
v_fold_456_ = lean_uint64_xor(v___y_453_, v___x_455_);
v___x_457_ = 16ULL;
v___x_458_ = lean_uint64_shift_right(v_fold_456_, v___x_457_);
v___x_459_ = lean_uint64_xor(v_fold_456_, v___x_458_);
v___x_460_ = lean_uint64_to_usize(v___x_459_);
v___x_461_ = lean_usize_of_nat(v___x_451_);
v___x_462_ = ((size_t)1ULL);
v___x_463_ = lean_usize_sub(v___x_461_, v___x_462_);
v___x_464_ = lean_usize_land(v___x_460_, v___x_463_);
v_bucket_465_ = lean_array_uget_borrowed(v_buckets_450_, v___x_464_);
v___x_466_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00main_spec__6_spec__9___redArg(v_a_448_, v_bucket_465_);
if (v___x_466_ == 0)
{
lean_dec(v_a_448_);
return v_m_447_;
}
else
{
lean_object* v___x_468_; uint8_t v_isShared_469_; uint8_t v_isSharedCheck_477_; 
lean_inc(v_bucket_465_);
lean_inc_ref(v_buckets_450_);
lean_inc(v_size_449_);
v_isSharedCheck_477_ = !lean_is_exclusive(v_m_447_);
if (v_isSharedCheck_477_ == 0)
{
lean_object* v_unused_478_; lean_object* v_unused_479_; 
v_unused_478_ = lean_ctor_get(v_m_447_, 1);
lean_dec(v_unused_478_);
v_unused_479_ = lean_ctor_get(v_m_447_, 0);
lean_dec(v_unused_479_);
v___x_468_ = v_m_447_;
v_isShared_469_ = v_isSharedCheck_477_;
goto v_resetjp_467_;
}
else
{
lean_dec(v_m_447_);
v___x_468_ = lean_box(0);
v_isShared_469_ = v_isSharedCheck_477_;
goto v_resetjp_467_;
}
v_resetjp_467_:
{
lean_object* v___x_470_; lean_object* v_buckets_471_; lean_object* v_bucket_472_; lean_object* v___x_473_; lean_object* v___x_475_; 
v___x_470_ = lean_box(0);
v_buckets_471_ = lean_array_uset(v_buckets_450_, v___x_464_, v___x_470_);
v_bucket_472_ = l_Std_DHashMap_Internal_AssocList_Const_modify___at___00Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00main_spec__6_spec__10(v_a_448_, v_bucket_465_);
v___x_473_ = lean_array_uset(v_buckets_471_, v___x_464_, v_bucket_472_);
if (v_isShared_469_ == 0)
{
lean_ctor_set(v___x_468_, 1, v___x_473_);
v___x_475_ = v___x_468_;
goto v_reusejp_474_;
}
else
{
lean_object* v_reuseFailAlloc_476_; 
v_reuseFailAlloc_476_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_476_, 0, v_size_449_);
lean_ctor_set(v_reuseFailAlloc_476_, 1, v___x_473_);
v___x_475_ = v_reuseFailAlloc_476_;
goto v_reusejp_474_;
}
v_reusejp_474_:
{
return v___x_475_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_main___lam__1(lean_object* v___x_482_, lean_object* v___x_483_, uint8_t v___x_484_, lean_object* v_importArts_485_, uint8_t v___y_486_, uint8_t v___x_487_, uint8_t v___x_488_, lean_object* v_name_489_, lean_object* v___x_490_){
_start:
{
lean_object* v___x_492_; lean_object* v___x_493_; 
v___x_492_ = lean_st_mk_ref(v___x_482_);
v___x_493_ = l_Lean_importModulesCore(v___x_483_, v___x_484_, v_importArts_485_, v___y_486_, v___x_487_, v___x_488_, v___x_492_);
if (lean_ptr_tag(v___x_493_) == 0)
{
lean_object* v___x_494_; lean_object* v_moduleNameMap_495_; lean_object* v_moduleNames_496_; lean_object* v___x_498_; uint8_t v_isShared_499_; uint8_t v_isSharedCheck_506_; 
lean_dec_ref_known(v___x_493_, 1);
v___x_494_ = lean_st_ref_get(v___x_492_);
lean_dec(v___x_492_);
v_moduleNameMap_495_ = lean_ctor_get(v___x_494_, 0);
v_moduleNames_496_ = lean_ctor_get(v___x_494_, 1);
v_isSharedCheck_506_ = !lean_is_exclusive(v___x_494_);
if (v_isSharedCheck_506_ == 0)
{
v___x_498_ = v___x_494_;
v_isShared_499_ = v_isSharedCheck_506_;
goto v_resetjp_497_;
}
else
{
lean_inc(v_moduleNames_496_);
lean_inc(v_moduleNameMap_495_);
lean_dec(v___x_494_);
v___x_498_ = lean_box(0);
v_isShared_499_ = v_isSharedCheck_506_;
goto v_resetjp_497_;
}
v_resetjp_497_:
{
lean_object* v___x_500_; lean_object* v___x_502_; 
v___x_500_ = l_Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00main_spec__6(v_moduleNameMap_495_, v_name_489_);
if (v_isShared_499_ == 0)
{
lean_ctor_set(v___x_498_, 0, v___x_500_);
v___x_502_ = v___x_498_;
goto v_reusejp_501_;
}
else
{
lean_object* v_reuseFailAlloc_505_; 
v_reuseFailAlloc_505_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_505_, 0, v___x_500_);
lean_ctor_set(v_reuseFailAlloc_505_, 1, v_moduleNames_496_);
v___x_502_ = v_reuseFailAlloc_505_;
goto v_reusejp_501_;
}
v_reusejp_501_:
{
uint32_t v___x_503_; lean_object* v___x_504_; 
v___x_503_ = 0;
v___x_504_ = l_Lean_finalizeImport(v___x_502_, v___x_483_, v___x_490_, v___x_503_, v___x_487_, v___x_488_, v___x_484_, v___x_487_, v___x_487_, v___x_488_);
return v___x_504_;
}
}
}
else
{
lean_object* v_a_507_; lean_object* v___x_509_; uint8_t v_isShared_510_; uint8_t v_isSharedCheck_514_; 
lean_dec(v___x_492_);
lean_dec_ref(v___x_490_);
lean_dec(v_name_489_);
lean_dec_ref(v___x_483_);
v_a_507_ = lean_ctor_get(v___x_493_, 0);
v_isSharedCheck_514_ = !lean_is_exclusive(v___x_493_);
if (v_isSharedCheck_514_ == 0)
{
v___x_509_ = v___x_493_;
v_isShared_510_ = v_isSharedCheck_514_;
goto v_resetjp_508_;
}
else
{
lean_inc(v_a_507_);
lean_dec(v___x_493_);
v___x_509_ = lean_box(0);
v_isShared_510_ = v_isSharedCheck_514_;
goto v_resetjp_508_;
}
v_resetjp_508_:
{
lean_object* v___x_512_; 
if (v_isShared_510_ == 0)
{
v___x_512_ = v___x_509_;
goto v_reusejp_511_;
}
else
{
lean_object* v_reuseFailAlloc_513_; 
v_reuseFailAlloc_513_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_513_, 0, v_a_507_);
v___x_512_ = v_reuseFailAlloc_513_;
goto v_reusejp_511_;
}
v_reusejp_511_:
{
return v___x_512_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_main___lam__1___boxed(lean_object* v___x_515_, lean_object* v___x_516_, lean_object* v___x_517_, lean_object* v_importArts_518_, lean_object* v___y_519_, lean_object* v___x_520_, lean_object* v___x_521_, lean_object* v_name_522_, lean_object* v___x_523_, lean_object* v___y_524_){
_start:
{
uint8_t v___x_34516__boxed_525_; uint8_t v___y_34517__boxed_526_; uint8_t v___x_34518__boxed_527_; uint8_t v___x_34519__boxed_528_; lean_object* v_res_529_; 
v___x_34516__boxed_525_ = lean_unbox(v___x_517_);
v___y_34517__boxed_526_ = lean_unbox(v___y_519_);
v___x_34518__boxed_527_ = lean_unbox(v___x_520_);
v___x_34519__boxed_528_ = lean_unbox(v___x_521_);
v_res_529_ = l_main___lam__1(v___x_515_, v___x_516_, v___x_34516__boxed_525_, v_importArts_518_, v___y_34517__boxed_526_, v___x_34518__boxed_527_, v___x_34519__boxed_528_, v_name_522_, v___x_523_);
return v_res_529_;
}
}
LEAN_EXPORT lean_object* l_main___lam__2(lean_object* v___x_533_, lean_object* v___x_534_, uint16_t v___x_535_, lean_object* v_name_536_, lean_object* v_a_537_, uint8_t v___x_538_, lean_object* v___x_539_, lean_object* v_head_540_, lean_object* v___x_541_, lean_object* v___x_542_, lean_object* v___x_543_, lean_object* v___x_544_, lean_object* v___x_545_, lean_object* v___x_546_, lean_object* v___x_547_, lean_object* v___x_548_, uint8_t v___x_549_, uint8_t v___x_550_, uint8_t v___x_551_){
_start:
{
lean_object* v_a_554_; lean_object* v___x_557_; lean_object* v___x_558_; lean_object* v_fileName_560_; lean_object* v_fileMap_561_; lean_object* v_currNamespace_562_; lean_object* v_openDecls_563_; lean_object* v_initHeartbeats_564_; lean_object* v_maxHeartbeats_565_; lean_object* v_quotContext_566_; lean_object* v_currMacroScope_567_; lean_object* v_cancelTk_x3f_568_; lean_object* v_inheritedTraceOptions_569_; lean_object* v_currRecDepth_570_; lean_object* v_ref_571_; uint8_t v_suppressElabErrors_572_; uint8_t v_checkDeprecated_573_; uint8_t v_isRecordingDeps_574_; lean_object* v___x_606_; lean_object* v___x_607_; lean_object* v___x_608_; uint8_t v___y_610_; lean_object* v_env_631_; uint8_t v___x_632_; uint16_t v___x_633_; uint16_t v___x_634_; uint16_t v___x_635_; uint8_t v___x_636_; 
v___x_557_ = lean_io_get_num_heartbeats();
v___x_558_ = lean_st_mk_ref(v___x_533_);
v___x_606_ = l_Lean_inheritedTraceOptions;
v___x_607_ = lean_st_ref_get(v___x_606_);
v___x_608_ = lean_st_ref_get(v___x_558_);
v_env_631_ = lean_ctor_get(v___x_608_, 0);
lean_inc_ref(v_env_631_);
lean_dec(v___x_608_);
v___x_632_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_631_);
lean_dec_ref(v_env_631_);
v___x_633_ = 512;
v___x_634_ = lean_uint16_land(v___x_535_, v___x_633_);
v___x_635_ = 0;
v___x_636_ = lean_uint16_dec_eq(v___x_634_, v___x_635_);
if (v___x_636_ == 0)
{
if (v___x_632_ == 0)
{
v___y_610_ = v___x_538_;
goto v___jp_609_;
}
else
{
lean_dec_ref(v___x_539_);
lean_inc(v___x_542_);
v_fileName_560_ = v_head_540_;
v_fileMap_561_ = v___x_541_;
v_currNamespace_562_ = v___x_542_;
v_openDecls_563_ = v___x_543_;
v_initHeartbeats_564_ = v___x_557_;
v_maxHeartbeats_565_ = v___x_544_;
v_quotContext_566_ = v___x_542_;
v_currMacroScope_567_ = v___x_545_;
v_cancelTk_x3f_568_ = v___x_546_;
v_inheritedTraceOptions_569_ = v___x_607_;
v_currRecDepth_570_ = v___x_547_;
v_ref_571_ = v___x_548_;
v_suppressElabErrors_572_ = v___x_549_;
v_checkDeprecated_573_ = v___x_550_;
v_isRecordingDeps_574_ = v___x_549_;
goto v___jp_559_;
}
}
else
{
if (v___x_632_ == 0)
{
lean_dec_ref(v___x_539_);
lean_inc(v___x_542_);
v_fileName_560_ = v_head_540_;
v_fileMap_561_ = v___x_541_;
v_currNamespace_562_ = v___x_542_;
v_openDecls_563_ = v___x_543_;
v_initHeartbeats_564_ = v___x_557_;
v_maxHeartbeats_565_ = v___x_544_;
v_quotContext_566_ = v___x_542_;
v_currMacroScope_567_ = v___x_545_;
v_cancelTk_x3f_568_ = v___x_546_;
v_inheritedTraceOptions_569_ = v___x_607_;
v_currRecDepth_570_ = v___x_547_;
v_ref_571_ = v___x_548_;
v_suppressElabErrors_572_ = v___x_549_;
v_checkDeprecated_573_ = v___x_550_;
v_isRecordingDeps_574_ = v___x_549_;
goto v___jp_559_;
}
else
{
v___y_610_ = v___x_551_;
goto v___jp_609_;
}
}
v___jp_553_:
{
lean_object* v___x_555_; lean_object* v___x_556_; 
v___x_555_ = lean_mk_io_user_error(v_a_554_);
v___x_556_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_556_, 0, v___x_555_);
return v___x_556_;
}
v___jp_559_:
{
lean_object* v___x_575_; lean_object* v___x_576_; lean_object* v___x_577_; lean_object* v___x_578_; lean_object* v___x_579_; 
v___x_575_ = l_Lean_maxRecDepth;
v___x_576_ = l_Lean_Option_get___at___00main_spec__10(v___x_534_, v___x_575_);
v___x_577_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_577_, 0, v_fileName_560_);
lean_ctor_set(v___x_577_, 1, v_fileMap_561_);
lean_ctor_set(v___x_577_, 2, v___x_534_);
lean_ctor_set(v___x_577_, 3, v___x_576_);
lean_ctor_set(v___x_577_, 4, v_currNamespace_562_);
lean_ctor_set(v___x_577_, 5, v_openDecls_563_);
lean_ctor_set(v___x_577_, 6, v_initHeartbeats_564_);
lean_ctor_set(v___x_577_, 7, v_maxHeartbeats_565_);
lean_ctor_set(v___x_577_, 8, v_quotContext_566_);
lean_ctor_set(v___x_577_, 9, v_currMacroScope_567_);
lean_ctor_set(v___x_577_, 10, v_cancelTk_x3f_568_);
lean_ctor_set(v___x_577_, 11, v_inheritedTraceOptions_569_);
v___x_578_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_578_, 0, v___x_577_);
lean_ctor_set(v___x_578_, 1, v_currRecDepth_570_);
lean_ctor_set(v___x_578_, 2, v_ref_571_);
lean_ctor_set_uint16(v___x_578_, sizeof(void*)*3, v___x_535_);
lean_ctor_set_uint8(v___x_578_, sizeof(void*)*3 + 2, v_suppressElabErrors_572_);
lean_ctor_set_uint8(v___x_578_, sizeof(void*)*3 + 3, v_checkDeprecated_573_);
lean_ctor_set_uint8(v___x_578_, sizeof(void*)*3 + 4, v_isRecordingDeps_574_);
v___x_579_ = l_Lean_Compiler_LCNF_emitC(v_name_536_, v___x_578_, v___x_558_);
lean_dec_ref_known(v___x_578_, 3);
if (lean_ptr_tag(v___x_579_) == 0)
{
lean_object* v_a_580_; lean_object* v___x_581_; lean_object* v___x_582_; lean_object* v___x_583_; 
v_a_580_ = lean_ctor_get(v___x_579_, 0);
lean_inc(v_a_580_);
lean_dec_ref_known(v___x_579_, 1);
v___x_581_ = lean_st_ref_get(v___x_558_);
lean_dec(v___x_558_);
lean_dec(v___x_581_);
v___x_582_ = lean_string_to_utf8(v_a_580_);
v___x_583_ = lean_io_prim_handle_write(v_a_537_, v___x_582_);
lean_dec_ref(v___x_582_);
return v___x_583_;
}
else
{
lean_object* v_a_584_; lean_object* v___x_586_; uint8_t v_isShared_587_; uint8_t v_isSharedCheck_605_; 
lean_dec(v___x_558_);
v_a_584_ = lean_ctor_get(v___x_579_, 0);
v_isSharedCheck_605_ = !lean_is_exclusive(v___x_579_);
if (v_isSharedCheck_605_ == 0)
{
v___x_586_ = v___x_579_;
v_isShared_587_ = v_isSharedCheck_605_;
goto v_resetjp_585_;
}
else
{
lean_inc(v_a_584_);
lean_dec(v___x_579_);
v___x_586_ = lean_box(0);
v_isShared_587_ = v_isSharedCheck_605_;
goto v_resetjp_585_;
}
v_resetjp_585_:
{
if (lean_obj_tag(v_a_584_) == 0)
{
lean_object* v_msg_588_; lean_object* v___x_589_; lean_object* v___x_590_; lean_object* v___x_592_; 
v_msg_588_ = lean_ctor_get(v_a_584_, 1);
lean_inc_ref(v_msg_588_);
lean_dec_ref_known(v_a_584_, 2);
v___x_589_ = l_Lean_MessageData_toString(v_msg_588_);
v___x_590_ = lean_mk_io_user_error(v___x_589_);
if (v_isShared_587_ == 0)
{
lean_ctor_set(v___x_586_, 0, v___x_590_);
v___x_592_ = v___x_586_;
goto v_reusejp_591_;
}
else
{
lean_object* v_reuseFailAlloc_593_; 
v_reuseFailAlloc_593_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_593_, 0, v___x_590_);
v___x_592_ = v_reuseFailAlloc_593_;
goto v_reusejp_591_;
}
v_reusejp_591_:
{
return v___x_592_;
}
}
else
{
lean_object* v_id_594_; lean_object* v___x_595_; 
lean_del_object(v___x_586_);
v_id_594_ = lean_ctor_get(v_a_584_, 0);
lean_inc(v_id_594_);
lean_dec_ref_known(v_a_584_, 2);
v___x_595_ = l_Lean_InternalExceptionId_getName(v_id_594_);
if (lean_ptr_tag(v___x_595_) == 0)
{
lean_object* v_a_596_; lean_object* v___x_597_; lean_object* v___x_598_; lean_object* v___x_599_; 
lean_dec(v_id_594_);
v_a_596_ = lean_ctor_get(v___x_595_, 0);
lean_inc(v_a_596_);
lean_dec_ref_known(v___x_595_, 1);
v___x_597_ = ((lean_object*)(l_main___lam__2___closed__0));
v___x_598_ = l_Lean_Name_toString(v_a_596_, v___x_538_);
v___x_599_ = lean_string_append(v___x_597_, v___x_598_);
lean_dec_ref(v___x_598_);
v_a_554_ = v___x_599_;
goto v___jp_553_;
}
else
{
lean_object* v___x_600_; lean_object* v___x_601_; lean_object* v___x_602_; lean_object* v___x_603_; lean_object* v___x_604_; 
lean_dec_ref_known(v___x_595_, 1);
v___x_600_ = ((lean_object*)(l_main___lam__2___closed__1));
v___x_601_ = l_Nat_reprFast(v_id_594_);
lean_dec(v_id_594_);
v___x_602_ = lean_string_append(v___x_600_, v___x_601_);
lean_dec_ref(v___x_601_);
v___x_603_ = ((lean_object*)(l_main___lam__2___closed__2));
v___x_604_ = lean_string_append(v___x_602_, v___x_603_);
v_a_554_ = v___x_604_;
goto v___jp_553_;
}
}
}
}
}
v___jp_609_:
{
lean_object* v___x_611_; lean_object* v_env_612_; lean_object* v_nextMacroScope_613_; lean_object* v_ngen_614_; lean_object* v_auxDeclNGen_615_; lean_object* v_traceState_616_; lean_object* v_recordedDeps_617_; lean_object* v_messages_618_; lean_object* v_infoState_619_; lean_object* v_snapshotTasks_620_; lean_object* v___x_622_; uint8_t v_isShared_623_; uint8_t v_isSharedCheck_629_; 
v___x_611_ = lean_st_ref_take(v___x_558_);
v_env_612_ = lean_ctor_get(v___x_611_, 0);
v_nextMacroScope_613_ = lean_ctor_get(v___x_611_, 1);
v_ngen_614_ = lean_ctor_get(v___x_611_, 2);
v_auxDeclNGen_615_ = lean_ctor_get(v___x_611_, 3);
v_traceState_616_ = lean_ctor_get(v___x_611_, 4);
v_recordedDeps_617_ = lean_ctor_get(v___x_611_, 6);
v_messages_618_ = lean_ctor_get(v___x_611_, 7);
v_infoState_619_ = lean_ctor_get(v___x_611_, 8);
v_snapshotTasks_620_ = lean_ctor_get(v___x_611_, 9);
v_isSharedCheck_629_ = !lean_is_exclusive(v___x_611_);
if (v_isSharedCheck_629_ == 0)
{
lean_object* v_unused_630_; 
v_unused_630_ = lean_ctor_get(v___x_611_, 5);
lean_dec(v_unused_630_);
v___x_622_ = v___x_611_;
v_isShared_623_ = v_isSharedCheck_629_;
goto v_resetjp_621_;
}
else
{
lean_inc(v_snapshotTasks_620_);
lean_inc(v_infoState_619_);
lean_inc(v_messages_618_);
lean_inc(v_recordedDeps_617_);
lean_inc(v_traceState_616_);
lean_inc(v_auxDeclNGen_615_);
lean_inc(v_ngen_614_);
lean_inc(v_nextMacroScope_613_);
lean_inc(v_env_612_);
lean_dec(v___x_611_);
v___x_622_ = lean_box(0);
v_isShared_623_ = v_isSharedCheck_629_;
goto v_resetjp_621_;
}
v_resetjp_621_:
{
lean_object* v___x_624_; lean_object* v___x_626_; 
v___x_624_ = l_Lean_Kernel_enableDiag(v_env_612_, v___y_610_);
if (v_isShared_623_ == 0)
{
lean_ctor_set(v___x_622_, 5, v___x_539_);
lean_ctor_set(v___x_622_, 0, v___x_624_);
v___x_626_ = v___x_622_;
goto v_reusejp_625_;
}
else
{
lean_object* v_reuseFailAlloc_628_; 
v_reuseFailAlloc_628_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_628_, 0, v___x_624_);
lean_ctor_set(v_reuseFailAlloc_628_, 1, v_nextMacroScope_613_);
lean_ctor_set(v_reuseFailAlloc_628_, 2, v_ngen_614_);
lean_ctor_set(v_reuseFailAlloc_628_, 3, v_auxDeclNGen_615_);
lean_ctor_set(v_reuseFailAlloc_628_, 4, v_traceState_616_);
lean_ctor_set(v_reuseFailAlloc_628_, 5, v___x_539_);
lean_ctor_set(v_reuseFailAlloc_628_, 6, v_recordedDeps_617_);
lean_ctor_set(v_reuseFailAlloc_628_, 7, v_messages_618_);
lean_ctor_set(v_reuseFailAlloc_628_, 8, v_infoState_619_);
lean_ctor_set(v_reuseFailAlloc_628_, 9, v_snapshotTasks_620_);
v___x_626_ = v_reuseFailAlloc_628_;
goto v_reusejp_625_;
}
v_reusejp_625_:
{
lean_object* v___x_627_; 
v___x_627_ = lean_st_ref_put(v___x_558_, v___x_626_);
lean_inc(v___x_542_);
v_fileName_560_ = v_head_540_;
v_fileMap_561_ = v___x_541_;
v_currNamespace_562_ = v___x_542_;
v_openDecls_563_ = v___x_543_;
v_initHeartbeats_564_ = v___x_557_;
v_maxHeartbeats_565_ = v___x_544_;
v_quotContext_566_ = v___x_542_;
v_currMacroScope_567_ = v___x_545_;
v_cancelTk_x3f_568_ = v___x_546_;
v_inheritedTraceOptions_569_ = v___x_607_;
v_currRecDepth_570_ = v___x_547_;
v_ref_571_ = v___x_548_;
v_suppressElabErrors_572_ = v___x_549_;
v_checkDeprecated_573_ = v___x_550_;
v_isRecordingDeps_574_ = v___x_549_;
goto v___jp_559_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_main___lam__2___boxed(lean_object** _args){
lean_object* v___x_637_ = _args[0];
lean_object* v___x_638_ = _args[1];
lean_object* v___x_639_ = _args[2];
lean_object* v_name_640_ = _args[3];
lean_object* v_a_641_ = _args[4];
lean_object* v___x_642_ = _args[5];
lean_object* v___x_643_ = _args[6];
lean_object* v_head_644_ = _args[7];
lean_object* v___x_645_ = _args[8];
lean_object* v___x_646_ = _args[9];
lean_object* v___x_647_ = _args[10];
lean_object* v___x_648_ = _args[11];
lean_object* v___x_649_ = _args[12];
lean_object* v___x_650_ = _args[13];
lean_object* v___x_651_ = _args[14];
lean_object* v___x_652_ = _args[15];
lean_object* v___x_653_ = _args[16];
lean_object* v___x_654_ = _args[17];
lean_object* v___x_655_ = _args[18];
lean_object* v___y_656_ = _args[19];
_start:
{
uint16_t v___x_34589__boxed_657_; uint8_t v___x_34591__boxed_658_; uint8_t v___x_34602__boxed_659_; uint8_t v___x_34603__boxed_660_; uint8_t v___x_34604__boxed_661_; lean_object* v_res_662_; 
v___x_34589__boxed_657_ = lean_unbox(v___x_639_);
v___x_34591__boxed_658_ = lean_unbox(v___x_642_);
v___x_34602__boxed_659_ = lean_unbox(v___x_653_);
v___x_34603__boxed_660_ = lean_unbox(v___x_654_);
v___x_34604__boxed_661_ = lean_unbox(v___x_655_);
v_res_662_ = l_main___lam__2(v___x_637_, v___x_638_, v___x_34589__boxed_657_, v_name_640_, v_a_641_, v___x_34591__boxed_658_, v___x_643_, v_head_644_, v___x_645_, v___x_646_, v___x_647_, v___x_648_, v___x_649_, v___x_650_, v___x_651_, v___x_652_, v___x_34602__boxed_659_, v___x_34603__boxed_660_, v___x_34604__boxed_661_);
lean_dec(v_a_641_);
return v_res_662_;
}
}
LEAN_EXPORT lean_object* l_main___lam__3(lean_object* v___x_663_, lean_object* v_x_664_){
_start:
{
lean_inc_ref(v___x_663_);
return v___x_663_;
}
}
LEAN_EXPORT lean_object* l_main___lam__3___boxed(lean_object* v___x_665_, lean_object* v_x_666_){
_start:
{
lean_object* v_res_667_; 
v_res_667_ = l_main___lam__3(v___x_665_, v_x_666_);
lean_dec_ref(v_x_666_);
lean_dec_ref(v___x_665_);
return v_res_667_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__21(lean_object* v_a_668_, lean_object* v_as_669_, size_t v_i_670_, size_t v_stop_671_, lean_object* v_b_672_){
_start:
{
lean_object* v___y_674_; uint8_t v___x_678_; 
v___x_678_ = lean_usize_dec_eq(v_i_670_, v_stop_671_);
if (v___x_678_ == 0)
{
lean_object* v___x_679_; lean_object* v_name_680_; uint8_t v___x_681_; 
v___x_679_ = lean_array_uget_borrowed(v_as_669_, v_i_670_);
v_name_680_ = lean_ctor_get(v___x_679_, 0);
lean_inc(v_name_680_);
v___x_681_ = l_Lean_isExtern(v_a_668_, v_name_680_);
if (v___x_681_ == 0)
{
v___y_674_ = v_b_672_;
goto v___jp_673_;
}
else
{
lean_object* v___x_682_; 
lean_inc(v___x_679_);
v___x_682_ = lean_array_push(v_b_672_, v___x_679_);
v___y_674_ = v___x_682_;
goto v___jp_673_;
}
}
else
{
return v_b_672_;
}
v___jp_673_:
{
size_t v___x_675_; size_t v___x_676_; 
v___x_675_ = ((size_t)1ULL);
v___x_676_ = lean_usize_add(v_i_670_, v___x_675_);
v_i_670_ = v___x_676_;
v_b_672_ = v___y_674_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__21___boxed(lean_object* v_a_683_, lean_object* v_as_684_, lean_object* v_i_685_, lean_object* v_stop_686_, lean_object* v_b_687_){
_start:
{
size_t v_i_boxed_688_; size_t v_stop_boxed_689_; lean_object* v_res_690_; 
v_i_boxed_688_ = lean_unbox_usize(v_i_685_);
lean_dec(v_i_685_);
v_stop_boxed_689_ = lean_unbox_usize(v_stop_686_);
lean_dec(v_stop_686_);
v_res_690_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__21(v_a_683_, v_as_684_, v_i_boxed_688_, v_stop_boxed_689_, v_b_687_);
lean_dec_ref(v_as_684_);
lean_dec_ref(v_a_683_);
return v_res_690_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__3_spec__4(lean_object* v_o_694_, lean_object* v_k_695_, uint8_t v_v_696_){
_start:
{
lean_object* v_map_697_; uint8_t v_hasTrace_698_; lean_object* v___x_700_; uint8_t v_isShared_701_; uint8_t v_isSharedCheck_712_; 
v_map_697_ = lean_ctor_get(v_o_694_, 0);
v_hasTrace_698_ = lean_ctor_get_uint8(v_o_694_, sizeof(void*)*1);
v_isSharedCheck_712_ = !lean_is_exclusive(v_o_694_);
if (v_isSharedCheck_712_ == 0)
{
v___x_700_ = v_o_694_;
v_isShared_701_ = v_isSharedCheck_712_;
goto v_resetjp_699_;
}
else
{
lean_inc(v_map_697_);
lean_dec(v_o_694_);
v___x_700_ = lean_box(0);
v_isShared_701_ = v_isSharedCheck_712_;
goto v_resetjp_699_;
}
v_resetjp_699_:
{
lean_object* v___x_702_; lean_object* v___x_703_; 
v___x_702_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_702_, 0, v_v_696_);
lean_inc(v_k_695_);
v___x_703_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_695_, v___x_702_, v_map_697_);
if (v_hasTrace_698_ == 0)
{
lean_object* v___x_704_; uint8_t v___x_705_; lean_object* v___x_707_; 
v___x_704_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__3_spec__4___closed__1));
v___x_705_ = l_Lean_Name_isPrefixOf(v___x_704_, v_k_695_);
lean_dec(v_k_695_);
if (v_isShared_701_ == 0)
{
lean_ctor_set(v___x_700_, 0, v___x_703_);
v___x_707_ = v___x_700_;
goto v_reusejp_706_;
}
else
{
lean_object* v_reuseFailAlloc_708_; 
v_reuseFailAlloc_708_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_708_, 0, v___x_703_);
v___x_707_ = v_reuseFailAlloc_708_;
goto v_reusejp_706_;
}
v_reusejp_706_:
{
lean_ctor_set_uint8(v___x_707_, sizeof(void*)*1, v___x_705_);
return v___x_707_;
}
}
else
{
lean_object* v___x_710_; 
lean_dec(v_k_695_);
if (v_isShared_701_ == 0)
{
lean_ctor_set(v___x_700_, 0, v___x_703_);
v___x_710_ = v___x_700_;
goto v_reusejp_709_;
}
else
{
lean_object* v_reuseFailAlloc_711_; 
v_reuseFailAlloc_711_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_711_, 0, v___x_703_);
lean_ctor_set_uint8(v_reuseFailAlloc_711_, sizeof(void*)*1, v_hasTrace_698_);
v___x_710_ = v_reuseFailAlloc_711_;
goto v_reusejp_709_;
}
v_reusejp_709_:
{
return v___x_710_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__3_spec__4___boxed(lean_object* v_o_713_, lean_object* v_k_714_, lean_object* v_v_715_){
_start:
{
uint8_t v_v_boxed_716_; lean_object* v_res_717_; 
v_v_boxed_716_ = lean_unbox(v_v_715_);
v_res_717_ = l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__3_spec__4(v_o_713_, v_k_714_, v_v_boxed_716_);
return v_res_717_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00main_spec__3(lean_object* v_opts_718_, lean_object* v_opt_719_, uint8_t v_val_720_){
_start:
{
lean_object* v_name_721_; lean_object* v___x_722_; 
v_name_721_ = lean_ctor_get(v_opt_719_, 0);
lean_inc(v_name_721_);
lean_dec_ref(v_opt_719_);
v___x_722_ = l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__3_spec__4(v_opts_718_, v_name_721_, v_val_720_);
return v___x_722_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00main_spec__3___boxed(lean_object* v_opts_723_, lean_object* v_opt_724_, lean_object* v_val_725_){
_start:
{
uint8_t v_val_boxed_726_; lean_object* v_res_727_; 
v_val_boxed_726_ = lean_unbox(v_val_725_);
v_res_727_ = l_Lean_Option_set___at___00main_spec__3(v_opts_723_, v_opt_724_, v_val_boxed_726_);
return v_res_727_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__2___redArg(lean_object* v_as_x27_729_, lean_object* v_b_730_){
_start:
{
if (!lean_is_scalar(v_as_x27_729_))
{
lean_object* v_head_733_; lean_object* v_tail_734_; lean_object* v_fst_735_; lean_object* v_snd_736_; lean_object* v___x_738_; uint8_t v_isShared_739_; uint8_t v_isSharedCheck_761_; 
v_head_733_ = lean_ctor_get(v_as_x27_729_, 0);
v_tail_734_ = lean_ctor_get(v_as_x27_729_, 1);
v_fst_735_ = lean_ctor_get(v_b_730_, 0);
v_snd_736_ = lean_ctor_get(v_b_730_, 1);
v_isSharedCheck_761_ = !lean_is_exclusive(v_b_730_);
if (v_isSharedCheck_761_ == 0)
{
v___x_738_ = v_b_730_;
v_isShared_739_ = v_isSharedCheck_761_;
goto v_resetjp_737_;
}
else
{
lean_inc(v_snd_736_);
lean_inc(v_fst_735_);
lean_dec(v_b_730_);
v___x_738_ = lean_box(0);
v_isShared_739_ = v_isSharedCheck_761_;
goto v_resetjp_737_;
}
v_resetjp_737_:
{
lean_object* v___x_740_; uint8_t v___x_741_; 
v___x_740_ = ((lean_object*)(l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__0));
v___x_741_ = lean_string_dec_eq(v_head_733_, v___x_740_);
if (v___x_741_ == 0)
{
lean_object* v___x_742_; 
lean_inc(v_head_733_);
v___x_742_ = l___private_LeanIR_0__setConfigOption(v_snd_736_, v_head_733_);
if (lean_ptr_tag(v___x_742_) == 0)
{
lean_object* v_a_743_; lean_object* v___x_745_; 
v_a_743_ = lean_ctor_get(v___x_742_, 0);
lean_inc(v_a_743_);
lean_dec_ref_known(v___x_742_, 1);
if (v_isShared_739_ == 0)
{
lean_ctor_set(v___x_738_, 1, v_a_743_);
v___x_745_ = v___x_738_;
goto v_reusejp_744_;
}
else
{
lean_object* v_reuseFailAlloc_747_; 
v_reuseFailAlloc_747_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_747_, 0, v_fst_735_);
lean_ctor_set(v_reuseFailAlloc_747_, 1, v_a_743_);
v___x_745_ = v_reuseFailAlloc_747_;
goto v_reusejp_744_;
}
v_reusejp_744_:
{
v_as_x27_729_ = v_tail_734_;
v_b_730_ = v___x_745_;
goto _start;
}
}
else
{
lean_object* v_a_748_; lean_object* v___x_750_; uint8_t v_isShared_751_; uint8_t v_isSharedCheck_755_; 
lean_del_object(v___x_738_);
lean_dec(v_fst_735_);
v_a_748_ = lean_ctor_get(v___x_742_, 0);
v_isSharedCheck_755_ = !lean_is_exclusive(v___x_742_);
if (v_isSharedCheck_755_ == 0)
{
v___x_750_ = v___x_742_;
v_isShared_751_ = v_isSharedCheck_755_;
goto v_resetjp_749_;
}
else
{
lean_inc(v_a_748_);
lean_dec(v___x_742_);
v___x_750_ = lean_box(0);
v_isShared_751_ = v_isSharedCheck_755_;
goto v_resetjp_749_;
}
v_resetjp_749_:
{
lean_object* v___x_753_; 
if (v_isShared_751_ == 0)
{
v___x_753_ = v___x_750_;
goto v_reusejp_752_;
}
else
{
lean_object* v_reuseFailAlloc_754_; 
v_reuseFailAlloc_754_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_754_, 0, v_a_748_);
v___x_753_ = v_reuseFailAlloc_754_;
goto v_reusejp_752_;
}
v_reusejp_752_:
{
return v___x_753_;
}
}
}
}
else
{
lean_object* v___x_756_; lean_object* v___x_758_; 
lean_dec(v_fst_735_);
v___x_756_ = lean_box(v___x_741_);
if (v_isShared_739_ == 0)
{
lean_ctor_set(v___x_738_, 0, v___x_756_);
v___x_758_ = v___x_738_;
goto v_reusejp_757_;
}
else
{
lean_object* v_reuseFailAlloc_760_; 
v_reuseFailAlloc_760_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_760_, 0, v___x_756_);
lean_ctor_set(v_reuseFailAlloc_760_, 1, v_snd_736_);
v___x_758_ = v_reuseFailAlloc_760_;
goto v_reusejp_757_;
}
v_reusejp_757_:
{
v_as_x27_729_ = v_tail_734_;
v_b_730_ = v___x_758_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_732_; 
v___x_732_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_732_, 0, v_b_730_);
return v___x_732_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__2___redArg___boxed(lean_object* v_as_x27_762_, lean_object* v_b_763_, lean_object* v___y_764_){
_start:
{
lean_object* v_res_765_; 
v_res_765_ = l_List_forIn_x27_loop___at___00main_spec__2___redArg(v_as_x27_762_, v_b_763_);
lean_dec(v_as_x27_762_);
return v_res_765_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__4(lean_object* v_x2_766_, lean_object* v_as_767_, size_t v_i_768_, size_t v_stop_769_, lean_object* v_b_770_){
_start:
{
uint8_t v___x_771_; 
v___x_771_ = lean_usize_dec_eq(v_i_768_, v_stop_769_);
if (v___x_771_ == 0)
{
lean_object* v___x_772_; lean_object* v___x_773_; size_t v___x_774_; size_t v___x_775_; 
v___x_772_ = lean_array_uget_borrowed(v_as_767_, v_i_768_);
lean_inc_ref(v_x2_766_);
lean_inc(v___x_772_);
v___x_773_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v___x_772_, v_x2_766_, v_b_770_);
v___x_774_ = ((size_t)1ULL);
v___x_775_ = lean_usize_add(v_i_768_, v___x_774_);
v_i_768_ = v___x_775_;
v_b_770_ = v___x_773_;
goto _start;
}
else
{
lean_dec_ref(v_x2_766_);
return v_b_770_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__4___boxed(lean_object* v_x2_777_, lean_object* v_as_778_, lean_object* v_i_779_, lean_object* v_stop_780_, lean_object* v_b_781_){
_start:
{
size_t v_i_boxed_782_; size_t v_stop_boxed_783_; lean_object* v_res_784_; 
v_i_boxed_782_ = lean_unbox_usize(v_i_779_);
lean_dec(v_i_779_);
v_stop_boxed_783_ = lean_unbox_usize(v_stop_780_);
lean_dec(v_stop_780_);
v_res_784_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__4(v_x2_777_, v_as_778_, v_i_boxed_782_, v_stop_boxed_783_, v_b_781_);
lean_dec_ref(v_as_778_);
return v_res_784_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__16(lean_object* v_as_785_, size_t v_i_786_, size_t v_stop_787_, lean_object* v_b_788_){
_start:
{
lean_object* v___y_790_; uint8_t v___x_794_; 
v___x_794_ = lean_usize_dec_eq(v_i_786_, v_stop_787_);
if (v___x_794_ == 0)
{
lean_object* v___x_795_; lean_object* v_declNames_796_; lean_object* v___x_797_; lean_object* v___x_798_; uint8_t v___x_799_; 
v___x_795_ = lean_array_uget_borrowed(v_as_785_, v_i_786_);
v_declNames_796_ = lean_ctor_get(v___x_795_, 0);
v___x_797_ = lean_unsigned_to_nat(0u);
v___x_798_ = lean_array_get_size(v_declNames_796_);
v___x_799_ = lean_nat_dec_lt(v___x_797_, v___x_798_);
if (v___x_799_ == 0)
{
v___y_790_ = v_b_788_;
goto v___jp_789_;
}
else
{
size_t v___x_800_; size_t v___x_801_; lean_object* v___x_802_; 
v___x_800_ = ((size_t)0ULL);
v___x_801_ = lean_usize_of_nat(v___x_798_);
lean_inc(v___x_795_);
v___x_802_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__4(v___x_795_, v_declNames_796_, v___x_800_, v___x_801_, v_b_788_);
v___y_790_ = v___x_802_;
goto v___jp_789_;
}
}
else
{
return v_b_788_;
}
v___jp_789_:
{
size_t v___x_791_; size_t v___x_792_; 
v___x_791_ = ((size_t)1ULL);
v___x_792_ = lean_usize_add(v_i_786_, v___x_791_);
v_i_786_ = v___x_792_;
v_b_788_ = v___y_790_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__16___boxed(lean_object* v_as_803_, lean_object* v_i_804_, lean_object* v_stop_805_, lean_object* v_b_806_){
_start:
{
size_t v_i_boxed_807_; size_t v_stop_boxed_808_; lean_object* v_res_809_; 
v_i_boxed_807_ = lean_unbox_usize(v_i_804_);
lean_dec(v_i_804_);
v_stop_boxed_808_ = lean_unbox_usize(v_stop_805_);
lean_dec(v_stop_805_);
v_res_809_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__16(v_as_803_, v_i_boxed_807_, v_stop_boxed_808_, v_b_806_);
lean_dec_ref(v_as_803_);
return v_res_809_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__52_spec__64___redArg(lean_object* v_x_810_, lean_object* v_x_811_, lean_object* v_x_812_, lean_object* v_x_813_){
_start:
{
lean_object* v_ks_814_; lean_object* v_vs_815_; lean_object* v___x_817_; uint8_t v_isShared_818_; uint8_t v_isSharedCheck_839_; 
v_ks_814_ = lean_ctor_get(v_x_810_, 0);
v_vs_815_ = lean_ctor_get(v_x_810_, 1);
v_isSharedCheck_839_ = !lean_is_exclusive(v_x_810_);
if (v_isSharedCheck_839_ == 0)
{
v___x_817_ = v_x_810_;
v_isShared_818_ = v_isSharedCheck_839_;
goto v_resetjp_816_;
}
else
{
lean_inc(v_vs_815_);
lean_inc(v_ks_814_);
lean_dec(v_x_810_);
v___x_817_ = lean_box(0);
v_isShared_818_ = v_isSharedCheck_839_;
goto v_resetjp_816_;
}
v_resetjp_816_:
{
lean_object* v___x_819_; uint8_t v___x_820_; 
v___x_819_ = lean_array_get_size(v_ks_814_);
v___x_820_ = lean_nat_dec_lt(v_x_811_, v___x_819_);
if (v___x_820_ == 0)
{
lean_object* v___x_821_; lean_object* v___x_822_; lean_object* v___x_824_; 
lean_dec(v_x_811_);
v___x_821_ = lean_array_push(v_ks_814_, v_x_812_);
v___x_822_ = lean_array_push(v_vs_815_, v_x_813_);
if (v_isShared_818_ == 0)
{
lean_ctor_set(v___x_817_, 1, v___x_822_);
lean_ctor_set(v___x_817_, 0, v___x_821_);
v___x_824_ = v___x_817_;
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
else
{
lean_object* v_k_x27_826_; uint8_t v___x_827_; 
v_k_x27_826_ = lean_array_fget_borrowed(v_ks_814_, v_x_811_);
v___x_827_ = lean_name_eq(v_x_812_, v_k_x27_826_);
if (v___x_827_ == 0)
{
lean_object* v___x_829_; 
if (v_isShared_818_ == 0)
{
v___x_829_ = v___x_817_;
goto v_reusejp_828_;
}
else
{
lean_object* v_reuseFailAlloc_833_; 
v_reuseFailAlloc_833_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_833_, 0, v_ks_814_);
lean_ctor_set(v_reuseFailAlloc_833_, 1, v_vs_815_);
v___x_829_ = v_reuseFailAlloc_833_;
goto v_reusejp_828_;
}
v_reusejp_828_:
{
lean_object* v___x_830_; lean_object* v___x_831_; 
v___x_830_ = lean_unsigned_to_nat(1u);
v___x_831_ = lean_nat_add(v_x_811_, v___x_830_);
lean_dec(v_x_811_);
v_x_810_ = v___x_829_;
v_x_811_ = v___x_831_;
goto _start;
}
}
else
{
lean_object* v___x_834_; lean_object* v___x_835_; lean_object* v___x_837_; 
v___x_834_ = lean_array_fset(v_ks_814_, v_x_811_, v_x_812_);
v___x_835_ = lean_array_fset(v_vs_815_, v_x_811_, v_x_813_);
lean_dec(v_x_811_);
if (v_isShared_818_ == 0)
{
lean_ctor_set(v___x_817_, 1, v___x_835_);
lean_ctor_set(v___x_817_, 0, v___x_834_);
v___x_837_ = v___x_817_;
goto v_reusejp_836_;
}
else
{
lean_object* v_reuseFailAlloc_838_; 
v_reuseFailAlloc_838_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_838_, 0, v___x_834_);
lean_ctor_set(v_reuseFailAlloc_838_, 1, v___x_835_);
v___x_837_ = v_reuseFailAlloc_838_;
goto v_reusejp_836_;
}
v_reusejp_836_:
{
return v___x_837_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__52___redArg(lean_object* v_n_840_, lean_object* v_k_841_, lean_object* v_v_842_){
_start:
{
lean_object* v___x_843_; lean_object* v___x_844_; 
v___x_843_ = lean_unsigned_to_nat(0u);
v___x_844_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__52_spec__64___redArg(v_n_840_, v___x_843_, v_k_841_, v_v_842_);
return v___x_844_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38___redArg___closed__0(void){
_start:
{
lean_object* v___x_845_; 
v___x_845_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_845_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38___redArg(lean_object* v_x_846_, size_t v_x_847_, size_t v_x_848_, lean_object* v_x_849_, lean_object* v_x_850_){
_start:
{
if (lean_ptr_tag(v_x_846_) == 0)
{
lean_object* v_es_851_; size_t v___x_852_; size_t v___x_853_; lean_object* v_j_854_; lean_object* v___x_855_; uint8_t v___x_856_; 
v_es_851_ = lean_ctor_get(v_x_846_, 0);
v___x_852_ = ((size_t)31ULL);
v___x_853_ = lean_usize_land(v_x_847_, v___x_852_);
v_j_854_ = lean_usize_to_nat(v___x_853_);
v___x_855_ = lean_array_get_size(v_es_851_);
v___x_856_ = lean_nat_dec_lt(v_j_854_, v___x_855_);
if (v___x_856_ == 0)
{
lean_dec(v_j_854_);
lean_dec(v_x_850_);
lean_dec(v_x_849_);
return v_x_846_;
}
else
{
lean_object* v___x_858_; uint8_t v_isShared_859_; uint8_t v_isSharedCheck_896_; 
lean_inc_ref(v_es_851_);
v_isSharedCheck_896_ = !lean_is_exclusive(v_x_846_);
if (v_isSharedCheck_896_ == 0)
{
lean_object* v_unused_897_; 
v_unused_897_ = lean_ctor_get(v_x_846_, 0);
lean_dec(v_unused_897_);
v___x_858_ = v_x_846_;
v_isShared_859_ = v_isSharedCheck_896_;
goto v_resetjp_857_;
}
else
{
lean_dec(v_x_846_);
v___x_858_ = lean_box(0);
v_isShared_859_ = v_isSharedCheck_896_;
goto v_resetjp_857_;
}
v_resetjp_857_:
{
lean_object* v_xs_860_; lean_object* v_v_861_; lean_object* v___x_862_; lean_object* v_xs_x27_863_; lean_object* v___y_865_; 
v_xs_860_ = lean_ensure_exclusive_array(v_es_851_);
v_v_861_ = lean_array_fget_borrowed(v_xs_860_, v_j_854_);
v___x_862_ = lean_box(0);
v_xs_x27_863_ = lean_array_fset_exclusive_no_dec(v_xs_860_, v_j_854_, v___x_862_);
switch(lean_obj_tag(v_v_861_))
{
case 0:
{
lean_object* v_key_870_; lean_object* v_val_871_; lean_object* v___x_873_; uint8_t v_isShared_874_; uint8_t v_isSharedCheck_881_; 
v_key_870_ = lean_ctor_get(v_v_861_, 0);
v_val_871_ = lean_ctor_get(v_v_861_, 1);
v_isSharedCheck_881_ = !lean_is_exclusive(v_v_861_);
if (v_isSharedCheck_881_ == 0)
{
v___x_873_ = v_v_861_;
v_isShared_874_ = v_isSharedCheck_881_;
goto v_resetjp_872_;
}
else
{
lean_inc(v_val_871_);
lean_inc(v_key_870_);
lean_dec(v_v_861_);
v___x_873_ = lean_box(0);
v_isShared_874_ = v_isSharedCheck_881_;
goto v_resetjp_872_;
}
v_resetjp_872_:
{
uint8_t v___x_875_; 
v___x_875_ = lean_name_eq(v_x_849_, v_key_870_);
if (v___x_875_ == 0)
{
lean_object* v___x_876_; lean_object* v___x_877_; 
lean_del_object(v___x_873_);
v___x_876_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_870_, v_val_871_, v_x_849_, v_x_850_);
v___x_877_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_877_, 0, v___x_876_);
v___y_865_ = v___x_877_;
goto v___jp_864_;
}
else
{
lean_object* v___x_879_; 
lean_dec(v_val_871_);
lean_dec(v_key_870_);
if (v_isShared_874_ == 0)
{
lean_ctor_set(v___x_873_, 1, v_x_850_);
lean_ctor_set(v___x_873_, 0, v_x_849_);
v___x_879_ = v___x_873_;
goto v_reusejp_878_;
}
else
{
lean_object* v_reuseFailAlloc_880_; 
v_reuseFailAlloc_880_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_880_, 0, v_x_849_);
lean_ctor_set(v_reuseFailAlloc_880_, 1, v_x_850_);
v___x_879_ = v_reuseFailAlloc_880_;
goto v_reusejp_878_;
}
v_reusejp_878_:
{
v___y_865_ = v___x_879_;
goto v___jp_864_;
}
}
}
}
case 1:
{
lean_object* v_node_882_; lean_object* v___x_884_; uint8_t v_isShared_885_; uint8_t v_isSharedCheck_894_; 
v_node_882_ = lean_ctor_get(v_v_861_, 0);
v_isSharedCheck_894_ = !lean_is_exclusive(v_v_861_);
if (v_isSharedCheck_894_ == 0)
{
v___x_884_ = v_v_861_;
v_isShared_885_ = v_isSharedCheck_894_;
goto v_resetjp_883_;
}
else
{
lean_inc(v_node_882_);
lean_dec(v_v_861_);
v___x_884_ = lean_box(0);
v_isShared_885_ = v_isSharedCheck_894_;
goto v_resetjp_883_;
}
v_resetjp_883_:
{
size_t v___x_886_; size_t v___x_887_; size_t v___x_888_; size_t v___x_889_; lean_object* v___x_890_; lean_object* v___x_892_; 
v___x_886_ = ((size_t)5ULL);
v___x_887_ = lean_usize_shift_right(v_x_847_, v___x_886_);
v___x_888_ = ((size_t)1ULL);
v___x_889_ = lean_usize_add(v_x_848_, v___x_888_);
v___x_890_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38___redArg(v_node_882_, v___x_887_, v___x_889_, v_x_849_, v_x_850_);
if (v_isShared_885_ == 0)
{
lean_ctor_set(v___x_884_, 0, v___x_890_);
v___x_892_ = v___x_884_;
goto v_reusejp_891_;
}
else
{
lean_object* v_reuseFailAlloc_893_; 
v_reuseFailAlloc_893_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_893_, 0, v___x_890_);
v___x_892_ = v_reuseFailAlloc_893_;
goto v_reusejp_891_;
}
v_reusejp_891_:
{
v___y_865_ = v___x_892_;
goto v___jp_864_;
}
}
}
case 2:
{
lean_object* v___x_895_; 
v___x_895_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_895_, 0, v_x_849_);
lean_ctor_set(v___x_895_, 1, v_x_850_);
v___y_865_ = v___x_895_;
goto v___jp_864_;
}
default: LEAN_UNREACHABLE();
}
v___jp_864_:
{
lean_object* v___x_866_; lean_object* v___x_868_; 
v___x_866_ = lean_array_fset(v_xs_x27_863_, v_j_854_, v___y_865_);
lean_dec(v_j_854_);
if (v_isShared_859_ == 0)
{
lean_ctor_set(v___x_858_, 0, v___x_866_);
v___x_868_ = v___x_858_;
goto v_reusejp_867_;
}
else
{
lean_object* v_reuseFailAlloc_869_; 
v_reuseFailAlloc_869_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_869_, 0, v___x_866_);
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
else
{
lean_object* v_ks_898_; lean_object* v_vs_899_; lean_object* v___x_901_; uint8_t v_isShared_902_; uint8_t v_isSharedCheck_917_; 
v_ks_898_ = lean_ctor_get(v_x_846_, 0);
v_vs_899_ = lean_ctor_get(v_x_846_, 1);
v_isSharedCheck_917_ = !lean_is_exclusive(v_x_846_);
if (v_isSharedCheck_917_ == 0)
{
v___x_901_ = v_x_846_;
v_isShared_902_ = v_isSharedCheck_917_;
goto v_resetjp_900_;
}
else
{
lean_inc(v_vs_899_);
lean_inc(v_ks_898_);
lean_dec(v_x_846_);
v___x_901_ = lean_box(0);
v_isShared_902_ = v_isSharedCheck_917_;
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
lean_object* v_reuseFailAlloc_916_; 
v_reuseFailAlloc_916_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_916_, 0, v_ks_898_);
lean_ctor_set(v_reuseFailAlloc_916_, 1, v_vs_899_);
v___x_904_ = v_reuseFailAlloc_916_;
goto v_reusejp_903_;
}
v_reusejp_903_:
{
lean_object* v_newNode_905_; size_t v___x_906_; uint8_t v___x_907_; 
v_newNode_905_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__52___redArg(v___x_904_, v_x_849_, v_x_850_);
v___x_906_ = ((size_t)7ULL);
v___x_907_ = lean_usize_dec_le(v___x_906_, v_x_848_);
if (v___x_907_ == 0)
{
lean_object* v___x_908_; lean_object* v___x_909_; uint8_t v___x_910_; 
v___x_908_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_905_);
v___x_909_ = lean_unsigned_to_nat(4u);
v___x_910_ = lean_nat_dec_lt(v___x_908_, v___x_909_);
lean_dec(v___x_908_);
if (v___x_910_ == 0)
{
lean_object* v_ks_911_; lean_object* v_vs_912_; lean_object* v___x_913_; lean_object* v___x_914_; lean_object* v___x_915_; 
v_ks_911_ = lean_ctor_get(v_newNode_905_, 0);
lean_inc_ref(v_ks_911_);
v_vs_912_ = lean_ctor_get(v_newNode_905_, 1);
lean_inc_ref(v_vs_912_);
lean_dec_ref(v_newNode_905_);
v___x_913_ = lean_unsigned_to_nat(0u);
v___x_914_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38___redArg___closed__0);
v___x_915_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__53___redArg(v_x_848_, v_ks_911_, v_vs_912_, v___x_913_, v___x_914_);
lean_dec_ref(v_vs_912_);
lean_dec_ref(v_ks_911_);
return v___x_915_;
}
else
{
return v_newNode_905_;
}
}
else
{
return v_newNode_905_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__53___redArg(size_t v_depth_918_, lean_object* v_keys_919_, lean_object* v_vals_920_, lean_object* v_i_921_, lean_object* v_entries_922_){
_start:
{
lean_object* v___x_923_; uint8_t v___x_924_; 
v___x_923_ = lean_array_get_size(v_keys_919_);
v___x_924_ = lean_nat_dec_lt(v_i_921_, v___x_923_);
if (v___x_924_ == 0)
{
lean_dec(v_i_921_);
return v_entries_922_;
}
else
{
lean_object* v_k_925_; lean_object* v_v_926_; uint64_t v___y_928_; 
v_k_925_ = lean_array_fget_borrowed(v_keys_919_, v_i_921_);
v_v_926_ = lean_array_fget_borrowed(v_vals_920_, v_i_921_);
if (lean_obj_tag(v_k_925_) == 0)
{
uint64_t v___x_939_; 
v___x_939_ = 1723ULL;
v___y_928_ = v___x_939_;
goto v___jp_927_;
}
else
{
uint64_t v_hash_940_; 
v_hash_940_ = lean_ctor_get_uint64(v_k_925_, sizeof(void*)*2);
v___y_928_ = v_hash_940_;
goto v___jp_927_;
}
v___jp_927_:
{
size_t v_h_929_; size_t v___x_930_; lean_object* v___x_931_; size_t v___x_932_; size_t v___x_933_; size_t v___x_934_; size_t v_h_935_; lean_object* v___x_936_; lean_object* v___x_937_; 
v_h_929_ = lean_uint64_to_usize(v___y_928_);
v___x_930_ = ((size_t)5ULL);
v___x_931_ = lean_unsigned_to_nat(1u);
v___x_932_ = ((size_t)1ULL);
v___x_933_ = lean_usize_sub(v_depth_918_, v___x_932_);
v___x_934_ = lean_usize_mul(v___x_930_, v___x_933_);
v_h_935_ = lean_usize_shift_right(v_h_929_, v___x_934_);
v___x_936_ = lean_nat_add(v_i_921_, v___x_931_);
lean_dec(v_i_921_);
lean_inc(v_v_926_);
lean_inc(v_k_925_);
v___x_937_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38___redArg(v_entries_922_, v_h_935_, v_depth_918_, v_k_925_, v_v_926_);
v_i_921_ = v___x_936_;
v_entries_922_ = v___x_937_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__53___redArg___boxed(lean_object* v_depth_941_, lean_object* v_keys_942_, lean_object* v_vals_943_, lean_object* v_i_944_, lean_object* v_entries_945_){
_start:
{
size_t v_depth_boxed_946_; lean_object* v_res_947_; 
v_depth_boxed_946_ = lean_unbox_usize(v_depth_941_);
lean_dec(v_depth_941_);
v_res_947_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__53___redArg(v_depth_boxed_946_, v_keys_942_, v_vals_943_, v_i_944_, v_entries_945_);
lean_dec_ref(v_vals_943_);
lean_dec_ref(v_keys_942_);
return v_res_947_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38___redArg___boxed(lean_object* v_x_948_, lean_object* v_x_949_, lean_object* v_x_950_, lean_object* v_x_951_, lean_object* v_x_952_){
_start:
{
size_t v_x_35016__boxed_953_; size_t v_x_35017__boxed_954_; lean_object* v_res_955_; 
v_x_35016__boxed_953_ = lean_unbox_usize(v_x_949_);
lean_dec(v_x_949_);
v_x_35017__boxed_954_ = lean_unbox_usize(v_x_950_);
lean_dec(v_x_950_);
v_res_955_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38___redArg(v_x_948_, v_x_35016__boxed_953_, v_x_35017__boxed_954_, v_x_951_, v_x_952_);
return v_res_955_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00main_spec__17___redArg(lean_object* v_x_956_, lean_object* v_x_957_, lean_object* v_x_958_){
_start:
{
uint64_t v___y_960_; 
if (lean_obj_tag(v_x_957_) == 0)
{
uint64_t v___x_964_; 
v___x_964_ = 1723ULL;
v___y_960_ = v___x_964_;
goto v___jp_959_;
}
else
{
uint64_t v_hash_965_; 
v_hash_965_ = lean_ctor_get_uint64(v_x_957_, sizeof(void*)*2);
v___y_960_ = v_hash_965_;
goto v___jp_959_;
}
v___jp_959_:
{
size_t v___x_961_; size_t v___x_962_; lean_object* v___x_963_; 
v___x_961_ = lean_uint64_to_usize(v___y_960_);
v___x_962_ = ((size_t)1ULL);
v___x_963_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38___redArg(v_x_956_, v___x_961_, v___x_962_, v_x_957_, v_x_958_);
return v___x_963_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__18(lean_object* v___y_967_, lean_object* v_as_968_, size_t v_i_969_, size_t v_stop_970_, lean_object* v_b_971_){
_start:
{
lean_object* v___y_973_; uint8_t v___x_977_; 
v___x_977_ = lean_usize_dec_eq(v_i_969_, v_stop_970_);
if (v___x_977_ == 0)
{
lean_object* v_fst_978_; lean_object* v_snd_979_; lean_object* v___x_980_; lean_object* v___y_982_; lean_object* v___y_983_; lean_object* v___y_999_; lean_object* v_f_1004_; 
v_fst_978_ = lean_ctor_get(v_b_971_, 0);
v_snd_979_ = lean_ctor_get(v_b_971_, 1);
v___x_980_ = lean_array_uget_borrowed(v_as_968_, v_i_969_);
v_f_1004_ = lean_ctor_get(v___x_980_, 0);
lean_inc(v_f_1004_);
v___y_999_ = v_f_1004_;
goto v___jp_998_;
v___jp_981_:
{
uint8_t v___x_984_; 
v___x_984_ = l_Lean_isExtern(v___y_967_, v___y_983_);
if (v___x_984_ == 0)
{
lean_dec(v___y_982_);
v___y_973_ = v_b_971_;
goto v___jp_972_;
}
else
{
lean_object* v___x_986_; uint8_t v_isShared_987_; uint8_t v_isSharedCheck_995_; 
lean_inc(v_snd_979_);
lean_inc(v_fst_978_);
v_isSharedCheck_995_ = !lean_is_exclusive(v_b_971_);
if (v_isSharedCheck_995_ == 0)
{
lean_object* v_unused_996_; lean_object* v_unused_997_; 
v_unused_996_ = lean_ctor_get(v_b_971_, 1);
lean_dec(v_unused_996_);
v_unused_997_ = lean_ctor_get(v_b_971_, 0);
lean_dec(v_unused_997_);
v___x_986_ = v_b_971_;
v_isShared_987_ = v_isSharedCheck_995_;
goto v_resetjp_985_;
}
else
{
lean_dec(v_b_971_);
v___x_986_ = lean_box(0);
v_isShared_987_ = v_isSharedCheck_995_;
goto v_resetjp_985_;
}
v_resetjp_985_:
{
lean_object* v___x_988_; lean_object* v___x_989_; lean_object* v___x_990_; lean_object* v___x_991_; lean_object* v___x_993_; 
lean_inc_n(v___x_980_, 2);
v___x_988_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_988_, 0, v___x_980_);
lean_ctor_set(v___x_988_, 1, v_fst_978_);
v___x_989_ = lean_thunk_get_own(v_snd_979_);
lean_dec(v_snd_979_);
v___x_990_ = l_Lean_PersistentHashMap_insert___at___00main_spec__17___redArg(v___x_989_, v___y_982_, v___x_980_);
v___x_991_ = lean_thunk_pure(v___x_990_);
if (v_isShared_987_ == 0)
{
lean_ctor_set(v___x_986_, 1, v___x_991_);
lean_ctor_set(v___x_986_, 0, v___x_988_);
v___x_993_ = v___x_986_;
goto v_reusejp_992_;
}
else
{
lean_object* v_reuseFailAlloc_994_; 
v_reuseFailAlloc_994_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_994_, 0, v___x_988_);
lean_ctor_set(v_reuseFailAlloc_994_, 1, v___x_991_);
v___x_993_ = v_reuseFailAlloc_994_;
goto v_reusejp_992_;
}
v_reusejp_992_:
{
v___y_973_ = v___x_993_;
goto v___jp_972_;
}
}
}
}
v___jp_998_:
{
if (lean_obj_tag(v___y_999_) == 1)
{
lean_object* v_pre_1000_; lean_object* v_str_1001_; lean_object* v___x_1002_; uint8_t v___x_1003_; 
v_pre_1000_ = lean_ctor_get(v___y_999_, 0);
v_str_1001_ = lean_ctor_get(v___y_999_, 1);
v___x_1002_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__18___closed__0));
v___x_1003_ = lean_string_dec_eq(v_str_1001_, v___x_1002_);
if (v___x_1003_ == 0)
{
lean_inc_ref(v___y_999_);
v___y_982_ = v___y_999_;
v___y_983_ = v___y_999_;
goto v___jp_981_;
}
else
{
lean_inc(v_pre_1000_);
v___y_982_ = v___y_999_;
v___y_983_ = v_pre_1000_;
goto v___jp_981_;
}
}
else
{
lean_inc(v___y_999_);
v___y_982_ = v___y_999_;
v___y_983_ = v___y_999_;
goto v___jp_981_;
}
}
}
else
{
return v_b_971_;
}
v___jp_972_:
{
size_t v___x_974_; size_t v___x_975_; 
v___x_974_ = ((size_t)1ULL);
v___x_975_ = lean_usize_add(v_i_969_, v___x_974_);
v_i_969_ = v___x_975_;
v_b_971_ = v___y_973_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__18___boxed(lean_object* v___y_1005_, lean_object* v_as_1006_, lean_object* v_i_1007_, lean_object* v_stop_1008_, lean_object* v_b_1009_){
_start:
{
size_t v_i_boxed_1010_; size_t v_stop_boxed_1011_; lean_object* v_res_1012_; 
v_i_boxed_1010_ = lean_unbox_usize(v_i_1007_);
lean_dec(v_i_1007_);
v_stop_boxed_1011_ = lean_unbox_usize(v_stop_1008_);
lean_dec(v_stop_1008_);
v_res_1012_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__18(v___y_1005_, v_as_1006_, v_i_boxed_1010_, v_stop_boxed_1011_, v_b_1009_);
lean_dec_ref(v_as_1006_);
lean_dec_ref(v___y_1005_);
return v_res_1012_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__5_spec__7(lean_object* v_o_1013_, lean_object* v_k_1014_, lean_object* v_v_1015_){
_start:
{
lean_object* v_map_1016_; uint8_t v_hasTrace_1017_; lean_object* v___x_1019_; uint8_t v_isShared_1020_; uint8_t v_isSharedCheck_1031_; 
v_map_1016_ = lean_ctor_get(v_o_1013_, 0);
v_hasTrace_1017_ = lean_ctor_get_uint8(v_o_1013_, sizeof(void*)*1);
v_isSharedCheck_1031_ = !lean_is_exclusive(v_o_1013_);
if (v_isSharedCheck_1031_ == 0)
{
v___x_1019_ = v_o_1013_;
v_isShared_1020_ = v_isSharedCheck_1031_;
goto v_resetjp_1018_;
}
else
{
lean_inc(v_map_1016_);
lean_dec(v_o_1013_);
v___x_1019_ = lean_box(0);
v_isShared_1020_ = v_isSharedCheck_1031_;
goto v_resetjp_1018_;
}
v_resetjp_1018_:
{
lean_object* v___x_1021_; lean_object* v___x_1022_; 
v___x_1021_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1021_, 0, v_v_1015_);
lean_inc(v_k_1014_);
v___x_1022_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_1014_, v___x_1021_, v_map_1016_);
if (v_hasTrace_1017_ == 0)
{
lean_object* v___x_1023_; uint8_t v___x_1024_; lean_object* v___x_1026_; 
v___x_1023_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__3_spec__4___closed__1));
v___x_1024_ = l_Lean_Name_isPrefixOf(v___x_1023_, v_k_1014_);
lean_dec(v_k_1014_);
if (v_isShared_1020_ == 0)
{
lean_ctor_set(v___x_1019_, 0, v___x_1022_);
v___x_1026_ = v___x_1019_;
goto v_reusejp_1025_;
}
else
{
lean_object* v_reuseFailAlloc_1027_; 
v_reuseFailAlloc_1027_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1027_, 0, v___x_1022_);
v___x_1026_ = v_reuseFailAlloc_1027_;
goto v_reusejp_1025_;
}
v_reusejp_1025_:
{
lean_ctor_set_uint8(v___x_1026_, sizeof(void*)*1, v___x_1024_);
return v___x_1026_;
}
}
else
{
lean_object* v___x_1029_; 
lean_dec(v_k_1014_);
if (v_isShared_1020_ == 0)
{
lean_ctor_set(v___x_1019_, 0, v___x_1022_);
v___x_1029_ = v___x_1019_;
goto v_reusejp_1028_;
}
else
{
lean_object* v_reuseFailAlloc_1030_; 
v_reuseFailAlloc_1030_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1030_, 0, v___x_1022_);
lean_ctor_set_uint8(v_reuseFailAlloc_1030_, sizeof(void*)*1, v_hasTrace_1017_);
v___x_1029_ = v_reuseFailAlloc_1030_;
goto v_reusejp_1028_;
}
v_reusejp_1028_:
{
return v___x_1029_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00main_spec__5(lean_object* v_opts_1032_, lean_object* v_opt_1033_, lean_object* v_val_1034_){
_start:
{
lean_object* v_name_1035_; lean_object* v___x_1036_; 
v_name_1035_ = lean_ctor_get(v_opt_1033_, 0);
lean_inc(v_name_1035_);
lean_dec_ref(v_opt_1033_);
v___x_1036_ = l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__5_spec__7(v_opts_1032_, v_name_1035_, v_val_1034_);
return v___x_1036_;
}
}
LEAN_EXPORT lean_object* l_IO_eprint___at___00IO_eprintln___at___00main_spec__8_spec__13(lean_object* v_s_1037_){
_start:
{
lean_object* v___x_1039_; lean_object* v_putStr_1040_; lean_object* v___x_1041_; 
v___x_1039_ = lean_get_stderr();
v_putStr_1040_ = lean_ctor_get(v___x_1039_, 4);
lean_inc_ref(v_putStr_1040_);
lean_dec_ref(v___x_1039_);
v___x_1041_ = lean_apply_2(v_putStr_1040_, v_s_1037_, lean_box(0));
return v___x_1041_;
}
}
LEAN_EXPORT lean_object* l_IO_eprint___at___00IO_eprintln___at___00main_spec__8_spec__13___boxed(lean_object* v_s_1042_, lean_object* v_a_1043_){
_start:
{
lean_object* v_res_1044_; 
v_res_1044_ = l_IO_eprint___at___00IO_eprintln___at___00main_spec__8_spec__13(v_s_1042_);
return v_res_1044_;
}
}
LEAN_EXPORT lean_object* l_IO_eprintln___at___00main_spec__8(lean_object* v_s_1045_){
_start:
{
uint32_t v___x_1047_; lean_object* v___x_1048_; lean_object* v___x_1049_; 
v___x_1047_ = 10;
v___x_1048_ = lean_string_push(v_s_1045_, v___x_1047_);
v___x_1049_ = l_IO_eprint___at___00IO_eprintln___at___00main_spec__8_spec__13(v___x_1048_);
return v___x_1049_;
}
}
LEAN_EXPORT lean_object* l_IO_eprintln___at___00main_spec__8___boxed(lean_object* v_s_1050_, lean_object* v_a_1051_){
_start:
{
lean_object* v_res_1052_; 
v_res_1052_ = l_IO_eprintln___at___00main_spec__8(v_s_1050_);
return v_res_1052_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__19(lean_object* v_as_1053_, size_t v_i_1054_, size_t v_stop_1055_, lean_object* v_b_1056_){
_start:
{
uint8_t v___x_1057_; 
v___x_1057_ = lean_usize_dec_eq(v_i_1054_, v_stop_1055_);
if (v___x_1057_ == 0)
{
lean_object* v___x_1058_; lean_object* v_name_1059_; lean_object* v___x_1060_; size_t v___x_1061_; size_t v___x_1062_; 
v___x_1058_ = lean_array_uget_borrowed(v_as_1053_, v_i_1054_);
v_name_1059_ = lean_ctor_get(v___x_1058_, 0);
lean_inc(v_name_1059_);
v___x_1060_ = l_Lean_Compiler_LCNF_setDeclPublic(v_b_1056_, v_name_1059_);
v___x_1061_ = ((size_t)1ULL);
v___x_1062_ = lean_usize_add(v_i_1054_, v___x_1061_);
v_i_1054_ = v___x_1062_;
v_b_1056_ = v___x_1060_;
goto _start;
}
else
{
return v_b_1056_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__19___boxed(lean_object* v_as_1064_, lean_object* v_i_1065_, lean_object* v_stop_1066_, lean_object* v_b_1067_){
_start:
{
size_t v_i_boxed_1068_; size_t v_stop_boxed_1069_; lean_object* v_res_1070_; 
v_i_boxed_1068_ = lean_unbox_usize(v_i_1065_);
lean_dec(v_i_1065_);
v_stop_boxed_1069_ = lean_unbox_usize(v_stop_1066_);
lean_dec(v_stop_1066_);
v_res_1070_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__19(v_as_1064_, v_i_boxed_1068_, v_stop_boxed_1069_, v_b_1067_);
lean_dec_ref(v_as_1064_);
return v_res_1070_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__20(lean_object* v_opts_1071_, lean_object* v_opt_1072_){
_start:
{
lean_object* v_name_1073_; lean_object* v_defValue_1074_; lean_object* v_map_1075_; lean_object* v___x_1076_; 
v_name_1073_ = lean_ctor_get(v_opt_1072_, 0);
v_defValue_1074_ = lean_ctor_get(v_opt_1072_, 1);
v_map_1075_ = lean_ctor_get(v_opts_1071_, 0);
v___x_1076_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1075_, v_name_1073_);
if (!lean_is_scalar(v___x_1076_))
{
lean_object* v_val_1078_; 
v_val_1078_ = lean_ctor_get(v___x_1076_, 0);
lean_inc(v_val_1078_);
lean_dec_ref_known(v___x_1076_, 1);
if (lean_obj_tag(v_val_1078_) == 1)
{
uint8_t v_v_1079_; 
v_v_1079_ = lean_ctor_get_uint8(v_val_1078_, 0);
lean_dec_ref_known(v_val_1078_, 0);
return v_v_1079_;
}
else
{
uint8_t v___x_1080_; 
lean_dec(v_val_1078_);
v___x_1080_ = lean_unbox(v_defValue_1074_);
return v___x_1080_;
}
}
else
{
uint8_t v___x_1077_; 
v___x_1077_ = lean_unbox(v_defValue_1074_);
return v___x_1077_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__20___boxed(lean_object* v_opts_1081_, lean_object* v_opt_1082_){
_start:
{
uint8_t v_res_1083_; lean_object* v_r_1084_; 
v_res_1083_ = l_Lean_Option_get___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__20(v_opts_1081_, v_opt_1082_);
lean_dec_ref(v_opt_1082_);
lean_dec_ref(v_opts_1081_);
v_r_1084_ = lean_box(v_res_1083_);
return v_r_1084_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0(uint8_t v_suppressElabErrors_1092_, lean_object* v_x_1093_){
_start:
{
if (lean_obj_tag(v_x_1093_) == 1)
{
lean_object* v_pre_1094_; 
v_pre_1094_ = lean_ctor_get(v_x_1093_, 0);
switch(lean_obj_tag(v_pre_1094_))
{
case 1:
{
lean_object* v_pre_1095_; 
v_pre_1095_ = lean_ctor_get(v_pre_1094_, 0);
switch(lean_obj_tag(v_pre_1095_))
{
case 0:
{
lean_object* v_str_1096_; lean_object* v_str_1097_; lean_object* v___x_1098_; uint8_t v___x_1099_; 
v_str_1096_ = lean_ctor_get(v_x_1093_, 1);
v_str_1097_ = lean_ctor_get(v_pre_1094_, 1);
v___x_1098_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0___closed__0));
v___x_1099_ = lean_string_dec_eq(v_str_1097_, v___x_1098_);
if (v___x_1099_ == 0)
{
lean_object* v___x_1100_; uint8_t v___x_1101_; 
v___x_1100_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0___closed__1));
v___x_1101_ = lean_string_dec_eq(v_str_1097_, v___x_1100_);
if (v___x_1101_ == 0)
{
return v___x_1101_;
}
else
{
lean_object* v___x_1102_; uint8_t v___x_1103_; 
v___x_1102_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0___closed__2));
v___x_1103_ = lean_string_dec_eq(v_str_1096_, v___x_1102_);
if (v___x_1103_ == 0)
{
return v___x_1103_;
}
else
{
return v_suppressElabErrors_1092_;
}
}
}
else
{
lean_object* v___x_1104_; uint8_t v___x_1105_; 
v___x_1104_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0___closed__3));
v___x_1105_ = lean_string_dec_eq(v_str_1096_, v___x_1104_);
if (v___x_1105_ == 0)
{
return v___x_1105_;
}
else
{
return v_suppressElabErrors_1092_;
}
}
}
case 1:
{
lean_object* v_pre_1106_; 
v_pre_1106_ = lean_ctor_get(v_pre_1095_, 0);
if (lean_obj_tag(v_pre_1106_) == 0)
{
lean_object* v_str_1107_; lean_object* v_str_1108_; lean_object* v_str_1109_; lean_object* v___x_1110_; uint8_t v___x_1111_; 
v_str_1107_ = lean_ctor_get(v_x_1093_, 1);
v_str_1108_ = lean_ctor_get(v_pre_1094_, 1);
v_str_1109_ = lean_ctor_get(v_pre_1095_, 1);
v___x_1110_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0___closed__4));
v___x_1111_ = lean_string_dec_eq(v_str_1109_, v___x_1110_);
if (v___x_1111_ == 0)
{
return v___x_1111_;
}
else
{
lean_object* v___x_1112_; uint8_t v___x_1113_; 
v___x_1112_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0___closed__5));
v___x_1113_ = lean_string_dec_eq(v_str_1108_, v___x_1112_);
if (v___x_1113_ == 0)
{
return v___x_1113_;
}
else
{
lean_object* v___x_1114_; uint8_t v___x_1115_; 
v___x_1114_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0___closed__6));
v___x_1115_ = lean_string_dec_eq(v_str_1107_, v___x_1114_);
if (v___x_1115_ == 0)
{
return v___x_1115_;
}
else
{
return v_suppressElabErrors_1092_;
}
}
}
}
else
{
uint8_t v___x_1116_; 
v___x_1116_ = 0;
return v___x_1116_;
}
}
default: 
{
uint8_t v___x_1117_; 
v___x_1117_ = 0;
return v___x_1117_;
}
}
}
case 0:
{
lean_object* v_str_1118_; lean_object* v___x_1119_; uint8_t v___x_1120_; 
v_str_1118_ = lean_ctor_get(v_x_1093_, 1);
v___x_1119_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__3_spec__4___closed__0));
v___x_1120_ = lean_string_dec_eq(v_str_1118_, v___x_1119_);
if (v___x_1120_ == 0)
{
return v___x_1120_;
}
else
{
return v_suppressElabErrors_1092_;
}
}
default: 
{
uint8_t v___x_1121_; 
v___x_1121_ = 0;
return v___x_1121_;
}
}
}
else
{
uint8_t v___x_1122_; 
v___x_1122_ = 0;
return v___x_1122_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0___boxed(lean_object* v_suppressElabErrors_1123_, lean_object* v_x_1124_){
_start:
{
uint8_t v_suppressElabErrors_boxed_1125_; uint8_t v_res_1126_; lean_object* v_r_1127_; 
v_suppressElabErrors_boxed_1125_ = lean_unbox(v_suppressElabErrors_1123_);
v_res_1126_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0(v_suppressElabErrors_boxed_1125_, v_x_1124_);
lean_dec(v_x_1124_);
v_r_1127_ = lean_box(v_res_1126_);
return v_r_1127_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__0(void){
_start:
{
lean_object* v___x_1128_; 
v___x_1128_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1128_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__1(void){
_start:
{
lean_object* v___x_1129_; lean_object* v___x_1130_; 
v___x_1129_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__0);
v___x_1130_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1130_, 0, v___x_1129_);
return v___x_1130_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__2(void){
_start:
{
lean_object* v___x_1131_; lean_object* v___x_1132_; lean_object* v___x_1133_; 
v___x_1131_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__1);
v___x_1132_ = lean_unsigned_to_nat(0u);
v___x_1133_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_1133_, 0, v___x_1132_);
lean_ctor_set(v___x_1133_, 1, v___x_1132_);
lean_ctor_set(v___x_1133_, 2, v___x_1132_);
lean_ctor_set(v___x_1133_, 3, v___x_1132_);
lean_ctor_set(v___x_1133_, 4, v___x_1131_);
lean_ctor_set(v___x_1133_, 5, v___x_1131_);
lean_ctor_set(v___x_1133_, 6, v___x_1131_);
lean_ctor_set(v___x_1133_, 7, v___x_1131_);
lean_ctor_set(v___x_1133_, 8, v___x_1131_);
lean_ctor_set(v___x_1133_, 9, v___x_1131_);
lean_ctor_set(v___x_1133_, 10, v___x_1131_);
return v___x_1133_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__3(void){
_start:
{
lean_object* v___x_1134_; lean_object* v___x_1135_; lean_object* v___x_1136_; 
v___x_1134_ = lean_unsigned_to_nat(32u);
v___x_1135_ = lean_mk_empty_array_with_capacity(v___x_1134_);
v___x_1136_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1136_, 0, v___x_1135_);
return v___x_1136_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__4(void){
_start:
{
size_t v___x_1137_; lean_object* v___x_1138_; lean_object* v___x_1139_; lean_object* v___x_1140_; lean_object* v___x_1141_; lean_object* v___x_1142_; 
v___x_1137_ = ((size_t)5ULL);
v___x_1138_ = lean_unsigned_to_nat(0u);
v___x_1139_ = lean_unsigned_to_nat(32u);
v___x_1140_ = lean_mk_empty_array_with_capacity(v___x_1139_);
v___x_1141_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__3);
v___x_1142_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1142_, 0, v___x_1141_);
lean_ctor_set(v___x_1142_, 1, v___x_1140_);
lean_ctor_set(v___x_1142_, 2, v___x_1138_);
lean_ctor_set(v___x_1142_, 3, v___x_1138_);
lean_ctor_set_usize(v___x_1142_, 4, v___x_1137_);
return v___x_1142_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__5(void){
_start:
{
lean_object* v___x_1143_; lean_object* v___x_1144_; lean_object* v___x_1145_; lean_object* v___x_1146_; 
v___x_1143_ = lean_box(1);
v___x_1144_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__4);
v___x_1145_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__1);
v___x_1146_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1146_, 0, v___x_1145_);
lean_ctor_set(v___x_1146_, 1, v___x_1144_);
lean_ctor_set(v___x_1146_, 2, v___x_1143_);
return v___x_1146_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61(lean_object* v_msgData_1147_, lean_object* v___y_1148_, lean_object* v___y_1149_){
_start:
{
lean_object* v___x_1151_; lean_object* v_toCold_1152_; lean_object* v_env_1153_; lean_object* v_options_1154_; uint8_t v___x_1155_; lean_object* v_env_1156_; lean_object* v___x_1157_; lean_object* v___x_1158_; lean_object* v___x_1159_; lean_object* v___x_1160_; lean_object* v___x_1161_; 
v___x_1151_ = lean_st_ref_get(v___y_1149_);
v_toCold_1152_ = lean_ctor_get(v___y_1148_, 0);
v_env_1153_ = lean_ctor_get(v___x_1151_, 0);
lean_inc_ref(v_env_1153_);
lean_dec(v___x_1151_);
v_options_1154_ = lean_ctor_get(v_toCold_1152_, 2);
v___x_1155_ = 0;
v_env_1156_ = l_Lean_Environment_setRecordingDeps(v_env_1153_, v___x_1155_);
v___x_1157_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__2);
v___x_1158_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__5, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__5);
lean_inc_ref(v_options_1154_);
v___x_1159_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1159_, 0, v_env_1156_);
lean_ctor_set(v___x_1159_, 1, v___x_1157_);
lean_ctor_set(v___x_1159_, 2, v___x_1158_);
lean_ctor_set(v___x_1159_, 3, v_options_1154_);
v___x_1160_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1160_, 0, v___x_1159_);
lean_ctor_set(v___x_1160_, 1, v_msgData_1147_);
v___x_1161_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1161_, 0, v___x_1160_);
return v___x_1161_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___boxed(lean_object* v_msgData_1162_, lean_object* v___y_1163_, lean_object* v___y_1164_, lean_object* v___y_1165_){
_start:
{
lean_object* v_res_1166_; 
v_res_1166_ = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61(v_msgData_1162_, v___y_1163_, v___y_1164_);
lean_dec(v___y_1164_);
lean_dec_ref(v___y_1163_);
return v_res_1166_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48(lean_object* v_ref_1168_, lean_object* v_msgData_1169_, uint8_t v_severity_1170_, uint8_t v_isSilent_1171_, lean_object* v___y_1172_, lean_object* v___y_1173_){
_start:
{
lean_object* v___y_1176_; lean_object* v___y_1177_; uint8_t v___y_1178_; lean_object* v___y_1179_; lean_object* v___y_1180_; lean_object* v___y_1181_; uint8_t v___y_1182_; lean_object* v_toCold_1183_; lean_object* v___y_1184_; lean_object* v___y_1213_; lean_object* v___y_1214_; uint8_t v___y_1215_; lean_object* v___y_1216_; uint8_t v___y_1217_; lean_object* v___y_1218_; uint8_t v___y_1219_; lean_object* v___y_1220_; uint8_t v___y_1240_; lean_object* v___y_1241_; lean_object* v___y_1242_; lean_object* v___y_1243_; uint8_t v___y_1244_; uint8_t v___y_1245_; lean_object* v___y_1246_; uint8_t v___y_1250_; uint8_t v___y_1251_; uint8_t v___x_1261_; uint8_t v___y_1263_; uint8_t v___x_1269_; 
v___x_1261_ = 2;
v___x_1269_ = l_Lean_instBEqMessageSeverity_beq(v_severity_1170_, v___x_1261_);
if (v___x_1269_ == 0)
{
v___y_1263_ = v___x_1269_;
goto v___jp_1262_;
}
else
{
uint8_t v___x_1270_; 
lean_inc_ref(v_msgData_1169_);
v___x_1270_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_1169_);
if (v___x_1270_ == 0)
{
v___y_1263_ = v___x_1270_;
goto v___jp_1262_;
}
else
{
lean_object* v___x_1271_; lean_object* v___x_1272_; 
lean_dec_ref(v_msgData_1169_);
v___x_1271_ = lean_box(0);
v___x_1272_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1272_, 0, v___x_1271_);
return v___x_1272_;
}
}
v___jp_1175_:
{
lean_object* v_currNamespace_1185_; lean_object* v_openDecls_1186_; lean_object* v___x_1187_; lean_object* v___x_1188_; lean_object* v___x_1189_; lean_object* v___x_1190_; lean_object* v_env_1191_; lean_object* v_nextMacroScope_1192_; lean_object* v_ngen_1193_; lean_object* v_auxDeclNGen_1194_; lean_object* v_traceState_1195_; lean_object* v_cache_1196_; lean_object* v_recordedDeps_1197_; lean_object* v_messages_1198_; lean_object* v_infoState_1199_; lean_object* v_snapshotTasks_1200_; lean_object* v___x_1202_; uint8_t v_isShared_1203_; uint8_t v_isSharedCheck_1211_; 
v_currNamespace_1185_ = lean_ctor_get(v_toCold_1183_, 4);
v_openDecls_1186_ = lean_ctor_get(v_toCold_1183_, 5);
lean_inc(v_openDecls_1186_);
lean_inc(v_currNamespace_1185_);
v___x_1187_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1187_, 0, v_currNamespace_1185_);
lean_ctor_set(v___x_1187_, 1, v_openDecls_1186_);
v___x_1188_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1188_, 0, v___x_1187_);
lean_ctor_set(v___x_1188_, 1, v___y_1177_);
lean_inc_ref(v___y_1180_);
lean_inc_ref(v___y_1179_);
v___x_1189_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_1189_, 0, v___y_1179_);
lean_ctor_set(v___x_1189_, 1, v___y_1181_);
lean_ctor_set(v___x_1189_, 2, v___y_1176_);
lean_ctor_set(v___x_1189_, 3, v___y_1180_);
lean_ctor_set(v___x_1189_, 4, v___x_1188_);
lean_ctor_set_uint8(v___x_1189_, sizeof(void*)*5, v___y_1178_);
lean_ctor_set_uint8(v___x_1189_, sizeof(void*)*5 + 1, v___y_1182_);
lean_ctor_set_uint8(v___x_1189_, sizeof(void*)*5 + 2, v_isSilent_1171_);
v___x_1190_ = lean_st_ref_take(v___y_1184_);
v_env_1191_ = lean_ctor_get(v___x_1190_, 0);
v_nextMacroScope_1192_ = lean_ctor_get(v___x_1190_, 1);
v_ngen_1193_ = lean_ctor_get(v___x_1190_, 2);
v_auxDeclNGen_1194_ = lean_ctor_get(v___x_1190_, 3);
v_traceState_1195_ = lean_ctor_get(v___x_1190_, 4);
v_cache_1196_ = lean_ctor_get(v___x_1190_, 5);
v_recordedDeps_1197_ = lean_ctor_get(v___x_1190_, 6);
v_messages_1198_ = lean_ctor_get(v___x_1190_, 7);
v_infoState_1199_ = lean_ctor_get(v___x_1190_, 8);
v_snapshotTasks_1200_ = lean_ctor_get(v___x_1190_, 9);
v_isSharedCheck_1211_ = !lean_is_exclusive(v___x_1190_);
if (v_isSharedCheck_1211_ == 0)
{
v___x_1202_ = v___x_1190_;
v_isShared_1203_ = v_isSharedCheck_1211_;
goto v_resetjp_1201_;
}
else
{
lean_inc(v_snapshotTasks_1200_);
lean_inc(v_infoState_1199_);
lean_inc(v_messages_1198_);
lean_inc(v_recordedDeps_1197_);
lean_inc(v_cache_1196_);
lean_inc(v_traceState_1195_);
lean_inc(v_auxDeclNGen_1194_);
lean_inc(v_ngen_1193_);
lean_inc(v_nextMacroScope_1192_);
lean_inc(v_env_1191_);
lean_dec(v___x_1190_);
v___x_1202_ = lean_box(0);
v_isShared_1203_ = v_isSharedCheck_1211_;
goto v_resetjp_1201_;
}
v_resetjp_1201_:
{
lean_object* v___x_1204_; lean_object* v___x_1205_; lean_object* v___x_1207_; 
v___x_1204_ = lean_box(0);
v___x_1205_ = l_Lean_MessageLog_add(v___x_1189_, v_messages_1198_);
if (v_isShared_1203_ == 0)
{
lean_ctor_set(v___x_1202_, 7, v___x_1205_);
v___x_1207_ = v___x_1202_;
goto v_reusejp_1206_;
}
else
{
lean_object* v_reuseFailAlloc_1210_; 
v_reuseFailAlloc_1210_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1210_, 0, v_env_1191_);
lean_ctor_set(v_reuseFailAlloc_1210_, 1, v_nextMacroScope_1192_);
lean_ctor_set(v_reuseFailAlloc_1210_, 2, v_ngen_1193_);
lean_ctor_set(v_reuseFailAlloc_1210_, 3, v_auxDeclNGen_1194_);
lean_ctor_set(v_reuseFailAlloc_1210_, 4, v_traceState_1195_);
lean_ctor_set(v_reuseFailAlloc_1210_, 5, v_cache_1196_);
lean_ctor_set(v_reuseFailAlloc_1210_, 6, v_recordedDeps_1197_);
lean_ctor_set(v_reuseFailAlloc_1210_, 7, v___x_1205_);
lean_ctor_set(v_reuseFailAlloc_1210_, 8, v_infoState_1199_);
lean_ctor_set(v_reuseFailAlloc_1210_, 9, v_snapshotTasks_1200_);
v___x_1207_ = v_reuseFailAlloc_1210_;
goto v_reusejp_1206_;
}
v_reusejp_1206_:
{
lean_object* v___x_1208_; lean_object* v___x_1209_; 
v___x_1208_ = lean_st_ref_put(v___y_1184_, v___x_1207_);
v___x_1209_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1209_, 0, v___x_1204_);
return v___x_1209_;
}
}
}
v___jp_1212_:
{
lean_object* v_fileName_1221_; lean_object* v_fileMap_1222_; lean_object* v___x_1223_; lean_object* v___x_1224_; lean_object* v_a_1225_; lean_object* v___x_1227_; uint8_t v_isShared_1228_; uint8_t v_isSharedCheck_1238_; 
v_fileName_1221_ = lean_ctor_get(v___y_1218_, 0);
v_fileMap_1222_ = lean_ctor_get(v___y_1218_, 1);
v___x_1223_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_1169_);
v___x_1224_ = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61(v___x_1223_, v___y_1172_, v___y_1173_);
v_a_1225_ = lean_ctor_get(v___x_1224_, 0);
v_isSharedCheck_1238_ = !lean_is_exclusive(v___x_1224_);
if (v_isSharedCheck_1238_ == 0)
{
v___x_1227_ = v___x_1224_;
v_isShared_1228_ = v_isSharedCheck_1238_;
goto v_resetjp_1226_;
}
else
{
lean_inc(v_a_1225_);
lean_dec(v___x_1224_);
v___x_1227_ = lean_box(0);
v_isShared_1228_ = v_isSharedCheck_1238_;
goto v_resetjp_1226_;
}
v_resetjp_1226_:
{
lean_object* v___x_1229_; lean_object* v___x_1230_; lean_object* v___x_1231_; lean_object* v___x_1232_; 
lean_inc_ref_n(v_fileMap_1222_, 2);
v___x_1229_ = l_Lean_FileMap_toPosition(v_fileMap_1222_, v___y_1216_);
lean_dec(v___y_1216_);
v___x_1230_ = l_Lean_FileMap_toPosition(v_fileMap_1222_, v___y_1220_);
lean_dec(v___y_1220_);
v___x_1231_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1231_, 0, v___x_1230_);
v___x_1232_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___closed__0));
if (v___y_1215_ == 0)
{
lean_del_object(v___x_1227_);
lean_dec_ref(v___y_1213_);
v___y_1176_ = v___x_1231_;
v___y_1177_ = v_a_1225_;
v___y_1178_ = v___y_1217_;
v___y_1179_ = v_fileName_1221_;
v___y_1180_ = v___x_1232_;
v___y_1181_ = v___x_1229_;
v___y_1182_ = v___y_1219_;
v_toCold_1183_ = v___y_1214_;
v___y_1184_ = v___y_1173_;
goto v___jp_1175_;
}
else
{
uint8_t v___x_1233_; 
lean_inc(v_a_1225_);
v___x_1233_ = l_Lean_MessageData_hasTag(v___y_1213_, v_a_1225_);
if (v___x_1233_ == 0)
{
lean_object* v___x_1234_; lean_object* v___x_1236_; 
lean_dec_ref_known(v___x_1231_, 1);
lean_dec_ref(v___x_1229_);
lean_dec(v_a_1225_);
v___x_1234_ = lean_box(0);
if (v_isShared_1228_ == 0)
{
lean_ctor_set(v___x_1227_, 0, v___x_1234_);
v___x_1236_ = v___x_1227_;
goto v_reusejp_1235_;
}
else
{
lean_object* v_reuseFailAlloc_1237_; 
v_reuseFailAlloc_1237_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1237_, 0, v___x_1234_);
v___x_1236_ = v_reuseFailAlloc_1237_;
goto v_reusejp_1235_;
}
v_reusejp_1235_:
{
return v___x_1236_;
}
}
else
{
lean_del_object(v___x_1227_);
v___y_1176_ = v___x_1231_;
v___y_1177_ = v_a_1225_;
v___y_1178_ = v___y_1217_;
v___y_1179_ = v_fileName_1221_;
v___y_1180_ = v___x_1232_;
v___y_1181_ = v___x_1229_;
v___y_1182_ = v___y_1219_;
v_toCold_1183_ = v___y_1214_;
v___y_1184_ = v___y_1173_;
goto v___jp_1175_;
}
}
}
}
v___jp_1239_:
{
lean_object* v___x_1247_; 
v___x_1247_ = l_Lean_Syntax_getTailPos_x3f(v___y_1243_, v___y_1244_);
lean_dec(v___y_1243_);
if (!lean_is_scalar(v___x_1247_))
{
lean_object* v_val_1248_; 
v_val_1248_ = lean_ctor_get(v___x_1247_, 0);
lean_inc(v_val_1248_);
lean_dec_ref_known(v___x_1247_, 1);
v___y_1213_ = v___y_1241_;
v___y_1214_ = v___y_1242_;
v___y_1215_ = v___y_1240_;
v___y_1216_ = v___y_1246_;
v___y_1217_ = v___y_1244_;
v___y_1218_ = v___y_1242_;
v___y_1219_ = v___y_1245_;
v___y_1220_ = v_val_1248_;
goto v___jp_1212_;
}
else
{
lean_inc(v___y_1246_);
v___y_1213_ = v___y_1241_;
v___y_1214_ = v___y_1242_;
v___y_1215_ = v___y_1240_;
v___y_1216_ = v___y_1246_;
v___y_1217_ = v___y_1244_;
v___y_1218_ = v___y_1242_;
v___y_1219_ = v___y_1245_;
v___y_1220_ = v___y_1246_;
goto v___jp_1212_;
}
}
v___jp_1249_:
{
lean_object* v_toCold_1252_; lean_object* v_ref_1253_; uint8_t v_suppressElabErrors_1254_; lean_object* v___x_1255_; lean_object* v___f_1256_; lean_object* v_ref_1257_; lean_object* v___x_1258_; 
v_toCold_1252_ = lean_ctor_get(v___y_1172_, 0);
v_ref_1253_ = lean_ctor_get(v___y_1172_, 2);
v_suppressElabErrors_1254_ = lean_ctor_get_uint8(v___y_1172_, sizeof(void*)*3 + 2);
v___x_1255_ = lean_box(v_suppressElabErrors_1254_);
v___f_1256_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1256_, 0, v___x_1255_);
v_ref_1257_ = l_Lean_replaceRef(v_ref_1168_, v_ref_1253_);
v___x_1258_ = l_Lean_Syntax_getPos_x3f(v_ref_1257_, v___y_1250_);
if (!lean_is_scalar(v___x_1258_))
{
lean_object* v_val_1260_; 
v_val_1260_ = lean_ctor_get(v___x_1258_, 0);
lean_inc(v_val_1260_);
lean_dec_ref_known(v___x_1258_, 1);
v___y_1240_ = v_suppressElabErrors_1254_;
v___y_1241_ = v___f_1256_;
v___y_1242_ = v_toCold_1252_;
v___y_1243_ = v_ref_1257_;
v___y_1244_ = v___y_1250_;
v___y_1245_ = v___y_1251_;
v___y_1246_ = v_val_1260_;
goto v___jp_1239_;
}
else
{
lean_object* v___x_1259_; 
v___x_1259_ = lean_unsigned_to_nat(0u);
v___y_1240_ = v_suppressElabErrors_1254_;
v___y_1241_ = v___f_1256_;
v___y_1242_ = v_toCold_1252_;
v___y_1243_ = v_ref_1257_;
v___y_1244_ = v___y_1250_;
v___y_1245_ = v___y_1251_;
v___y_1246_ = v___x_1259_;
goto v___jp_1239_;
}
}
v___jp_1262_:
{
uint8_t v___x_1264_; uint8_t v___x_1265_; 
v___x_1264_ = 1;
v___x_1265_ = l_Lean_instBEqMessageSeverity_beq(v_severity_1170_, v___x_1264_);
if (v___x_1265_ == 0)
{
v___y_1250_ = v___y_1263_;
v___y_1251_ = v_severity_1170_;
goto v___jp_1249_;
}
else
{
lean_object* v___x_1266_; lean_object* v___x_1267_; uint8_t v___x_1268_; 
v___x_1266_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1172_);
v___x_1267_ = l_Lean_warningAsError;
v___x_1268_ = l_Lean_Option_get___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__20(v___x_1266_, v___x_1267_);
lean_dec_ref(v___x_1266_);
if (v___x_1268_ == 0)
{
v___y_1250_ = v___y_1263_;
v___y_1251_ = v_severity_1170_;
goto v___jp_1249_;
}
else
{
v___y_1250_ = v___y_1263_;
v___y_1251_ = v___x_1261_;
goto v___jp_1249_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___boxed(lean_object* v_ref_1273_, lean_object* v_msgData_1274_, lean_object* v_severity_1275_, lean_object* v_isSilent_1276_, lean_object* v___y_1277_, lean_object* v___y_1278_, lean_object* v___y_1279_){
_start:
{
uint8_t v_severity_boxed_1280_; uint8_t v_isSilent_boxed_1281_; lean_object* v_res_1282_; 
v_severity_boxed_1280_ = lean_unbox(v_severity_1275_);
v_isSilent_boxed_1281_ = lean_unbox(v_isSilent_1276_);
v_res_1282_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48(v_ref_1273_, v_msgData_1274_, v_severity_boxed_1280_, v_isSilent_boxed_1281_, v___y_1277_, v___y_1278_);
lean_dec(v___y_1278_);
lean_dec_ref(v___y_1277_);
lean_dec(v_ref_1273_);
return v_res_1282_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35(lean_object* v_msgData_1283_, uint8_t v_severity_1284_, uint8_t v_isSilent_1285_, lean_object* v___y_1286_, lean_object* v___y_1287_){
_start:
{
lean_object* v_ref_1289_; lean_object* v___x_1290_; 
v_ref_1289_ = lean_ctor_get(v___y_1286_, 2);
v___x_1290_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48(v_ref_1289_, v_msgData_1283_, v_severity_1284_, v_isSilent_1285_, v___y_1286_, v___y_1287_);
return v___x_1290_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35___boxed(lean_object* v_msgData_1291_, lean_object* v_severity_1292_, lean_object* v_isSilent_1293_, lean_object* v___y_1294_, lean_object* v___y_1295_, lean_object* v___y_1296_){
_start:
{
uint8_t v_severity_boxed_1297_; uint8_t v_isSilent_boxed_1298_; lean_object* v_res_1299_; 
v_severity_boxed_1297_ = lean_unbox(v_severity_1292_);
v_isSilent_boxed_1298_ = lean_unbox(v_isSilent_1293_);
v_res_1299_ = l_Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35(v_msgData_1291_, v_severity_boxed_1297_, v_isSilent_boxed_1298_, v___y_1294_, v___y_1295_);
lean_dec(v___y_1295_);
lean_dec_ref(v___y_1294_);
return v_res_1299_;
}
}
LEAN_EXPORT lean_object* l_Lean_logError___at___00main_spec__15(lean_object* v_msgData_1300_, lean_object* v___y_1301_, lean_object* v___y_1302_){
_start:
{
uint8_t v___x_1304_; uint8_t v___x_1305_; lean_object* v___x_1306_; 
v___x_1304_ = 2;
v___x_1305_ = 0;
v___x_1306_ = l_Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35(v_msgData_1300_, v___x_1304_, v___x_1305_, v___y_1301_, v___y_1302_);
return v___x_1306_;
}
}
LEAN_EXPORT lean_object* l_Lean_logError___at___00main_spec__15___boxed(lean_object* v_msgData_1307_, lean_object* v___y_1308_, lean_object* v___y_1309_, lean_object* v___y_1310_){
_start:
{
lean_object* v_res_1311_; 
v_res_1311_ = l_Lean_logError___at___00main_spec__15(v_msgData_1307_, v___y_1308_, v___y_1309_);
lean_dec(v___y_1309_);
lean_dec_ref(v___y_1308_);
return v_res_1311_;
}
}
LEAN_EXPORT lean_object* l_IO_print___at___00IO_println___at___00main_spec__1_spec__1(lean_object* v_s_1312_){
_start:
{
lean_object* v___x_1314_; lean_object* v_putStr_1315_; lean_object* v___x_1316_; 
v___x_1314_ = lean_get_stdout();
v_putStr_1315_ = lean_ctor_get(v___x_1314_, 4);
lean_inc_ref(v_putStr_1315_);
lean_dec_ref(v___x_1314_);
v___x_1316_ = lean_apply_2(v_putStr_1315_, v_s_1312_, lean_box(0));
return v___x_1316_;
}
}
LEAN_EXPORT lean_object* l_IO_print___at___00IO_println___at___00main_spec__1_spec__1___boxed(lean_object* v_s_1317_, lean_object* v_a_1318_){
_start:
{
lean_object* v_res_1319_; 
v_res_1319_ = l_IO_print___at___00IO_println___at___00main_spec__1_spec__1(v_s_1317_);
return v_res_1319_;
}
}
LEAN_EXPORT lean_object* l_IO_println___at___00main_spec__1(lean_object* v_s_1320_){
_start:
{
uint32_t v___x_1322_; lean_object* v___x_1323_; lean_object* v___x_1324_; 
v___x_1322_ = 10;
v___x_1323_ = lean_string_push(v_s_1320_, v___x_1322_);
v___x_1324_ = l_IO_print___at___00IO_println___at___00main_spec__1_spec__1(v___x_1323_);
return v___x_1324_;
}
}
LEAN_EXPORT lean_object* l_IO_println___at___00main_spec__1___boxed(lean_object* v_s_1325_, lean_object* v_a_1326_){
_start:
{
lean_object* v_res_1327_; 
v_res_1327_ = l_IO_println___at___00main_spec__1(v_s_1325_);
return v_res_1327_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18_spec__33(lean_object* v_as_1331_, size_t v_sz_1332_, size_t v_i_1333_, lean_object* v_b_1334_){
_start:
{
uint8_t v___x_1336_; 
v___x_1336_ = lean_usize_dec_lt(v_i_1333_, v_sz_1332_);
if (v___x_1336_ == 0)
{
lean_object* v___x_1337_; 
v___x_1337_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1337_, 0, v_b_1334_);
return v___x_1337_;
}
else
{
uint8_t v___x_1338_; lean_object* v_a_1339_; lean_object* v___x_1340_; lean_object* v___x_1341_; 
lean_dec_ref(v_b_1334_);
v___x_1338_ = 0;
v_a_1339_ = lean_array_uget_borrowed(v_as_1331_, v_i_1333_);
lean_inc(v_a_1339_);
v___x_1340_ = l_Lean_Message_toString(v_a_1339_, v___x_1338_);
v___x_1341_ = l_IO_eprintln___at___00main_spec__8(v___x_1340_);
if (lean_ptr_tag(v___x_1341_) == 0)
{
lean_object* v___x_1342_; size_t v___x_1343_; size_t v___x_1344_; 
lean_dec_ref_known(v___x_1341_, 1);
v___x_1342_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18_spec__33___closed__0));
v___x_1343_ = ((size_t)1ULL);
v___x_1344_ = lean_usize_add(v_i_1333_, v___x_1343_);
v_i_1333_ = v___x_1344_;
v_b_1334_ = v___x_1342_;
goto _start;
}
else
{
lean_object* v_a_1346_; lean_object* v___x_1348_; uint8_t v_isShared_1349_; uint8_t v_isSharedCheck_1353_; 
v_a_1346_ = lean_ctor_get(v___x_1341_, 0);
v_isSharedCheck_1353_ = !lean_is_exclusive(v___x_1341_);
if (v_isSharedCheck_1353_ == 0)
{
v___x_1348_ = v___x_1341_;
v_isShared_1349_ = v_isSharedCheck_1353_;
goto v_resetjp_1347_;
}
else
{
lean_inc(v_a_1346_);
lean_dec(v___x_1341_);
v___x_1348_ = lean_box(0);
v_isShared_1349_ = v_isSharedCheck_1353_;
goto v_resetjp_1347_;
}
v_resetjp_1347_:
{
lean_object* v___x_1351_; 
if (v_isShared_1349_ == 0)
{
v___x_1351_ = v___x_1348_;
goto v_reusejp_1350_;
}
else
{
lean_object* v_reuseFailAlloc_1352_; 
v_reuseFailAlloc_1352_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1352_, 0, v_a_1346_);
v___x_1351_ = v_reuseFailAlloc_1352_;
goto v_reusejp_1350_;
}
v_reusejp_1350_:
{
return v___x_1351_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18_spec__33___boxed(lean_object* v_as_1354_, lean_object* v_sz_1355_, lean_object* v_i_1356_, lean_object* v_b_1357_, lean_object* v___y_1358_){
_start:
{
size_t v_sz_boxed_1359_; size_t v_i_boxed_1360_; lean_object* v_res_1361_; 
v_sz_boxed_1359_ = lean_unbox_usize(v_sz_1355_);
lean_dec(v_sz_1355_);
v_i_boxed_1360_ = lean_unbox_usize(v_i_1356_);
lean_dec(v_i_1356_);
v_res_1361_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18_spec__33(v_as_1354_, v_sz_boxed_1359_, v_i_boxed_1360_, v_b_1357_);
lean_dec_ref(v_as_1354_);
return v_res_1361_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18(lean_object* v_as_1362_, size_t v_sz_1363_, size_t v_i_1364_, lean_object* v_b_1365_){
_start:
{
uint8_t v___x_1367_; 
v___x_1367_ = lean_usize_dec_lt(v_i_1364_, v_sz_1363_);
if (v___x_1367_ == 0)
{
lean_object* v___x_1368_; 
v___x_1368_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1368_, 0, v_b_1365_);
return v___x_1368_;
}
else
{
uint8_t v___x_1369_; lean_object* v_a_1370_; lean_object* v___x_1371_; lean_object* v___x_1372_; 
lean_dec_ref(v_b_1365_);
v___x_1369_ = 0;
v_a_1370_ = lean_array_uget_borrowed(v_as_1362_, v_i_1364_);
lean_inc(v_a_1370_);
v___x_1371_ = l_Lean_Message_toString(v_a_1370_, v___x_1369_);
v___x_1372_ = l_IO_eprintln___at___00main_spec__8(v___x_1371_);
if (lean_ptr_tag(v___x_1372_) == 0)
{
lean_object* v___x_1373_; size_t v___x_1374_; size_t v___x_1375_; lean_object* v___x_1376_; 
lean_dec_ref_known(v___x_1372_, 1);
v___x_1373_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18_spec__33___closed__0));
v___x_1374_ = ((size_t)1ULL);
v___x_1375_ = lean_usize_add(v_i_1364_, v___x_1374_);
v___x_1376_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18_spec__33(v_as_1362_, v_sz_1363_, v___x_1375_, v___x_1373_);
return v___x_1376_;
}
else
{
lean_object* v_a_1377_; lean_object* v___x_1379_; uint8_t v_isShared_1380_; uint8_t v_isSharedCheck_1384_; 
v_a_1377_ = lean_ctor_get(v___x_1372_, 0);
v_isSharedCheck_1384_ = !lean_is_exclusive(v___x_1372_);
if (v_isSharedCheck_1384_ == 0)
{
v___x_1379_ = v___x_1372_;
v_isShared_1380_ = v_isSharedCheck_1384_;
goto v_resetjp_1378_;
}
else
{
lean_inc(v_a_1377_);
lean_dec(v___x_1372_);
v___x_1379_ = lean_box(0);
v_isShared_1380_ = v_isSharedCheck_1384_;
goto v_resetjp_1378_;
}
v_resetjp_1378_:
{
lean_object* v___x_1382_; 
if (v_isShared_1380_ == 0)
{
v___x_1382_ = v___x_1379_;
goto v_reusejp_1381_;
}
else
{
lean_object* v_reuseFailAlloc_1383_; 
v_reuseFailAlloc_1383_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1383_, 0, v_a_1377_);
v___x_1382_ = v_reuseFailAlloc_1383_;
goto v_reusejp_1381_;
}
v_reusejp_1381_:
{
return v___x_1382_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18___boxed(lean_object* v_as_1385_, lean_object* v_sz_1386_, lean_object* v_i_1387_, lean_object* v_b_1388_, lean_object* v___y_1389_){
_start:
{
size_t v_sz_boxed_1390_; size_t v_i_boxed_1391_; lean_object* v_res_1392_; 
v_sz_boxed_1390_ = lean_unbox_usize(v_sz_1386_);
lean_dec(v_sz_1386_);
v_i_boxed_1391_ = lean_unbox_usize(v_i_1387_);
lean_dec(v_i_1387_);
v_res_1392_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18(v_as_1385_, v_sz_boxed_1390_, v_i_boxed_1391_, v_b_1388_);
lean_dec_ref(v_as_1385_);
return v_res_1392_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15(lean_object* v_init_1393_, lean_object* v_n_1394_, lean_object* v_b_1395_){
_start:
{
if (lean_ptr_tag(v_n_1394_) == 0)
{
lean_object* v_cs_1397_; lean_object* v___x_1398_; lean_object* v___x_1399_; size_t v_sz_1400_; size_t v___x_1401_; lean_object* v___x_1402_; 
v_cs_1397_ = lean_ctor_get(v_n_1394_, 0);
v___x_1398_ = lean_box(0);
v___x_1399_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1399_, 0, v___x_1398_);
lean_ctor_set(v___x_1399_, 1, v_b_1395_);
v_sz_1400_ = lean_array_size(v_cs_1397_);
v___x_1401_ = ((size_t)0ULL);
v___x_1402_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__17(v_init_1393_, v_cs_1397_, v_sz_1400_, v___x_1401_, v___x_1399_);
if (lean_ptr_tag(v___x_1402_) == 0)
{
lean_object* v_a_1403_; lean_object* v___x_1405_; uint8_t v_isShared_1406_; uint8_t v_isSharedCheck_1417_; 
v_a_1403_ = lean_ctor_get(v___x_1402_, 0);
v_isSharedCheck_1417_ = !lean_is_exclusive(v___x_1402_);
if (v_isSharedCheck_1417_ == 0)
{
v___x_1405_ = v___x_1402_;
v_isShared_1406_ = v_isSharedCheck_1417_;
goto v_resetjp_1404_;
}
else
{
lean_inc(v_a_1403_);
lean_dec(v___x_1402_);
v___x_1405_ = lean_box(0);
v_isShared_1406_ = v_isSharedCheck_1417_;
goto v_resetjp_1404_;
}
v_resetjp_1404_:
{
lean_object* v_fst_1407_; 
v_fst_1407_ = lean_ctor_get(v_a_1403_, 0);
if (!lean_is_scalar(v_fst_1407_))
{
lean_object* v_val_1413_; lean_object* v___x_1415_; 
lean_inc_ref(v_fst_1407_);
lean_dec(v_a_1403_);
v_val_1413_ = lean_ctor_get(v_fst_1407_, 0);
lean_inc(v_val_1413_);
lean_dec_ref_known(v_fst_1407_, 1);
if (v_isShared_1406_ == 0)
{
lean_ctor_set(v___x_1405_, 0, v_val_1413_);
v___x_1415_ = v___x_1405_;
goto v_reusejp_1414_;
}
else
{
lean_object* v_reuseFailAlloc_1416_; 
v_reuseFailAlloc_1416_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1416_, 0, v_val_1413_);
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
lean_object* v_snd_1408_; lean_object* v___x_1409_; lean_object* v___x_1411_; 
v_snd_1408_ = lean_ctor_get(v_a_1403_, 1);
lean_inc(v_snd_1408_);
lean_dec(v_a_1403_);
v___x_1409_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1409_, 0, v_snd_1408_);
if (v_isShared_1406_ == 0)
{
lean_ctor_set(v___x_1405_, 0, v___x_1409_);
v___x_1411_ = v___x_1405_;
goto v_reusejp_1410_;
}
else
{
lean_object* v_reuseFailAlloc_1412_; 
v_reuseFailAlloc_1412_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1412_, 0, v___x_1409_);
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
else
{
lean_object* v_a_1418_; lean_object* v___x_1420_; uint8_t v_isShared_1421_; uint8_t v_isSharedCheck_1425_; 
v_a_1418_ = lean_ctor_get(v___x_1402_, 0);
v_isSharedCheck_1425_ = !lean_is_exclusive(v___x_1402_);
if (v_isSharedCheck_1425_ == 0)
{
v___x_1420_ = v___x_1402_;
v_isShared_1421_ = v_isSharedCheck_1425_;
goto v_resetjp_1419_;
}
else
{
lean_inc(v_a_1418_);
lean_dec(v___x_1402_);
v___x_1420_ = lean_box(0);
v_isShared_1421_ = v_isSharedCheck_1425_;
goto v_resetjp_1419_;
}
v_resetjp_1419_:
{
lean_object* v___x_1423_; 
if (v_isShared_1421_ == 0)
{
v___x_1423_ = v___x_1420_;
goto v_reusejp_1422_;
}
else
{
lean_object* v_reuseFailAlloc_1424_; 
v_reuseFailAlloc_1424_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1424_, 0, v_a_1418_);
v___x_1423_ = v_reuseFailAlloc_1424_;
goto v_reusejp_1422_;
}
v_reusejp_1422_:
{
return v___x_1423_;
}
}
}
}
else
{
lean_object* v_vs_1426_; lean_object* v___x_1427_; lean_object* v___x_1428_; size_t v_sz_1429_; size_t v___x_1430_; lean_object* v___x_1431_; 
v_vs_1426_ = lean_ctor_get(v_n_1394_, 0);
v___x_1427_ = lean_box(0);
v___x_1428_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1428_, 0, v___x_1427_);
lean_ctor_set(v___x_1428_, 1, v_b_1395_);
v_sz_1429_ = lean_array_size(v_vs_1426_);
v___x_1430_ = ((size_t)0ULL);
v___x_1431_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18(v_vs_1426_, v_sz_1429_, v___x_1430_, v___x_1428_);
if (lean_ptr_tag(v___x_1431_) == 0)
{
lean_object* v_a_1432_; lean_object* v___x_1434_; uint8_t v_isShared_1435_; uint8_t v_isSharedCheck_1446_; 
v_a_1432_ = lean_ctor_get(v___x_1431_, 0);
v_isSharedCheck_1446_ = !lean_is_exclusive(v___x_1431_);
if (v_isSharedCheck_1446_ == 0)
{
v___x_1434_ = v___x_1431_;
v_isShared_1435_ = v_isSharedCheck_1446_;
goto v_resetjp_1433_;
}
else
{
lean_inc(v_a_1432_);
lean_dec(v___x_1431_);
v___x_1434_ = lean_box(0);
v_isShared_1435_ = v_isSharedCheck_1446_;
goto v_resetjp_1433_;
}
v_resetjp_1433_:
{
lean_object* v_fst_1436_; 
v_fst_1436_ = lean_ctor_get(v_a_1432_, 0);
if (!lean_is_scalar(v_fst_1436_))
{
lean_object* v_val_1442_; lean_object* v___x_1444_; 
lean_inc_ref(v_fst_1436_);
lean_dec(v_a_1432_);
v_val_1442_ = lean_ctor_get(v_fst_1436_, 0);
lean_inc(v_val_1442_);
lean_dec_ref_known(v_fst_1436_, 1);
if (v_isShared_1435_ == 0)
{
lean_ctor_set(v___x_1434_, 0, v_val_1442_);
v___x_1444_ = v___x_1434_;
goto v_reusejp_1443_;
}
else
{
lean_object* v_reuseFailAlloc_1445_; 
v_reuseFailAlloc_1445_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1445_, 0, v_val_1442_);
v___x_1444_ = v_reuseFailAlloc_1445_;
goto v_reusejp_1443_;
}
v_reusejp_1443_:
{
return v___x_1444_;
}
}
else
{
lean_object* v_snd_1437_; lean_object* v___x_1438_; lean_object* v___x_1440_; 
v_snd_1437_ = lean_ctor_get(v_a_1432_, 1);
lean_inc(v_snd_1437_);
lean_dec(v_a_1432_);
v___x_1438_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1438_, 0, v_snd_1437_);
if (v_isShared_1435_ == 0)
{
lean_ctor_set(v___x_1434_, 0, v___x_1438_);
v___x_1440_ = v___x_1434_;
goto v_reusejp_1439_;
}
else
{
lean_object* v_reuseFailAlloc_1441_; 
v_reuseFailAlloc_1441_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1441_, 0, v___x_1438_);
v___x_1440_ = v_reuseFailAlloc_1441_;
goto v_reusejp_1439_;
}
v_reusejp_1439_:
{
return v___x_1440_;
}
}
}
}
else
{
lean_object* v_a_1447_; lean_object* v___x_1449_; uint8_t v_isShared_1450_; uint8_t v_isSharedCheck_1454_; 
v_a_1447_ = lean_ctor_get(v___x_1431_, 0);
v_isSharedCheck_1454_ = !lean_is_exclusive(v___x_1431_);
if (v_isSharedCheck_1454_ == 0)
{
v___x_1449_ = v___x_1431_;
v_isShared_1450_ = v_isSharedCheck_1454_;
goto v_resetjp_1448_;
}
else
{
lean_inc(v_a_1447_);
lean_dec(v___x_1431_);
v___x_1449_ = lean_box(0);
v_isShared_1450_ = v_isSharedCheck_1454_;
goto v_resetjp_1448_;
}
v_resetjp_1448_:
{
lean_object* v___x_1452_; 
if (v_isShared_1450_ == 0)
{
v___x_1452_ = v___x_1449_;
goto v_reusejp_1451_;
}
else
{
lean_object* v_reuseFailAlloc_1453_; 
v_reuseFailAlloc_1453_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1453_, 0, v_a_1447_);
v___x_1452_ = v_reuseFailAlloc_1453_;
goto v_reusejp_1451_;
}
v_reusejp_1451_:
{
return v___x_1452_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__17(lean_object* v_init_1455_, lean_object* v_as_1456_, size_t v_sz_1457_, size_t v_i_1458_, lean_object* v_b_1459_){
_start:
{
uint8_t v___x_1461_; 
v___x_1461_ = lean_usize_dec_lt(v_i_1458_, v_sz_1457_);
if (v___x_1461_ == 0)
{
lean_object* v___x_1462_; 
v___x_1462_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1462_, 0, v_b_1459_);
return v___x_1462_;
}
else
{
lean_object* v_snd_1463_; lean_object* v___x_1465_; uint8_t v_isShared_1466_; uint8_t v_isSharedCheck_1497_; 
v_snd_1463_ = lean_ctor_get(v_b_1459_, 1);
v_isSharedCheck_1497_ = !lean_is_exclusive(v_b_1459_);
if (v_isSharedCheck_1497_ == 0)
{
lean_object* v_unused_1498_; 
v_unused_1498_ = lean_ctor_get(v_b_1459_, 0);
lean_dec(v_unused_1498_);
v___x_1465_ = v_b_1459_;
v_isShared_1466_ = v_isSharedCheck_1497_;
goto v_resetjp_1464_;
}
else
{
lean_inc(v_snd_1463_);
lean_dec(v_b_1459_);
v___x_1465_ = lean_box(0);
v_isShared_1466_ = v_isSharedCheck_1497_;
goto v_resetjp_1464_;
}
v_resetjp_1464_:
{
lean_object* v___x_1467_; lean_object* v_a_1468_; lean_object* v___x_1469_; 
v___x_1467_ = lean_box(0);
v_a_1468_ = lean_array_uget_borrowed(v_as_1456_, v_i_1458_);
lean_inc(v_snd_1463_);
v___x_1469_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15(v_init_1455_, v_a_1468_, v_snd_1463_);
if (lean_ptr_tag(v___x_1469_) == 0)
{
lean_object* v_a_1470_; lean_object* v___x_1472_; uint8_t v_isShared_1473_; uint8_t v_isSharedCheck_1488_; 
v_a_1470_ = lean_ctor_get(v___x_1469_, 0);
v_isSharedCheck_1488_ = !lean_is_exclusive(v___x_1469_);
if (v_isSharedCheck_1488_ == 0)
{
v___x_1472_ = v___x_1469_;
v_isShared_1473_ = v_isSharedCheck_1488_;
goto v_resetjp_1471_;
}
else
{
lean_inc(v_a_1470_);
lean_dec(v___x_1469_);
v___x_1472_ = lean_box(0);
v_isShared_1473_ = v_isSharedCheck_1488_;
goto v_resetjp_1471_;
}
v_resetjp_1471_:
{
if (lean_obj_tag(v_a_1470_) == 0)
{
lean_object* v___x_1474_; lean_object* v___x_1476_; 
v___x_1474_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1474_, 0, v_a_1470_);
if (v_isShared_1466_ == 0)
{
lean_ctor_set(v___x_1465_, 0, v___x_1474_);
v___x_1476_ = v___x_1465_;
goto v_reusejp_1475_;
}
else
{
lean_object* v_reuseFailAlloc_1480_; 
v_reuseFailAlloc_1480_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1480_, 0, v___x_1474_);
lean_ctor_set(v_reuseFailAlloc_1480_, 1, v_snd_1463_);
v___x_1476_ = v_reuseFailAlloc_1480_;
goto v_reusejp_1475_;
}
v_reusejp_1475_:
{
lean_object* v___x_1478_; 
if (v_isShared_1473_ == 0)
{
lean_ctor_set(v___x_1472_, 0, v___x_1476_);
v___x_1478_ = v___x_1472_;
goto v_reusejp_1477_;
}
else
{
lean_object* v_reuseFailAlloc_1479_; 
v_reuseFailAlloc_1479_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1479_, 0, v___x_1476_);
v___x_1478_ = v_reuseFailAlloc_1479_;
goto v_reusejp_1477_;
}
v_reusejp_1477_:
{
return v___x_1478_;
}
}
}
else
{
lean_object* v_a_1481_; lean_object* v___x_1483_; 
lean_del_object(v___x_1472_);
lean_dec(v_snd_1463_);
v_a_1481_ = lean_ctor_get(v_a_1470_, 0);
lean_inc(v_a_1481_);
lean_dec_ref_known(v_a_1470_, 1);
if (v_isShared_1466_ == 0)
{
lean_ctor_set(v___x_1465_, 1, v_a_1481_);
lean_ctor_set(v___x_1465_, 0, v___x_1467_);
v___x_1483_ = v___x_1465_;
goto v_reusejp_1482_;
}
else
{
lean_object* v_reuseFailAlloc_1487_; 
v_reuseFailAlloc_1487_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1487_, 0, v___x_1467_);
lean_ctor_set(v_reuseFailAlloc_1487_, 1, v_a_1481_);
v___x_1483_ = v_reuseFailAlloc_1487_;
goto v_reusejp_1482_;
}
v_reusejp_1482_:
{
size_t v___x_1484_; size_t v___x_1485_; 
v___x_1484_ = ((size_t)1ULL);
v___x_1485_ = lean_usize_add(v_i_1458_, v___x_1484_);
v_i_1458_ = v___x_1485_;
v_b_1459_ = v___x_1483_;
goto _start;
}
}
}
}
else
{
lean_object* v_a_1489_; lean_object* v___x_1491_; uint8_t v_isShared_1492_; uint8_t v_isSharedCheck_1496_; 
lean_del_object(v___x_1465_);
lean_dec(v_snd_1463_);
v_a_1489_ = lean_ctor_get(v___x_1469_, 0);
v_isSharedCheck_1496_ = !lean_is_exclusive(v___x_1469_);
if (v_isSharedCheck_1496_ == 0)
{
v___x_1491_ = v___x_1469_;
v_isShared_1492_ = v_isSharedCheck_1496_;
goto v_resetjp_1490_;
}
else
{
lean_inc(v_a_1489_);
lean_dec(v___x_1469_);
v___x_1491_ = lean_box(0);
v_isShared_1492_ = v_isSharedCheck_1496_;
goto v_resetjp_1490_;
}
v_resetjp_1490_:
{
lean_object* v___x_1494_; 
if (v_isShared_1492_ == 0)
{
v___x_1494_ = v___x_1491_;
goto v_reusejp_1493_;
}
else
{
lean_object* v_reuseFailAlloc_1495_; 
v_reuseFailAlloc_1495_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1495_, 0, v_a_1489_);
v___x_1494_ = v_reuseFailAlloc_1495_;
goto v_reusejp_1493_;
}
v_reusejp_1493_:
{
return v___x_1494_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__17___boxed(lean_object* v_init_1499_, lean_object* v_as_1500_, lean_object* v_sz_1501_, lean_object* v_i_1502_, lean_object* v_b_1503_, lean_object* v___y_1504_){
_start:
{
size_t v_sz_boxed_1505_; size_t v_i_boxed_1506_; lean_object* v_res_1507_; 
v_sz_boxed_1505_ = lean_unbox_usize(v_sz_1501_);
lean_dec(v_sz_1501_);
v_i_boxed_1506_ = lean_unbox_usize(v_i_1502_);
lean_dec(v_i_1502_);
v_res_1507_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__17(v_init_1499_, v_as_1500_, v_sz_boxed_1505_, v_i_boxed_1506_, v_b_1503_);
lean_dec_ref(v_as_1500_);
return v_res_1507_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15___boxed(lean_object* v_init_1508_, lean_object* v_n_1509_, lean_object* v_b_1510_, lean_object* v___y_1511_){
_start:
{
lean_object* v_res_1512_; 
v_res_1512_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15(v_init_1508_, v_n_1509_, v_b_1510_);
lean_dec_ref(v_n_1509_);
return v_res_1512_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16_spec__20(lean_object* v_as_1516_, size_t v_sz_1517_, size_t v_i_1518_, lean_object* v_b_1519_){
_start:
{
uint8_t v___x_1521_; 
v___x_1521_ = lean_usize_dec_lt(v_i_1518_, v_sz_1517_);
if (v___x_1521_ == 0)
{
lean_object* v___x_1522_; 
v___x_1522_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1522_, 0, v_b_1519_);
return v___x_1522_;
}
else
{
uint8_t v___x_1523_; lean_object* v_a_1524_; lean_object* v___x_1525_; lean_object* v___x_1526_; 
lean_dec_ref(v_b_1519_);
v___x_1523_ = 0;
v_a_1524_ = lean_array_uget_borrowed(v_as_1516_, v_i_1518_);
lean_inc(v_a_1524_);
v___x_1525_ = l_Lean_Message_toString(v_a_1524_, v___x_1523_);
v___x_1526_ = l_IO_eprintln___at___00main_spec__8(v___x_1525_);
if (lean_ptr_tag(v___x_1526_) == 0)
{
lean_object* v___x_1527_; size_t v___x_1528_; size_t v___x_1529_; 
lean_dec_ref_known(v___x_1526_, 1);
v___x_1527_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16_spec__20___closed__0));
v___x_1528_ = ((size_t)1ULL);
v___x_1529_ = lean_usize_add(v_i_1518_, v___x_1528_);
v_i_1518_ = v___x_1529_;
v_b_1519_ = v___x_1527_;
goto _start;
}
else
{
lean_object* v_a_1531_; lean_object* v___x_1533_; uint8_t v_isShared_1534_; uint8_t v_isSharedCheck_1538_; 
v_a_1531_ = lean_ctor_get(v___x_1526_, 0);
v_isSharedCheck_1538_ = !lean_is_exclusive(v___x_1526_);
if (v_isSharedCheck_1538_ == 0)
{
v___x_1533_ = v___x_1526_;
v_isShared_1534_ = v_isSharedCheck_1538_;
goto v_resetjp_1532_;
}
else
{
lean_inc(v_a_1531_);
lean_dec(v___x_1526_);
v___x_1533_ = lean_box(0);
v_isShared_1534_ = v_isSharedCheck_1538_;
goto v_resetjp_1532_;
}
v_resetjp_1532_:
{
lean_object* v___x_1536_; 
if (v_isShared_1534_ == 0)
{
v___x_1536_ = v___x_1533_;
goto v_reusejp_1535_;
}
else
{
lean_object* v_reuseFailAlloc_1537_; 
v_reuseFailAlloc_1537_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1537_, 0, v_a_1531_);
v___x_1536_ = v_reuseFailAlloc_1537_;
goto v_reusejp_1535_;
}
v_reusejp_1535_:
{
return v___x_1536_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16_spec__20___boxed(lean_object* v_as_1539_, lean_object* v_sz_1540_, lean_object* v_i_1541_, lean_object* v_b_1542_, lean_object* v___y_1543_){
_start:
{
size_t v_sz_boxed_1544_; size_t v_i_boxed_1545_; lean_object* v_res_1546_; 
v_sz_boxed_1544_ = lean_unbox_usize(v_sz_1540_);
lean_dec(v_sz_1540_);
v_i_boxed_1545_ = lean_unbox_usize(v_i_1541_);
lean_dec(v_i_1541_);
v_res_1546_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16_spec__20(v_as_1539_, v_sz_boxed_1544_, v_i_boxed_1545_, v_b_1542_);
lean_dec_ref(v_as_1539_);
return v_res_1546_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16(lean_object* v_as_1547_, size_t v_sz_1548_, size_t v_i_1549_, lean_object* v_b_1550_){
_start:
{
uint8_t v___x_1552_; 
v___x_1552_ = lean_usize_dec_lt(v_i_1549_, v_sz_1548_);
if (v___x_1552_ == 0)
{
lean_object* v___x_1553_; 
v___x_1553_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1553_, 0, v_b_1550_);
return v___x_1553_;
}
else
{
uint8_t v___x_1554_; lean_object* v_a_1555_; lean_object* v___x_1556_; lean_object* v___x_1557_; 
lean_dec_ref(v_b_1550_);
v___x_1554_ = 0;
v_a_1555_ = lean_array_uget_borrowed(v_as_1547_, v_i_1549_);
lean_inc(v_a_1555_);
v___x_1556_ = l_Lean_Message_toString(v_a_1555_, v___x_1554_);
v___x_1557_ = l_IO_eprintln___at___00main_spec__8(v___x_1556_);
if (lean_ptr_tag(v___x_1557_) == 0)
{
lean_object* v___x_1558_; size_t v___x_1559_; size_t v___x_1560_; lean_object* v___x_1561_; 
lean_dec_ref_known(v___x_1557_, 1);
v___x_1558_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16_spec__20___closed__0));
v___x_1559_ = ((size_t)1ULL);
v___x_1560_ = lean_usize_add(v_i_1549_, v___x_1559_);
v___x_1561_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16_spec__20(v_as_1547_, v_sz_1548_, v___x_1560_, v___x_1558_);
return v___x_1561_;
}
else
{
lean_object* v_a_1562_; lean_object* v___x_1564_; uint8_t v_isShared_1565_; uint8_t v_isSharedCheck_1569_; 
v_a_1562_ = lean_ctor_get(v___x_1557_, 0);
v_isSharedCheck_1569_ = !lean_is_exclusive(v___x_1557_);
if (v_isSharedCheck_1569_ == 0)
{
v___x_1564_ = v___x_1557_;
v_isShared_1565_ = v_isSharedCheck_1569_;
goto v_resetjp_1563_;
}
else
{
lean_inc(v_a_1562_);
lean_dec(v___x_1557_);
v___x_1564_ = lean_box(0);
v_isShared_1565_ = v_isSharedCheck_1569_;
goto v_resetjp_1563_;
}
v_resetjp_1563_:
{
lean_object* v___x_1567_; 
if (v_isShared_1565_ == 0)
{
v___x_1567_ = v___x_1564_;
goto v_reusejp_1566_;
}
else
{
lean_object* v_reuseFailAlloc_1568_; 
v_reuseFailAlloc_1568_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1568_, 0, v_a_1562_);
v___x_1567_ = v_reuseFailAlloc_1568_;
goto v_reusejp_1566_;
}
v_reusejp_1566_:
{
return v___x_1567_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16___boxed(lean_object* v_as_1570_, lean_object* v_sz_1571_, lean_object* v_i_1572_, lean_object* v_b_1573_, lean_object* v___y_1574_){
_start:
{
size_t v_sz_boxed_1575_; size_t v_i_boxed_1576_; lean_object* v_res_1577_; 
v_sz_boxed_1575_ = lean_unbox_usize(v_sz_1571_);
lean_dec(v_sz_1571_);
v_i_boxed_1576_ = lean_unbox_usize(v_i_1572_);
lean_dec(v_i_1572_);
v_res_1577_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16(v_as_1570_, v_sz_boxed_1575_, v_i_boxed_1576_, v_b_1573_);
lean_dec_ref(v_as_1570_);
return v_res_1577_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00main_spec__9(lean_object* v_t_1578_, lean_object* v_init_1579_){
_start:
{
lean_object* v_root_1581_; lean_object* v_tail_1582_; lean_object* v___x_1583_; 
v_root_1581_ = lean_ctor_get(v_t_1578_, 0);
v_tail_1582_ = lean_ctor_get(v_t_1578_, 1);
v___x_1583_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15(v_init_1579_, v_root_1581_, v_init_1579_);
if (lean_ptr_tag(v___x_1583_) == 0)
{
lean_object* v_a_1584_; lean_object* v___x_1586_; uint8_t v_isShared_1587_; uint8_t v_isSharedCheck_1620_; 
v_a_1584_ = lean_ctor_get(v___x_1583_, 0);
v_isSharedCheck_1620_ = !lean_is_exclusive(v___x_1583_);
if (v_isSharedCheck_1620_ == 0)
{
v___x_1586_ = v___x_1583_;
v_isShared_1587_ = v_isSharedCheck_1620_;
goto v_resetjp_1585_;
}
else
{
lean_inc(v_a_1584_);
lean_dec(v___x_1583_);
v___x_1586_ = lean_box(0);
v_isShared_1587_ = v_isSharedCheck_1620_;
goto v_resetjp_1585_;
}
v_resetjp_1585_:
{
if (lean_obj_tag(v_a_1584_) == 0)
{
lean_object* v_a_1588_; lean_object* v___x_1590_; 
v_a_1588_ = lean_ctor_get(v_a_1584_, 0);
lean_inc(v_a_1588_);
lean_dec_ref_known(v_a_1584_, 1);
if (v_isShared_1587_ == 0)
{
lean_ctor_set(v___x_1586_, 0, v_a_1588_);
v___x_1590_ = v___x_1586_;
goto v_reusejp_1589_;
}
else
{
lean_object* v_reuseFailAlloc_1591_; 
v_reuseFailAlloc_1591_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1591_, 0, v_a_1588_);
v___x_1590_ = v_reuseFailAlloc_1591_;
goto v_reusejp_1589_;
}
v_reusejp_1589_:
{
return v___x_1590_;
}
}
else
{
lean_object* v_a_1592_; lean_object* v___x_1593_; lean_object* v___x_1594_; size_t v_sz_1595_; size_t v___x_1596_; lean_object* v___x_1597_; 
lean_del_object(v___x_1586_);
v_a_1592_ = lean_ctor_get(v_a_1584_, 0);
lean_inc(v_a_1592_);
lean_dec_ref_known(v_a_1584_, 1);
v___x_1593_ = lean_box(0);
v___x_1594_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1594_, 0, v___x_1593_);
lean_ctor_set(v___x_1594_, 1, v_a_1592_);
v_sz_1595_ = lean_array_size(v_tail_1582_);
v___x_1596_ = ((size_t)0ULL);
v___x_1597_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16(v_tail_1582_, v_sz_1595_, v___x_1596_, v___x_1594_);
if (lean_ptr_tag(v___x_1597_) == 0)
{
lean_object* v_a_1598_; lean_object* v___x_1600_; uint8_t v_isShared_1601_; uint8_t v_isSharedCheck_1611_; 
v_a_1598_ = lean_ctor_get(v___x_1597_, 0);
v_isSharedCheck_1611_ = !lean_is_exclusive(v___x_1597_);
if (v_isSharedCheck_1611_ == 0)
{
v___x_1600_ = v___x_1597_;
v_isShared_1601_ = v_isSharedCheck_1611_;
goto v_resetjp_1599_;
}
else
{
lean_inc(v_a_1598_);
lean_dec(v___x_1597_);
v___x_1600_ = lean_box(0);
v_isShared_1601_ = v_isSharedCheck_1611_;
goto v_resetjp_1599_;
}
v_resetjp_1599_:
{
lean_object* v_fst_1602_; 
v_fst_1602_ = lean_ctor_get(v_a_1598_, 0);
if (!lean_is_scalar(v_fst_1602_))
{
lean_object* v_val_1607_; lean_object* v___x_1609_; 
lean_inc_ref(v_fst_1602_);
lean_dec(v_a_1598_);
v_val_1607_ = lean_ctor_get(v_fst_1602_, 0);
lean_inc(v_val_1607_);
lean_dec_ref_known(v_fst_1602_, 1);
if (v_isShared_1601_ == 0)
{
lean_ctor_set(v___x_1600_, 0, v_val_1607_);
v___x_1609_ = v___x_1600_;
goto v_reusejp_1608_;
}
else
{
lean_object* v_reuseFailAlloc_1610_; 
v_reuseFailAlloc_1610_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1610_, 0, v_val_1607_);
v___x_1609_ = v_reuseFailAlloc_1610_;
goto v_reusejp_1608_;
}
v_reusejp_1608_:
{
return v___x_1609_;
}
}
else
{
lean_object* v_snd_1603_; lean_object* v___x_1605_; 
v_snd_1603_ = lean_ctor_get(v_a_1598_, 1);
lean_inc(v_snd_1603_);
lean_dec(v_a_1598_);
if (v_isShared_1601_ == 0)
{
lean_ctor_set(v___x_1600_, 0, v_snd_1603_);
v___x_1605_ = v___x_1600_;
goto v_reusejp_1604_;
}
else
{
lean_object* v_reuseFailAlloc_1606_; 
v_reuseFailAlloc_1606_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1606_, 0, v_snd_1603_);
v___x_1605_ = v_reuseFailAlloc_1606_;
goto v_reusejp_1604_;
}
v_reusejp_1604_:
{
return v___x_1605_;
}
}
}
}
else
{
lean_object* v_a_1612_; lean_object* v___x_1614_; uint8_t v_isShared_1615_; uint8_t v_isSharedCheck_1619_; 
v_a_1612_ = lean_ctor_get(v___x_1597_, 0);
v_isSharedCheck_1619_ = !lean_is_exclusive(v___x_1597_);
if (v_isSharedCheck_1619_ == 0)
{
v___x_1614_ = v___x_1597_;
v_isShared_1615_ = v_isSharedCheck_1619_;
goto v_resetjp_1613_;
}
else
{
lean_inc(v_a_1612_);
lean_dec(v___x_1597_);
v___x_1614_ = lean_box(0);
v_isShared_1615_ = v_isSharedCheck_1619_;
goto v_resetjp_1613_;
}
v_resetjp_1613_:
{
lean_object* v___x_1617_; 
if (v_isShared_1615_ == 0)
{
v___x_1617_ = v___x_1614_;
goto v_reusejp_1616_;
}
else
{
lean_object* v_reuseFailAlloc_1618_; 
v_reuseFailAlloc_1618_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1618_, 0, v_a_1612_);
v___x_1617_ = v_reuseFailAlloc_1618_;
goto v_reusejp_1616_;
}
v_reusejp_1616_:
{
return v___x_1617_;
}
}
}
}
}
}
else
{
lean_object* v_a_1621_; lean_object* v___x_1623_; uint8_t v_isShared_1624_; uint8_t v_isSharedCheck_1628_; 
v_a_1621_ = lean_ctor_get(v___x_1583_, 0);
v_isSharedCheck_1628_ = !lean_is_exclusive(v___x_1583_);
if (v_isSharedCheck_1628_ == 0)
{
v___x_1623_ = v___x_1583_;
v_isShared_1624_ = v_isSharedCheck_1628_;
goto v_resetjp_1622_;
}
else
{
lean_inc(v_a_1621_);
lean_dec(v___x_1583_);
v___x_1623_ = lean_box(0);
v_isShared_1624_ = v_isSharedCheck_1628_;
goto v_resetjp_1622_;
}
v_resetjp_1622_:
{
lean_object* v___x_1626_; 
if (v_isShared_1624_ == 0)
{
v___x_1626_ = v___x_1623_;
goto v_reusejp_1625_;
}
else
{
lean_object* v_reuseFailAlloc_1627_; 
v_reuseFailAlloc_1627_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1627_, 0, v_a_1621_);
v___x_1626_ = v_reuseFailAlloc_1627_;
goto v_reusejp_1625_;
}
v_reusejp_1625_:
{
return v___x_1626_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00main_spec__9___boxed(lean_object* v_t_1629_, lean_object* v_init_1630_, lean_object* v___y_1631_){
_start:
{
lean_object* v_res_1632_; 
v_res_1632_ = l_Lean_PersistentArray_forIn___at___00main_spec__9(v_t_1629_, v_init_1630_);
lean_dec_ref(v_t_1629_);
return v_res_1632_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32_spec__44___redArg(lean_object* v_as_1633_, size_t v_sz_1634_, size_t v_i_1635_, lean_object* v_b_1636_, lean_object* v___y_1637_){
_start:
{
uint8_t v___x_1639_; 
v___x_1639_ = lean_usize_dec_lt(v_i_1635_, v_sz_1634_);
if (v___x_1639_ == 0)
{
lean_object* v___x_1640_; 
v___x_1640_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1640_, 0, v_b_1636_);
return v___x_1640_;
}
else
{
uint8_t v___x_1641_; lean_object* v_a_1642_; lean_object* v___x_1643_; lean_object* v_ref_1644_; lean_object* v___x_1645_; 
lean_dec_ref(v_b_1636_);
v___x_1641_ = 0;
v_a_1642_ = lean_array_uget_borrowed(v_as_1633_, v_i_1635_);
lean_inc(v_a_1642_);
v___x_1643_ = l_Lean_Message_toString(v_a_1642_, v___x_1641_);
v_ref_1644_ = lean_ctor_get(v___y_1637_, 2);
v___x_1645_ = l_IO_eprintln___at___00main_spec__8(v___x_1643_);
if (lean_ptr_tag(v___x_1645_) == 0)
{
lean_object* v___x_1646_; size_t v___x_1647_; size_t v___x_1648_; 
lean_dec_ref_known(v___x_1645_, 1);
v___x_1646_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16_spec__20___closed__0));
v___x_1647_ = ((size_t)1ULL);
v___x_1648_ = lean_usize_add(v_i_1635_, v___x_1647_);
v_i_1635_ = v___x_1648_;
v_b_1636_ = v___x_1646_;
goto _start;
}
else
{
lean_object* v_a_1650_; lean_object* v___x_1652_; uint8_t v_isShared_1653_; uint8_t v_isSharedCheck_1661_; 
v_a_1650_ = lean_ctor_get(v___x_1645_, 0);
v_isSharedCheck_1661_ = !lean_is_exclusive(v___x_1645_);
if (v_isSharedCheck_1661_ == 0)
{
v___x_1652_ = v___x_1645_;
v_isShared_1653_ = v_isSharedCheck_1661_;
goto v_resetjp_1651_;
}
else
{
lean_inc(v_a_1650_);
lean_dec(v___x_1645_);
v___x_1652_ = lean_box(0);
v_isShared_1653_ = v_isSharedCheck_1661_;
goto v_resetjp_1651_;
}
v_resetjp_1651_:
{
lean_object* v___x_1654_; lean_object* v___x_1655_; lean_object* v___x_1656_; lean_object* v___x_1657_; lean_object* v___x_1659_; 
v___x_1654_ = lean_io_error_to_string(v_a_1650_);
v___x_1655_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1655_, 0, v___x_1654_);
v___x_1656_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1656_, 0, v___x_1655_);
lean_inc(v_ref_1644_);
v___x_1657_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1657_, 0, v_ref_1644_);
lean_ctor_set(v___x_1657_, 1, v___x_1656_);
if (v_isShared_1653_ == 0)
{
lean_ctor_set(v___x_1652_, 0, v___x_1657_);
v___x_1659_ = v___x_1652_;
goto v_reusejp_1658_;
}
else
{
lean_object* v_reuseFailAlloc_1660_; 
v_reuseFailAlloc_1660_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1660_, 0, v___x_1657_);
v___x_1659_ = v_reuseFailAlloc_1660_;
goto v_reusejp_1658_;
}
v_reusejp_1658_:
{
return v___x_1659_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32_spec__44___redArg___boxed(lean_object* v_as_1662_, lean_object* v_sz_1663_, lean_object* v_i_1664_, lean_object* v_b_1665_, lean_object* v___y_1666_, lean_object* v___y_1667_){
_start:
{
size_t v_sz_boxed_1668_; size_t v_i_boxed_1669_; lean_object* v_res_1670_; 
v_sz_boxed_1668_ = lean_unbox_usize(v_sz_1663_);
lean_dec(v_sz_1663_);
v_i_boxed_1669_ = lean_unbox_usize(v_i_1664_);
lean_dec(v_i_1664_);
v_res_1670_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32_spec__44___redArg(v_as_1662_, v_sz_boxed_1668_, v_i_boxed_1669_, v_b_1665_, v___y_1666_);
lean_dec_ref(v___y_1666_);
lean_dec_ref(v_as_1662_);
return v_res_1670_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32(lean_object* v_as_1671_, size_t v_sz_1672_, size_t v_i_1673_, lean_object* v_b_1674_, lean_object* v___y_1675_, lean_object* v___y_1676_){
_start:
{
uint8_t v___x_1678_; 
v___x_1678_ = lean_usize_dec_lt(v_i_1673_, v_sz_1672_);
if (v___x_1678_ == 0)
{
lean_object* v___x_1679_; 
v___x_1679_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1679_, 0, v_b_1674_);
return v___x_1679_;
}
else
{
uint8_t v___x_1680_; lean_object* v_a_1681_; lean_object* v___x_1682_; lean_object* v_ref_1683_; lean_object* v___x_1684_; 
lean_dec_ref(v_b_1674_);
v___x_1680_ = 0;
v_a_1681_ = lean_array_uget_borrowed(v_as_1671_, v_i_1673_);
lean_inc(v_a_1681_);
v___x_1682_ = l_Lean_Message_toString(v_a_1681_, v___x_1680_);
v_ref_1683_ = lean_ctor_get(v___y_1675_, 2);
v___x_1684_ = l_IO_eprintln___at___00main_spec__8(v___x_1682_);
if (lean_ptr_tag(v___x_1684_) == 0)
{
lean_object* v___x_1685_; size_t v___x_1686_; size_t v___x_1687_; lean_object* v___x_1688_; 
lean_dec_ref_known(v___x_1684_, 1);
v___x_1685_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16_spec__20___closed__0));
v___x_1686_ = ((size_t)1ULL);
v___x_1687_ = lean_usize_add(v_i_1673_, v___x_1686_);
v___x_1688_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32_spec__44___redArg(v_as_1671_, v_sz_1672_, v___x_1687_, v___x_1685_, v___y_1675_);
return v___x_1688_;
}
else
{
lean_object* v_a_1689_; lean_object* v___x_1691_; uint8_t v_isShared_1692_; uint8_t v_isSharedCheck_1700_; 
v_a_1689_ = lean_ctor_get(v___x_1684_, 0);
v_isSharedCheck_1700_ = !lean_is_exclusive(v___x_1684_);
if (v_isSharedCheck_1700_ == 0)
{
v___x_1691_ = v___x_1684_;
v_isShared_1692_ = v_isSharedCheck_1700_;
goto v_resetjp_1690_;
}
else
{
lean_inc(v_a_1689_);
lean_dec(v___x_1684_);
v___x_1691_ = lean_box(0);
v_isShared_1692_ = v_isSharedCheck_1700_;
goto v_resetjp_1690_;
}
v_resetjp_1690_:
{
lean_object* v___x_1693_; lean_object* v___x_1694_; lean_object* v___x_1695_; lean_object* v___x_1696_; lean_object* v___x_1698_; 
v___x_1693_ = lean_io_error_to_string(v_a_1689_);
v___x_1694_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1694_, 0, v___x_1693_);
v___x_1695_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1695_, 0, v___x_1694_);
lean_inc(v_ref_1683_);
v___x_1696_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1696_, 0, v_ref_1683_);
lean_ctor_set(v___x_1696_, 1, v___x_1695_);
if (v_isShared_1692_ == 0)
{
lean_ctor_set(v___x_1691_, 0, v___x_1696_);
v___x_1698_ = v___x_1691_;
goto v_reusejp_1697_;
}
else
{
lean_object* v_reuseFailAlloc_1699_; 
v_reuseFailAlloc_1699_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1699_, 0, v___x_1696_);
v___x_1698_ = v_reuseFailAlloc_1699_;
goto v_reusejp_1697_;
}
v_reusejp_1697_:
{
return v___x_1698_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32___boxed(lean_object* v_as_1701_, lean_object* v_sz_1702_, lean_object* v_i_1703_, lean_object* v_b_1704_, lean_object* v___y_1705_, lean_object* v___y_1706_, lean_object* v___y_1707_){
_start:
{
size_t v_sz_boxed_1708_; size_t v_i_boxed_1709_; lean_object* v_res_1710_; 
v_sz_boxed_1708_ = lean_unbox_usize(v_sz_1702_);
lean_dec(v_sz_1702_);
v_i_boxed_1709_ = lean_unbox_usize(v_i_1703_);
lean_dec(v_i_1703_);
v_res_1710_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32(v_as_1701_, v_sz_boxed_1708_, v_i_boxed_1709_, v_b_1704_, v___y_1705_, v___y_1706_);
lean_dec(v___y_1706_);
lean_dec_ref(v___y_1705_);
lean_dec_ref(v_as_1701_);
return v_res_1710_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__42_spec__56___redArg(lean_object* v_as_1711_, size_t v_sz_1712_, size_t v_i_1713_, lean_object* v_b_1714_, lean_object* v___y_1715_){
_start:
{
uint8_t v___x_1717_; 
v___x_1717_ = lean_usize_dec_lt(v_i_1713_, v_sz_1712_);
if (v___x_1717_ == 0)
{
lean_object* v___x_1718_; 
v___x_1718_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1718_, 0, v_b_1714_);
return v___x_1718_;
}
else
{
uint8_t v___x_1719_; lean_object* v_a_1720_; lean_object* v___x_1721_; lean_object* v_ref_1722_; lean_object* v___x_1723_; 
lean_dec_ref(v_b_1714_);
v___x_1719_ = 0;
v_a_1720_ = lean_array_uget_borrowed(v_as_1711_, v_i_1713_);
lean_inc(v_a_1720_);
v___x_1721_ = l_Lean_Message_toString(v_a_1720_, v___x_1719_);
v_ref_1722_ = lean_ctor_get(v___y_1715_, 2);
v___x_1723_ = l_IO_eprintln___at___00main_spec__8(v___x_1721_);
if (lean_ptr_tag(v___x_1723_) == 0)
{
lean_object* v___x_1724_; size_t v___x_1725_; size_t v___x_1726_; 
lean_dec_ref_known(v___x_1723_, 1);
v___x_1724_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18_spec__33___closed__0));
v___x_1725_ = ((size_t)1ULL);
v___x_1726_ = lean_usize_add(v_i_1713_, v___x_1725_);
v_i_1713_ = v___x_1726_;
v_b_1714_ = v___x_1724_;
goto _start;
}
else
{
lean_object* v_a_1728_; lean_object* v___x_1730_; uint8_t v_isShared_1731_; uint8_t v_isSharedCheck_1739_; 
v_a_1728_ = lean_ctor_get(v___x_1723_, 0);
v_isSharedCheck_1739_ = !lean_is_exclusive(v___x_1723_);
if (v_isSharedCheck_1739_ == 0)
{
v___x_1730_ = v___x_1723_;
v_isShared_1731_ = v_isSharedCheck_1739_;
goto v_resetjp_1729_;
}
else
{
lean_inc(v_a_1728_);
lean_dec(v___x_1723_);
v___x_1730_ = lean_box(0);
v_isShared_1731_ = v_isSharedCheck_1739_;
goto v_resetjp_1729_;
}
v_resetjp_1729_:
{
lean_object* v___x_1732_; lean_object* v___x_1733_; lean_object* v___x_1734_; lean_object* v___x_1735_; lean_object* v___x_1737_; 
v___x_1732_ = lean_io_error_to_string(v_a_1728_);
v___x_1733_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1733_, 0, v___x_1732_);
v___x_1734_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1734_, 0, v___x_1733_);
lean_inc(v_ref_1722_);
v___x_1735_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1735_, 0, v_ref_1722_);
lean_ctor_set(v___x_1735_, 1, v___x_1734_);
if (v_isShared_1731_ == 0)
{
lean_ctor_set(v___x_1730_, 0, v___x_1735_);
v___x_1737_ = v___x_1730_;
goto v_reusejp_1736_;
}
else
{
lean_object* v_reuseFailAlloc_1738_; 
v_reuseFailAlloc_1738_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1738_, 0, v___x_1735_);
v___x_1737_ = v_reuseFailAlloc_1738_;
goto v_reusejp_1736_;
}
v_reusejp_1736_:
{
return v___x_1737_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__42_spec__56___redArg___boxed(lean_object* v_as_1740_, lean_object* v_sz_1741_, lean_object* v_i_1742_, lean_object* v_b_1743_, lean_object* v___y_1744_, lean_object* v___y_1745_){
_start:
{
size_t v_sz_boxed_1746_; size_t v_i_boxed_1747_; lean_object* v_res_1748_; 
v_sz_boxed_1746_ = lean_unbox_usize(v_sz_1741_);
lean_dec(v_sz_1741_);
v_i_boxed_1747_ = lean_unbox_usize(v_i_1742_);
lean_dec(v_i_1742_);
v_res_1748_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__42_spec__56___redArg(v_as_1740_, v_sz_boxed_1746_, v_i_boxed_1747_, v_b_1743_, v___y_1744_);
lean_dec_ref(v___y_1744_);
lean_dec_ref(v_as_1740_);
return v_res_1748_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__42(lean_object* v_as_1749_, size_t v_sz_1750_, size_t v_i_1751_, lean_object* v_b_1752_, lean_object* v___y_1753_, lean_object* v___y_1754_){
_start:
{
uint8_t v___x_1756_; 
v___x_1756_ = lean_usize_dec_lt(v_i_1751_, v_sz_1750_);
if (v___x_1756_ == 0)
{
lean_object* v___x_1757_; 
v___x_1757_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1757_, 0, v_b_1752_);
return v___x_1757_;
}
else
{
uint8_t v___x_1758_; lean_object* v_a_1759_; lean_object* v___x_1760_; lean_object* v_ref_1761_; lean_object* v___x_1762_; 
lean_dec_ref(v_b_1752_);
v___x_1758_ = 0;
v_a_1759_ = lean_array_uget_borrowed(v_as_1749_, v_i_1751_);
lean_inc(v_a_1759_);
v___x_1760_ = l_Lean_Message_toString(v_a_1759_, v___x_1758_);
v_ref_1761_ = lean_ctor_get(v___y_1753_, 2);
v___x_1762_ = l_IO_eprintln___at___00main_spec__8(v___x_1760_);
if (lean_ptr_tag(v___x_1762_) == 0)
{
lean_object* v___x_1763_; size_t v___x_1764_; size_t v___x_1765_; lean_object* v___x_1766_; 
lean_dec_ref_known(v___x_1762_, 1);
v___x_1763_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18_spec__33___closed__0));
v___x_1764_ = ((size_t)1ULL);
v___x_1765_ = lean_usize_add(v_i_1751_, v___x_1764_);
v___x_1766_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__42_spec__56___redArg(v_as_1749_, v_sz_1750_, v___x_1765_, v___x_1763_, v___y_1753_);
return v___x_1766_;
}
else
{
lean_object* v_a_1767_; lean_object* v___x_1769_; uint8_t v_isShared_1770_; uint8_t v_isSharedCheck_1778_; 
v_a_1767_ = lean_ctor_get(v___x_1762_, 0);
v_isSharedCheck_1778_ = !lean_is_exclusive(v___x_1762_);
if (v_isSharedCheck_1778_ == 0)
{
v___x_1769_ = v___x_1762_;
v_isShared_1770_ = v_isSharedCheck_1778_;
goto v_resetjp_1768_;
}
else
{
lean_inc(v_a_1767_);
lean_dec(v___x_1762_);
v___x_1769_ = lean_box(0);
v_isShared_1770_ = v_isSharedCheck_1778_;
goto v_resetjp_1768_;
}
v_resetjp_1768_:
{
lean_object* v___x_1771_; lean_object* v___x_1772_; lean_object* v___x_1773_; lean_object* v___x_1774_; lean_object* v___x_1776_; 
v___x_1771_ = lean_io_error_to_string(v_a_1767_);
v___x_1772_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1772_, 0, v___x_1771_);
v___x_1773_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1773_, 0, v___x_1772_);
lean_inc(v_ref_1761_);
v___x_1774_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1774_, 0, v_ref_1761_);
lean_ctor_set(v___x_1774_, 1, v___x_1773_);
if (v_isShared_1770_ == 0)
{
lean_ctor_set(v___x_1769_, 0, v___x_1774_);
v___x_1776_ = v___x_1769_;
goto v_reusejp_1775_;
}
else
{
lean_object* v_reuseFailAlloc_1777_; 
v_reuseFailAlloc_1777_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1777_, 0, v___x_1774_);
v___x_1776_ = v_reuseFailAlloc_1777_;
goto v_reusejp_1775_;
}
v_reusejp_1775_:
{
return v___x_1776_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__42___boxed(lean_object* v_as_1779_, lean_object* v_sz_1780_, lean_object* v_i_1781_, lean_object* v_b_1782_, lean_object* v___y_1783_, lean_object* v___y_1784_, lean_object* v___y_1785_){
_start:
{
size_t v_sz_boxed_1786_; size_t v_i_boxed_1787_; lean_object* v_res_1788_; 
v_sz_boxed_1786_ = lean_unbox_usize(v_sz_1780_);
lean_dec(v_sz_1780_);
v_i_boxed_1787_ = lean_unbox_usize(v_i_1781_);
lean_dec(v_i_1781_);
v_res_1788_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__42(v_as_1779_, v_sz_boxed_1786_, v_i_boxed_1787_, v_b_1782_, v___y_1783_, v___y_1784_);
lean_dec(v___y_1784_);
lean_dec_ref(v___y_1783_);
lean_dec_ref(v_as_1779_);
return v_res_1788_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31(lean_object* v_init_1789_, lean_object* v_n_1790_, lean_object* v_b_1791_, lean_object* v___y_1792_, lean_object* v___y_1793_){
_start:
{
if (lean_ptr_tag(v_n_1790_) == 0)
{
lean_object* v_cs_1795_; lean_object* v___x_1796_; lean_object* v___x_1797_; size_t v_sz_1798_; size_t v___x_1799_; lean_object* v___x_1800_; 
v_cs_1795_ = lean_ctor_get(v_n_1790_, 0);
v___x_1796_ = lean_box(0);
v___x_1797_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1797_, 0, v___x_1796_);
lean_ctor_set(v___x_1797_, 1, v_b_1791_);
v_sz_1798_ = lean_array_size(v_cs_1795_);
v___x_1799_ = ((size_t)0ULL);
v___x_1800_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__41(v_init_1789_, v_cs_1795_, v_sz_1798_, v___x_1799_, v___x_1797_, v___y_1792_, v___y_1793_);
if (lean_ptr_tag(v___x_1800_) == 0)
{
lean_object* v_a_1801_; lean_object* v___x_1803_; uint8_t v_isShared_1804_; uint8_t v_isSharedCheck_1815_; 
v_a_1801_ = lean_ctor_get(v___x_1800_, 0);
v_isSharedCheck_1815_ = !lean_is_exclusive(v___x_1800_);
if (v_isSharedCheck_1815_ == 0)
{
v___x_1803_ = v___x_1800_;
v_isShared_1804_ = v_isSharedCheck_1815_;
goto v_resetjp_1802_;
}
else
{
lean_inc(v_a_1801_);
lean_dec(v___x_1800_);
v___x_1803_ = lean_box(0);
v_isShared_1804_ = v_isSharedCheck_1815_;
goto v_resetjp_1802_;
}
v_resetjp_1802_:
{
lean_object* v_fst_1805_; 
v_fst_1805_ = lean_ctor_get(v_a_1801_, 0);
if (!lean_is_scalar(v_fst_1805_))
{
lean_object* v_val_1811_; lean_object* v___x_1813_; 
lean_inc_ref(v_fst_1805_);
lean_dec(v_a_1801_);
v_val_1811_ = lean_ctor_get(v_fst_1805_, 0);
lean_inc(v_val_1811_);
lean_dec_ref_known(v_fst_1805_, 1);
if (v_isShared_1804_ == 0)
{
lean_ctor_set(v___x_1803_, 0, v_val_1811_);
v___x_1813_ = v___x_1803_;
goto v_reusejp_1812_;
}
else
{
lean_object* v_reuseFailAlloc_1814_; 
v_reuseFailAlloc_1814_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1814_, 0, v_val_1811_);
v___x_1813_ = v_reuseFailAlloc_1814_;
goto v_reusejp_1812_;
}
v_reusejp_1812_:
{
return v___x_1813_;
}
}
else
{
lean_object* v_snd_1806_; lean_object* v___x_1807_; lean_object* v___x_1809_; 
v_snd_1806_ = lean_ctor_get(v_a_1801_, 1);
lean_inc(v_snd_1806_);
lean_dec(v_a_1801_);
v___x_1807_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1807_, 0, v_snd_1806_);
if (v_isShared_1804_ == 0)
{
lean_ctor_set(v___x_1803_, 0, v___x_1807_);
v___x_1809_ = v___x_1803_;
goto v_reusejp_1808_;
}
else
{
lean_object* v_reuseFailAlloc_1810_; 
v_reuseFailAlloc_1810_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1810_, 0, v___x_1807_);
v___x_1809_ = v_reuseFailAlloc_1810_;
goto v_reusejp_1808_;
}
v_reusejp_1808_:
{
return v___x_1809_;
}
}
}
}
else
{
lean_object* v_a_1816_; lean_object* v___x_1818_; uint8_t v_isShared_1819_; uint8_t v_isSharedCheck_1823_; 
v_a_1816_ = lean_ctor_get(v___x_1800_, 0);
v_isSharedCheck_1823_ = !lean_is_exclusive(v___x_1800_);
if (v_isSharedCheck_1823_ == 0)
{
v___x_1818_ = v___x_1800_;
v_isShared_1819_ = v_isSharedCheck_1823_;
goto v_resetjp_1817_;
}
else
{
lean_inc(v_a_1816_);
lean_dec(v___x_1800_);
v___x_1818_ = lean_box(0);
v_isShared_1819_ = v_isSharedCheck_1823_;
goto v_resetjp_1817_;
}
v_resetjp_1817_:
{
lean_object* v___x_1821_; 
if (v_isShared_1819_ == 0)
{
v___x_1821_ = v___x_1818_;
goto v_reusejp_1820_;
}
else
{
lean_object* v_reuseFailAlloc_1822_; 
v_reuseFailAlloc_1822_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1822_, 0, v_a_1816_);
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
lean_object* v_vs_1824_; lean_object* v___x_1825_; lean_object* v___x_1826_; size_t v_sz_1827_; size_t v___x_1828_; lean_object* v___x_1829_; 
v_vs_1824_ = lean_ctor_get(v_n_1790_, 0);
v___x_1825_ = lean_box(0);
v___x_1826_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1826_, 0, v___x_1825_);
lean_ctor_set(v___x_1826_, 1, v_b_1791_);
v_sz_1827_ = lean_array_size(v_vs_1824_);
v___x_1828_ = ((size_t)0ULL);
v___x_1829_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__42(v_vs_1824_, v_sz_1827_, v___x_1828_, v___x_1826_, v___y_1792_, v___y_1793_);
if (lean_ptr_tag(v___x_1829_) == 0)
{
lean_object* v_a_1830_; lean_object* v___x_1832_; uint8_t v_isShared_1833_; uint8_t v_isSharedCheck_1844_; 
v_a_1830_ = lean_ctor_get(v___x_1829_, 0);
v_isSharedCheck_1844_ = !lean_is_exclusive(v___x_1829_);
if (v_isSharedCheck_1844_ == 0)
{
v___x_1832_ = v___x_1829_;
v_isShared_1833_ = v_isSharedCheck_1844_;
goto v_resetjp_1831_;
}
else
{
lean_inc(v_a_1830_);
lean_dec(v___x_1829_);
v___x_1832_ = lean_box(0);
v_isShared_1833_ = v_isSharedCheck_1844_;
goto v_resetjp_1831_;
}
v_resetjp_1831_:
{
lean_object* v_fst_1834_; 
v_fst_1834_ = lean_ctor_get(v_a_1830_, 0);
if (!lean_is_scalar(v_fst_1834_))
{
lean_object* v_val_1840_; lean_object* v___x_1842_; 
lean_inc_ref(v_fst_1834_);
lean_dec(v_a_1830_);
v_val_1840_ = lean_ctor_get(v_fst_1834_, 0);
lean_inc(v_val_1840_);
lean_dec_ref_known(v_fst_1834_, 1);
if (v_isShared_1833_ == 0)
{
lean_ctor_set(v___x_1832_, 0, v_val_1840_);
v___x_1842_ = v___x_1832_;
goto v_reusejp_1841_;
}
else
{
lean_object* v_reuseFailAlloc_1843_; 
v_reuseFailAlloc_1843_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1843_, 0, v_val_1840_);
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
lean_object* v_snd_1835_; lean_object* v___x_1836_; lean_object* v___x_1838_; 
v_snd_1835_ = lean_ctor_get(v_a_1830_, 1);
lean_inc(v_snd_1835_);
lean_dec(v_a_1830_);
v___x_1836_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1836_, 0, v_snd_1835_);
if (v_isShared_1833_ == 0)
{
lean_ctor_set(v___x_1832_, 0, v___x_1836_);
v___x_1838_ = v___x_1832_;
goto v_reusejp_1837_;
}
else
{
lean_object* v_reuseFailAlloc_1839_; 
v_reuseFailAlloc_1839_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1839_, 0, v___x_1836_);
v___x_1838_ = v_reuseFailAlloc_1839_;
goto v_reusejp_1837_;
}
v_reusejp_1837_:
{
return v___x_1838_;
}
}
}
}
else
{
lean_object* v_a_1845_; lean_object* v___x_1847_; uint8_t v_isShared_1848_; uint8_t v_isSharedCheck_1852_; 
v_a_1845_ = lean_ctor_get(v___x_1829_, 0);
v_isSharedCheck_1852_ = !lean_is_exclusive(v___x_1829_);
if (v_isSharedCheck_1852_ == 0)
{
v___x_1847_ = v___x_1829_;
v_isShared_1848_ = v_isSharedCheck_1852_;
goto v_resetjp_1846_;
}
else
{
lean_inc(v_a_1845_);
lean_dec(v___x_1829_);
v___x_1847_ = lean_box(0);
v_isShared_1848_ = v_isSharedCheck_1852_;
goto v_resetjp_1846_;
}
v_resetjp_1846_:
{
lean_object* v___x_1850_; 
if (v_isShared_1848_ == 0)
{
v___x_1850_ = v___x_1847_;
goto v_reusejp_1849_;
}
else
{
lean_object* v_reuseFailAlloc_1851_; 
v_reuseFailAlloc_1851_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1851_, 0, v_a_1845_);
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
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__41(lean_object* v_init_1853_, lean_object* v_as_1854_, size_t v_sz_1855_, size_t v_i_1856_, lean_object* v_b_1857_, lean_object* v___y_1858_, lean_object* v___y_1859_){
_start:
{
uint8_t v___x_1861_; 
v___x_1861_ = lean_usize_dec_lt(v_i_1856_, v_sz_1855_);
if (v___x_1861_ == 0)
{
lean_object* v___x_1862_; 
v___x_1862_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1862_, 0, v_b_1857_);
return v___x_1862_;
}
else
{
lean_object* v_snd_1863_; lean_object* v___x_1865_; uint8_t v_isShared_1866_; uint8_t v_isSharedCheck_1897_; 
v_snd_1863_ = lean_ctor_get(v_b_1857_, 1);
v_isSharedCheck_1897_ = !lean_is_exclusive(v_b_1857_);
if (v_isSharedCheck_1897_ == 0)
{
lean_object* v_unused_1898_; 
v_unused_1898_ = lean_ctor_get(v_b_1857_, 0);
lean_dec(v_unused_1898_);
v___x_1865_ = v_b_1857_;
v_isShared_1866_ = v_isSharedCheck_1897_;
goto v_resetjp_1864_;
}
else
{
lean_inc(v_snd_1863_);
lean_dec(v_b_1857_);
v___x_1865_ = lean_box(0);
v_isShared_1866_ = v_isSharedCheck_1897_;
goto v_resetjp_1864_;
}
v_resetjp_1864_:
{
lean_object* v___x_1867_; lean_object* v_a_1868_; lean_object* v___x_1869_; 
v___x_1867_ = lean_box(0);
v_a_1868_ = lean_array_uget_borrowed(v_as_1854_, v_i_1856_);
lean_inc(v_snd_1863_);
v___x_1869_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31(v_init_1853_, v_a_1868_, v_snd_1863_, v___y_1858_, v___y_1859_);
if (lean_ptr_tag(v___x_1869_) == 0)
{
lean_object* v_a_1870_; lean_object* v___x_1872_; uint8_t v_isShared_1873_; uint8_t v_isSharedCheck_1888_; 
v_a_1870_ = lean_ctor_get(v___x_1869_, 0);
v_isSharedCheck_1888_ = !lean_is_exclusive(v___x_1869_);
if (v_isSharedCheck_1888_ == 0)
{
v___x_1872_ = v___x_1869_;
v_isShared_1873_ = v_isSharedCheck_1888_;
goto v_resetjp_1871_;
}
else
{
lean_inc(v_a_1870_);
lean_dec(v___x_1869_);
v___x_1872_ = lean_box(0);
v_isShared_1873_ = v_isSharedCheck_1888_;
goto v_resetjp_1871_;
}
v_resetjp_1871_:
{
if (lean_obj_tag(v_a_1870_) == 0)
{
lean_object* v___x_1874_; lean_object* v___x_1876_; 
v___x_1874_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1874_, 0, v_a_1870_);
if (v_isShared_1866_ == 0)
{
lean_ctor_set(v___x_1865_, 0, v___x_1874_);
v___x_1876_ = v___x_1865_;
goto v_reusejp_1875_;
}
else
{
lean_object* v_reuseFailAlloc_1880_; 
v_reuseFailAlloc_1880_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1880_, 0, v___x_1874_);
lean_ctor_set(v_reuseFailAlloc_1880_, 1, v_snd_1863_);
v___x_1876_ = v_reuseFailAlloc_1880_;
goto v_reusejp_1875_;
}
v_reusejp_1875_:
{
lean_object* v___x_1878_; 
if (v_isShared_1873_ == 0)
{
lean_ctor_set(v___x_1872_, 0, v___x_1876_);
v___x_1878_ = v___x_1872_;
goto v_reusejp_1877_;
}
else
{
lean_object* v_reuseFailAlloc_1879_; 
v_reuseFailAlloc_1879_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1879_, 0, v___x_1876_);
v___x_1878_ = v_reuseFailAlloc_1879_;
goto v_reusejp_1877_;
}
v_reusejp_1877_:
{
return v___x_1878_;
}
}
}
else
{
lean_object* v_a_1881_; lean_object* v___x_1883_; 
lean_del_object(v___x_1872_);
lean_dec(v_snd_1863_);
v_a_1881_ = lean_ctor_get(v_a_1870_, 0);
lean_inc(v_a_1881_);
lean_dec_ref_known(v_a_1870_, 1);
if (v_isShared_1866_ == 0)
{
lean_ctor_set(v___x_1865_, 1, v_a_1881_);
lean_ctor_set(v___x_1865_, 0, v___x_1867_);
v___x_1883_ = v___x_1865_;
goto v_reusejp_1882_;
}
else
{
lean_object* v_reuseFailAlloc_1887_; 
v_reuseFailAlloc_1887_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1887_, 0, v___x_1867_);
lean_ctor_set(v_reuseFailAlloc_1887_, 1, v_a_1881_);
v___x_1883_ = v_reuseFailAlloc_1887_;
goto v_reusejp_1882_;
}
v_reusejp_1882_:
{
size_t v___x_1884_; size_t v___x_1885_; 
v___x_1884_ = ((size_t)1ULL);
v___x_1885_ = lean_usize_add(v_i_1856_, v___x_1884_);
v_i_1856_ = v___x_1885_;
v_b_1857_ = v___x_1883_;
goto _start;
}
}
}
}
else
{
lean_object* v_a_1889_; lean_object* v___x_1891_; uint8_t v_isShared_1892_; uint8_t v_isSharedCheck_1896_; 
lean_del_object(v___x_1865_);
lean_dec(v_snd_1863_);
v_a_1889_ = lean_ctor_get(v___x_1869_, 0);
v_isSharedCheck_1896_ = !lean_is_exclusive(v___x_1869_);
if (v_isSharedCheck_1896_ == 0)
{
v___x_1891_ = v___x_1869_;
v_isShared_1892_ = v_isSharedCheck_1896_;
goto v_resetjp_1890_;
}
else
{
lean_inc(v_a_1889_);
lean_dec(v___x_1869_);
v___x_1891_ = lean_box(0);
v_isShared_1892_ = v_isSharedCheck_1896_;
goto v_resetjp_1890_;
}
v_resetjp_1890_:
{
lean_object* v___x_1894_; 
if (v_isShared_1892_ == 0)
{
v___x_1894_ = v___x_1891_;
goto v_reusejp_1893_;
}
else
{
lean_object* v_reuseFailAlloc_1895_; 
v_reuseFailAlloc_1895_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1895_, 0, v_a_1889_);
v___x_1894_ = v_reuseFailAlloc_1895_;
goto v_reusejp_1893_;
}
v_reusejp_1893_:
{
return v___x_1894_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__41___boxed(lean_object* v_init_1899_, lean_object* v_as_1900_, lean_object* v_sz_1901_, lean_object* v_i_1902_, lean_object* v_b_1903_, lean_object* v___y_1904_, lean_object* v___y_1905_, lean_object* v___y_1906_){
_start:
{
size_t v_sz_boxed_1907_; size_t v_i_boxed_1908_; lean_object* v_res_1909_; 
v_sz_boxed_1907_ = lean_unbox_usize(v_sz_1901_);
lean_dec(v_sz_1901_);
v_i_boxed_1908_ = lean_unbox_usize(v_i_1902_);
lean_dec(v_i_1902_);
v_res_1909_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__41(v_init_1899_, v_as_1900_, v_sz_boxed_1907_, v_i_boxed_1908_, v_b_1903_, v___y_1904_, v___y_1905_);
lean_dec(v___y_1905_);
lean_dec_ref(v___y_1904_);
lean_dec_ref(v_as_1900_);
return v_res_1909_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31___boxed(lean_object* v_init_1910_, lean_object* v_n_1911_, lean_object* v_b_1912_, lean_object* v___y_1913_, lean_object* v___y_1914_, lean_object* v___y_1915_){
_start:
{
lean_object* v_res_1916_; 
v_res_1916_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31(v_init_1910_, v_n_1911_, v_b_1912_, v___y_1913_, v___y_1914_);
lean_dec(v___y_1914_);
lean_dec_ref(v___y_1913_);
lean_dec_ref(v_n_1911_);
return v_res_1916_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00main_spec__13(lean_object* v_t_1917_, lean_object* v_init_1918_, lean_object* v___y_1919_, lean_object* v___y_1920_){
_start:
{
lean_object* v_root_1922_; lean_object* v_tail_1923_; lean_object* v___x_1924_; 
v_root_1922_ = lean_ctor_get(v_t_1917_, 0);
v_tail_1923_ = lean_ctor_get(v_t_1917_, 1);
v___x_1924_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31(v_init_1918_, v_root_1922_, v_init_1918_, v___y_1919_, v___y_1920_);
if (lean_ptr_tag(v___x_1924_) == 0)
{
lean_object* v_a_1925_; lean_object* v___x_1927_; uint8_t v_isShared_1928_; uint8_t v_isSharedCheck_1961_; 
v_a_1925_ = lean_ctor_get(v___x_1924_, 0);
v_isSharedCheck_1961_ = !lean_is_exclusive(v___x_1924_);
if (v_isSharedCheck_1961_ == 0)
{
v___x_1927_ = v___x_1924_;
v_isShared_1928_ = v_isSharedCheck_1961_;
goto v_resetjp_1926_;
}
else
{
lean_inc(v_a_1925_);
lean_dec(v___x_1924_);
v___x_1927_ = lean_box(0);
v_isShared_1928_ = v_isSharedCheck_1961_;
goto v_resetjp_1926_;
}
v_resetjp_1926_:
{
if (lean_obj_tag(v_a_1925_) == 0)
{
lean_object* v_a_1929_; lean_object* v___x_1931_; 
v_a_1929_ = lean_ctor_get(v_a_1925_, 0);
lean_inc(v_a_1929_);
lean_dec_ref_known(v_a_1925_, 1);
if (v_isShared_1928_ == 0)
{
lean_ctor_set(v___x_1927_, 0, v_a_1929_);
v___x_1931_ = v___x_1927_;
goto v_reusejp_1930_;
}
else
{
lean_object* v_reuseFailAlloc_1932_; 
v_reuseFailAlloc_1932_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1932_, 0, v_a_1929_);
v___x_1931_ = v_reuseFailAlloc_1932_;
goto v_reusejp_1930_;
}
v_reusejp_1930_:
{
return v___x_1931_;
}
}
else
{
lean_object* v_a_1933_; lean_object* v___x_1934_; lean_object* v___x_1935_; size_t v_sz_1936_; size_t v___x_1937_; lean_object* v___x_1938_; 
lean_del_object(v___x_1927_);
v_a_1933_ = lean_ctor_get(v_a_1925_, 0);
lean_inc(v_a_1933_);
lean_dec_ref_known(v_a_1925_, 1);
v___x_1934_ = lean_box(0);
v___x_1935_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1935_, 0, v___x_1934_);
lean_ctor_set(v___x_1935_, 1, v_a_1933_);
v_sz_1936_ = lean_array_size(v_tail_1923_);
v___x_1937_ = ((size_t)0ULL);
v___x_1938_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32(v_tail_1923_, v_sz_1936_, v___x_1937_, v___x_1935_, v___y_1919_, v___y_1920_);
if (lean_ptr_tag(v___x_1938_) == 0)
{
lean_object* v_a_1939_; lean_object* v___x_1941_; uint8_t v_isShared_1942_; uint8_t v_isSharedCheck_1952_; 
v_a_1939_ = lean_ctor_get(v___x_1938_, 0);
v_isSharedCheck_1952_ = !lean_is_exclusive(v___x_1938_);
if (v_isSharedCheck_1952_ == 0)
{
v___x_1941_ = v___x_1938_;
v_isShared_1942_ = v_isSharedCheck_1952_;
goto v_resetjp_1940_;
}
else
{
lean_inc(v_a_1939_);
lean_dec(v___x_1938_);
v___x_1941_ = lean_box(0);
v_isShared_1942_ = v_isSharedCheck_1952_;
goto v_resetjp_1940_;
}
v_resetjp_1940_:
{
lean_object* v_fst_1943_; 
v_fst_1943_ = lean_ctor_get(v_a_1939_, 0);
if (!lean_is_scalar(v_fst_1943_))
{
lean_object* v_val_1948_; lean_object* v___x_1950_; 
lean_inc_ref(v_fst_1943_);
lean_dec(v_a_1939_);
v_val_1948_ = lean_ctor_get(v_fst_1943_, 0);
lean_inc(v_val_1948_);
lean_dec_ref_known(v_fst_1943_, 1);
if (v_isShared_1942_ == 0)
{
lean_ctor_set(v___x_1941_, 0, v_val_1948_);
v___x_1950_ = v___x_1941_;
goto v_reusejp_1949_;
}
else
{
lean_object* v_reuseFailAlloc_1951_; 
v_reuseFailAlloc_1951_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1951_, 0, v_val_1948_);
v___x_1950_ = v_reuseFailAlloc_1951_;
goto v_reusejp_1949_;
}
v_reusejp_1949_:
{
return v___x_1950_;
}
}
else
{
lean_object* v_snd_1944_; lean_object* v___x_1946_; 
v_snd_1944_ = lean_ctor_get(v_a_1939_, 1);
lean_inc(v_snd_1944_);
lean_dec(v_a_1939_);
if (v_isShared_1942_ == 0)
{
lean_ctor_set(v___x_1941_, 0, v_snd_1944_);
v___x_1946_ = v___x_1941_;
goto v_reusejp_1945_;
}
else
{
lean_object* v_reuseFailAlloc_1947_; 
v_reuseFailAlloc_1947_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1947_, 0, v_snd_1944_);
v___x_1946_ = v_reuseFailAlloc_1947_;
goto v_reusejp_1945_;
}
v_reusejp_1945_:
{
return v___x_1946_;
}
}
}
}
else
{
lean_object* v_a_1953_; lean_object* v___x_1955_; uint8_t v_isShared_1956_; uint8_t v_isSharedCheck_1960_; 
v_a_1953_ = lean_ctor_get(v___x_1938_, 0);
v_isSharedCheck_1960_ = !lean_is_exclusive(v___x_1938_);
if (v_isSharedCheck_1960_ == 0)
{
v___x_1955_ = v___x_1938_;
v_isShared_1956_ = v_isSharedCheck_1960_;
goto v_resetjp_1954_;
}
else
{
lean_inc(v_a_1953_);
lean_dec(v___x_1938_);
v___x_1955_ = lean_box(0);
v_isShared_1956_ = v_isSharedCheck_1960_;
goto v_resetjp_1954_;
}
v_resetjp_1954_:
{
lean_object* v___x_1958_; 
if (v_isShared_1956_ == 0)
{
v___x_1958_ = v___x_1955_;
goto v_reusejp_1957_;
}
else
{
lean_object* v_reuseFailAlloc_1959_; 
v_reuseFailAlloc_1959_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1959_, 0, v_a_1953_);
v___x_1958_ = v_reuseFailAlloc_1959_;
goto v_reusejp_1957_;
}
v_reusejp_1957_:
{
return v___x_1958_;
}
}
}
}
}
}
else
{
lean_object* v_a_1962_; lean_object* v___x_1964_; uint8_t v_isShared_1965_; uint8_t v_isSharedCheck_1969_; 
v_a_1962_ = lean_ctor_get(v___x_1924_, 0);
v_isSharedCheck_1969_ = !lean_is_exclusive(v___x_1924_);
if (v_isSharedCheck_1969_ == 0)
{
v___x_1964_ = v___x_1924_;
v_isShared_1965_ = v_isSharedCheck_1969_;
goto v_resetjp_1963_;
}
else
{
lean_inc(v_a_1962_);
lean_dec(v___x_1924_);
v___x_1964_ = lean_box(0);
v_isShared_1965_ = v_isSharedCheck_1969_;
goto v_resetjp_1963_;
}
v_resetjp_1963_:
{
lean_object* v___x_1967_; 
if (v_isShared_1965_ == 0)
{
v___x_1967_ = v___x_1964_;
goto v_reusejp_1966_;
}
else
{
lean_object* v_reuseFailAlloc_1968_; 
v_reuseFailAlloc_1968_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1968_, 0, v_a_1962_);
v___x_1967_ = v_reuseFailAlloc_1968_;
goto v_reusejp_1966_;
}
v_reusejp_1966_:
{
return v___x_1967_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00main_spec__13___boxed(lean_object* v_t_1970_, lean_object* v_init_1971_, lean_object* v___y_1972_, lean_object* v___y_1973_, lean_object* v___y_1974_){
_start:
{
lean_object* v_res_1975_; 
v_res_1975_ = l_Lean_PersistentArray_forIn___at___00main_spec__13(v_t_1970_, v_init_1971_, v___y_1972_, v___y_1973_);
lean_dec(v___y_1973_);
lean_dec_ref(v___y_1972_);
lean_dec_ref(v_t_1970_);
return v_res_1975_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__25___lam__0(uint8_t v_suppressElabErrors_1976_, uint8_t v___x_1977_, lean_object* v___x_1978_, lean_object* v_x_1979_){
_start:
{
if (lean_obj_tag(v_x_1979_) == 1)
{
lean_object* v_pre_1980_; 
v_pre_1980_ = lean_ctor_get(v_x_1979_, 0);
switch(lean_obj_tag(v_pre_1980_))
{
case 1:
{
lean_object* v_pre_1981_; 
v_pre_1981_ = lean_ctor_get(v_pre_1980_, 0);
switch(lean_obj_tag(v_pre_1981_))
{
case 0:
{
lean_object* v_str_1982_; lean_object* v_str_1983_; lean_object* v___x_1984_; uint8_t v___x_1985_; 
v_str_1982_ = lean_ctor_get(v_x_1979_, 1);
v_str_1983_ = lean_ctor_get(v_pre_1980_, 1);
v___x_1984_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0___closed__0));
v___x_1985_ = lean_string_dec_eq(v_str_1983_, v___x_1984_);
if (v___x_1985_ == 0)
{
lean_object* v___x_1986_; uint8_t v___x_1987_; 
v___x_1986_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0___closed__1));
v___x_1987_ = lean_string_dec_eq(v_str_1983_, v___x_1986_);
if (v___x_1987_ == 0)
{
return v___x_1987_;
}
else
{
lean_object* v___x_1988_; uint8_t v___x_1989_; 
v___x_1988_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0___closed__2));
v___x_1989_ = lean_string_dec_eq(v_str_1982_, v___x_1988_);
if (v___x_1989_ == 0)
{
return v___x_1989_;
}
else
{
return v_suppressElabErrors_1976_;
}
}
}
else
{
lean_object* v___x_1990_; uint8_t v___x_1991_; 
v___x_1990_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0___closed__3));
v___x_1991_ = lean_string_dec_eq(v_str_1982_, v___x_1990_);
if (v___x_1991_ == 0)
{
return v___x_1991_;
}
else
{
return v_suppressElabErrors_1976_;
}
}
}
case 1:
{
lean_object* v_pre_1992_; 
v_pre_1992_ = lean_ctor_get(v_pre_1981_, 0);
if (lean_obj_tag(v_pre_1992_) == 0)
{
lean_object* v_str_1993_; lean_object* v_str_1994_; lean_object* v_str_1995_; lean_object* v___x_1996_; uint8_t v___x_1997_; 
v_str_1993_ = lean_ctor_get(v_x_1979_, 1);
v_str_1994_ = lean_ctor_get(v_pre_1980_, 1);
v_str_1995_ = lean_ctor_get(v_pre_1981_, 1);
v___x_1996_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0___closed__4));
v___x_1997_ = lean_string_dec_eq(v_str_1995_, v___x_1996_);
if (v___x_1997_ == 0)
{
return v___x_1997_;
}
else
{
lean_object* v___x_1998_; uint8_t v___x_1999_; 
v___x_1998_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0___closed__5));
v___x_1999_ = lean_string_dec_eq(v_str_1994_, v___x_1998_);
if (v___x_1999_ == 0)
{
return v___x_1999_;
}
else
{
lean_object* v___x_2000_; uint8_t v___x_2001_; 
v___x_2000_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___lam__0___closed__6));
v___x_2001_ = lean_string_dec_eq(v_str_1993_, v___x_2000_);
if (v___x_2001_ == 0)
{
return v___x_2001_;
}
else
{
return v_suppressElabErrors_1976_;
}
}
}
}
else
{
return v___x_1977_;
}
}
default: 
{
return v___x_1977_;
}
}
}
case 0:
{
lean_object* v_str_2002_; uint8_t v___x_2003_; 
v_str_2002_ = lean_ctor_get(v_x_1979_, 1);
v___x_2003_ = lean_string_dec_eq(v_str_2002_, v___x_1978_);
if (v___x_2003_ == 0)
{
return v___x_2003_;
}
else
{
return v_suppressElabErrors_1976_;
}
}
default: 
{
return v___x_1977_;
}
}
}
else
{
return v___x_1977_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__25___lam__0___boxed(lean_object* v_suppressElabErrors_2004_, lean_object* v___x_2005_, lean_object* v___x_2006_, lean_object* v_x_2007_){
_start:
{
uint8_t v_suppressElabErrors_boxed_2008_; uint8_t v___x_36713__boxed_2009_; uint8_t v_res_2010_; lean_object* v_r_2011_; 
v_suppressElabErrors_boxed_2008_ = lean_unbox(v_suppressElabErrors_2004_);
v___x_36713__boxed_2009_ = lean_unbox(v___x_2005_);
v_res_2010_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__25___lam__0(v_suppressElabErrors_boxed_2008_, v___x_36713__boxed_2009_, v___x_2006_, v_x_2007_);
lean_dec(v_x_2007_);
lean_dec_ref(v___x_2006_);
v_r_2011_ = lean_box(v_res_2010_);
return v_r_2011_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__25(uint8_t v___x_2012_, lean_object* v_as_2013_, size_t v_sz_2014_, size_t v_i_2015_, lean_object* v_b_2016_, lean_object* v___y_2017_, lean_object* v___y_2018_){
_start:
{
lean_object* v_a_2021_; uint8_t v___x_2025_; 
v___x_2025_ = lean_usize_dec_lt(v_i_2015_, v_sz_2014_);
if (v___x_2025_ == 0)
{
lean_object* v___x_2026_; 
v___x_2026_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2026_, 0, v_b_2016_);
return v___x_2026_;
}
else
{
lean_object* v_a_2027_; lean_object* v_fst_2028_; lean_object* v_snd_2029_; lean_object* v___x_2031_; uint8_t v_isShared_2032_; uint8_t v_isSharedCheck_2108_; 
v_a_2027_ = lean_array_uget(v_as_2013_, v_i_2015_);
v_fst_2028_ = lean_ctor_get(v_a_2027_, 0);
v_snd_2029_ = lean_ctor_get(v_a_2027_, 1);
v_isSharedCheck_2108_ = !lean_is_exclusive(v_a_2027_);
if (v_isSharedCheck_2108_ == 0)
{
v___x_2031_ = v_a_2027_;
v_isShared_2032_ = v_isSharedCheck_2108_;
goto v_resetjp_2030_;
}
else
{
lean_inc(v_snd_2029_);
lean_inc(v_fst_2028_);
lean_dec(v_a_2027_);
v___x_2031_ = lean_box(0);
v_isShared_2032_ = v_isSharedCheck_2108_;
goto v_resetjp_2030_;
}
v_resetjp_2030_:
{
lean_object* v_fst_2033_; lean_object* v_snd_2034_; lean_object* v___x_2036_; uint8_t v_isShared_2037_; uint8_t v_isSharedCheck_2107_; 
v_fst_2033_ = lean_ctor_get(v_fst_2028_, 0);
v_snd_2034_ = lean_ctor_get(v_fst_2028_, 1);
v_isSharedCheck_2107_ = !lean_is_exclusive(v_fst_2028_);
if (v_isSharedCheck_2107_ == 0)
{
v___x_2036_ = v_fst_2028_;
v_isShared_2037_ = v_isSharedCheck_2107_;
goto v_resetjp_2035_;
}
else
{
lean_inc(v_snd_2034_);
lean_inc(v_fst_2033_);
lean_dec(v_fst_2028_);
v___x_2036_ = lean_box(0);
v_isShared_2037_ = v_isSharedCheck_2107_;
goto v_resetjp_2035_;
}
v_resetjp_2035_:
{
lean_object* v___x_2038_; lean_object* v___x_2039_; double v___x_2040_; lean_object* v___x_2041_; lean_object* v___x_2042_; lean_object* v_toCold_2043_; uint8_t v_suppressElabErrors_2044_; lean_object* v_fileName_2045_; lean_object* v_fileMap_2046_; lean_object* v___x_2047_; lean_object* v___x_2048_; lean_object* v___x_2049_; lean_object* v___x_2050_; lean_object* v___x_2051_; lean_object* v___x_2053_; 
v___x_2038_ = lean_box(0);
v___x_2039_ = lean_box(0);
v___x_2040_ = lean_float_of_bits(0ULL);
v___x_2041_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48___closed__0));
v___x_2042_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_2042_, 0, v___x_2038_);
lean_ctor_set(v___x_2042_, 1, v___x_2039_);
lean_ctor_set(v___x_2042_, 2, v___x_2041_);
lean_ctor_set_float(v___x_2042_, sizeof(void*)*3, v___x_2040_);
lean_ctor_set_float(v___x_2042_, sizeof(void*)*3 + 8, v___x_2040_);
lean_ctor_set_uint8(v___x_2042_, sizeof(void*)*3 + 16, v___x_2025_);
v_toCold_2043_ = lean_ctor_get(v___y_2017_, 0);
v_suppressElabErrors_2044_ = lean_ctor_get_uint8(v___y_2017_, sizeof(void*)*3 + 2);
v_fileName_2045_ = lean_ctor_get(v_toCold_2043_, 0);
v_fileMap_2046_ = lean_ctor_get(v_toCold_2043_, 1);
v___x_2047_ = lean_box(0);
v___x_2048_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__3_spec__4___closed__0));
v___x_2049_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__3_spec__4___closed__1));
v___x_2050_ = l_Lean_MessageData_nil;
v___x_2051_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_2051_, 0, v___x_2042_);
lean_ctor_set(v___x_2051_, 1, v___x_2050_);
lean_ctor_set(v___x_2051_, 2, v_snd_2029_);
if (v_isShared_2037_ == 0)
{
lean_ctor_set_tag(v___x_2036_, 9);
lean_ctor_set(v___x_2036_, 1, v___x_2051_);
lean_ctor_set(v___x_2036_, 0, v___x_2049_);
v___x_2053_ = v___x_2036_;
goto v_reusejp_2052_;
}
else
{
lean_object* v_reuseFailAlloc_2106_; 
v_reuseFailAlloc_2106_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2106_, 0, v___x_2049_);
lean_ctor_set(v_reuseFailAlloc_2106_, 1, v___x_2051_);
v___x_2053_ = v_reuseFailAlloc_2106_;
goto v_reusejp_2052_;
}
v_reusejp_2052_:
{
uint8_t v___x_2054_; lean_object* v___x_2055_; lean_object* v___y_2057_; lean_object* v___y_2058_; 
v___x_2054_ = 0;
lean_inc_ref(v_fileMap_2046_);
lean_inc_ref(v_fileName_2045_);
v___x_2055_ = l_Lean_Elab_mkMessageCore(v_fileName_2045_, v_fileMap_2046_, v___x_2053_, v___x_2054_, v_fst_2033_, v_snd_2034_);
lean_dec(v_snd_2034_);
lean_dec(v_fst_2033_);
if (v_suppressElabErrors_2044_ == 0)
{
v___y_2057_ = v___y_2017_;
v___y_2058_ = v___y_2018_;
goto v___jp_2056_;
}
else
{
lean_object* v_data_2101_; lean_object* v___x_2102_; lean_object* v___x_2103_; lean_object* v___f_2104_; uint8_t v___x_2105_; 
v_data_2101_ = lean_ctor_get(v___x_2055_, 4);
v___x_2102_ = lean_box(v_suppressElabErrors_2044_);
v___x_2103_ = lean_box(v___x_2012_);
v___f_2104_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__25___lam__0___boxed), 4, 3);
lean_closure_set(v___f_2104_, 0, v___x_2102_);
lean_closure_set(v___f_2104_, 1, v___x_2103_);
lean_closure_set(v___f_2104_, 2, v___x_2048_);
lean_inc(v_data_2101_);
v___x_2105_ = l_Lean_MessageData_hasTag(v___f_2104_, v_data_2101_);
if (v___x_2105_ == 0)
{
lean_dec_ref(v___x_2055_);
lean_del_object(v___x_2031_);
v_a_2021_ = v___x_2047_;
goto v___jp_2020_;
}
else
{
v___y_2057_ = v___y_2017_;
v___y_2058_ = v___y_2018_;
goto v___jp_2056_;
}
}
v___jp_2056_:
{
lean_object* v_toCold_2059_; lean_object* v_fileName_2060_; lean_object* v_pos_2061_; lean_object* v_endPos_2062_; uint8_t v_keepFullRange_2063_; uint8_t v_severity_2064_; uint8_t v_isSilent_2065_; lean_object* v_caption_2066_; lean_object* v_data_2067_; lean_object* v___x_2069_; uint8_t v_isShared_2070_; uint8_t v_isSharedCheck_2100_; 
v_toCold_2059_ = lean_ctor_get(v___y_2057_, 0);
v_fileName_2060_ = lean_ctor_get(v___x_2055_, 0);
v_pos_2061_ = lean_ctor_get(v___x_2055_, 1);
v_endPos_2062_ = lean_ctor_get(v___x_2055_, 2);
v_keepFullRange_2063_ = lean_ctor_get_uint8(v___x_2055_, sizeof(void*)*5);
v_severity_2064_ = lean_ctor_get_uint8(v___x_2055_, sizeof(void*)*5 + 1);
v_isSilent_2065_ = lean_ctor_get_uint8(v___x_2055_, sizeof(void*)*5 + 2);
v_caption_2066_ = lean_ctor_get(v___x_2055_, 3);
v_data_2067_ = lean_ctor_get(v___x_2055_, 4);
v_isSharedCheck_2100_ = !lean_is_exclusive(v___x_2055_);
if (v_isSharedCheck_2100_ == 0)
{
v___x_2069_ = v___x_2055_;
v_isShared_2070_ = v_isSharedCheck_2100_;
goto v_resetjp_2068_;
}
else
{
lean_inc(v_data_2067_);
lean_inc(v_caption_2066_);
lean_inc(v_endPos_2062_);
lean_inc(v_pos_2061_);
lean_inc(v_fileName_2060_);
lean_dec(v___x_2055_);
v___x_2069_ = lean_box(0);
v_isShared_2070_ = v_isSharedCheck_2100_;
goto v_resetjp_2068_;
}
v_resetjp_2068_:
{
lean_object* v_currNamespace_2071_; lean_object* v_openDecls_2072_; lean_object* v___x_2074_; 
v_currNamespace_2071_ = lean_ctor_get(v_toCold_2059_, 4);
v_openDecls_2072_ = lean_ctor_get(v_toCold_2059_, 5);
lean_inc(v_openDecls_2072_);
lean_inc(v_currNamespace_2071_);
if (v_isShared_2032_ == 0)
{
lean_ctor_set(v___x_2031_, 1, v_openDecls_2072_);
lean_ctor_set(v___x_2031_, 0, v_currNamespace_2071_);
v___x_2074_ = v___x_2031_;
goto v_reusejp_2073_;
}
else
{
lean_object* v_reuseFailAlloc_2099_; 
v_reuseFailAlloc_2099_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2099_, 0, v_currNamespace_2071_);
lean_ctor_set(v_reuseFailAlloc_2099_, 1, v_openDecls_2072_);
v___x_2074_ = v_reuseFailAlloc_2099_;
goto v_reusejp_2073_;
}
v_reusejp_2073_:
{
lean_object* v___x_2075_; lean_object* v___x_2077_; 
v___x_2075_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2075_, 0, v___x_2074_);
lean_ctor_set(v___x_2075_, 1, v_data_2067_);
if (v_isShared_2070_ == 0)
{
lean_ctor_set(v___x_2069_, 4, v___x_2075_);
v___x_2077_ = v___x_2069_;
goto v_reusejp_2076_;
}
else
{
lean_object* v_reuseFailAlloc_2098_; 
v_reuseFailAlloc_2098_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v_reuseFailAlloc_2098_, 0, v_fileName_2060_);
lean_ctor_set(v_reuseFailAlloc_2098_, 1, v_pos_2061_);
lean_ctor_set(v_reuseFailAlloc_2098_, 2, v_endPos_2062_);
lean_ctor_set(v_reuseFailAlloc_2098_, 3, v_caption_2066_);
lean_ctor_set(v_reuseFailAlloc_2098_, 4, v___x_2075_);
lean_ctor_set_uint8(v_reuseFailAlloc_2098_, sizeof(void*)*5, v_keepFullRange_2063_);
lean_ctor_set_uint8(v_reuseFailAlloc_2098_, sizeof(void*)*5 + 1, v_severity_2064_);
lean_ctor_set_uint8(v_reuseFailAlloc_2098_, sizeof(void*)*5 + 2, v_isSilent_2065_);
v___x_2077_ = v_reuseFailAlloc_2098_;
goto v_reusejp_2076_;
}
v_reusejp_2076_:
{
lean_object* v___x_2078_; lean_object* v_env_2079_; lean_object* v_nextMacroScope_2080_; lean_object* v_ngen_2081_; lean_object* v_auxDeclNGen_2082_; lean_object* v_traceState_2083_; lean_object* v_cache_2084_; lean_object* v_recordedDeps_2085_; lean_object* v_messages_2086_; lean_object* v_infoState_2087_; lean_object* v_snapshotTasks_2088_; lean_object* v___x_2090_; uint8_t v_isShared_2091_; uint8_t v_isSharedCheck_2097_; 
v___x_2078_ = lean_st_ref_take(v___y_2058_);
v_env_2079_ = lean_ctor_get(v___x_2078_, 0);
v_nextMacroScope_2080_ = lean_ctor_get(v___x_2078_, 1);
v_ngen_2081_ = lean_ctor_get(v___x_2078_, 2);
v_auxDeclNGen_2082_ = lean_ctor_get(v___x_2078_, 3);
v_traceState_2083_ = lean_ctor_get(v___x_2078_, 4);
v_cache_2084_ = lean_ctor_get(v___x_2078_, 5);
v_recordedDeps_2085_ = lean_ctor_get(v___x_2078_, 6);
v_messages_2086_ = lean_ctor_get(v___x_2078_, 7);
v_infoState_2087_ = lean_ctor_get(v___x_2078_, 8);
v_snapshotTasks_2088_ = lean_ctor_get(v___x_2078_, 9);
v_isSharedCheck_2097_ = !lean_is_exclusive(v___x_2078_);
if (v_isSharedCheck_2097_ == 0)
{
v___x_2090_ = v___x_2078_;
v_isShared_2091_ = v_isSharedCheck_2097_;
goto v_resetjp_2089_;
}
else
{
lean_inc(v_snapshotTasks_2088_);
lean_inc(v_infoState_2087_);
lean_inc(v_messages_2086_);
lean_inc(v_recordedDeps_2085_);
lean_inc(v_cache_2084_);
lean_inc(v_traceState_2083_);
lean_inc(v_auxDeclNGen_2082_);
lean_inc(v_ngen_2081_);
lean_inc(v_nextMacroScope_2080_);
lean_inc(v_env_2079_);
lean_dec(v___x_2078_);
v___x_2090_ = lean_box(0);
v_isShared_2091_ = v_isSharedCheck_2097_;
goto v_resetjp_2089_;
}
v_resetjp_2089_:
{
lean_object* v___x_2092_; lean_object* v___x_2094_; 
v___x_2092_ = l_Lean_MessageLog_add(v___x_2077_, v_messages_2086_);
if (v_isShared_2091_ == 0)
{
lean_ctor_set(v___x_2090_, 7, v___x_2092_);
v___x_2094_ = v___x_2090_;
goto v_reusejp_2093_;
}
else
{
lean_object* v_reuseFailAlloc_2096_; 
v_reuseFailAlloc_2096_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2096_, 0, v_env_2079_);
lean_ctor_set(v_reuseFailAlloc_2096_, 1, v_nextMacroScope_2080_);
lean_ctor_set(v_reuseFailAlloc_2096_, 2, v_ngen_2081_);
lean_ctor_set(v_reuseFailAlloc_2096_, 3, v_auxDeclNGen_2082_);
lean_ctor_set(v_reuseFailAlloc_2096_, 4, v_traceState_2083_);
lean_ctor_set(v_reuseFailAlloc_2096_, 5, v_cache_2084_);
lean_ctor_set(v_reuseFailAlloc_2096_, 6, v_recordedDeps_2085_);
lean_ctor_set(v_reuseFailAlloc_2096_, 7, v___x_2092_);
lean_ctor_set(v_reuseFailAlloc_2096_, 8, v_infoState_2087_);
lean_ctor_set(v_reuseFailAlloc_2096_, 9, v_snapshotTasks_2088_);
v___x_2094_ = v_reuseFailAlloc_2096_;
goto v_reusejp_2093_;
}
v_reusejp_2093_:
{
lean_object* v___x_2095_; 
v___x_2095_ = lean_st_ref_put(v___y_2058_, v___x_2094_);
v_a_2021_ = v___x_2047_;
goto v___jp_2020_;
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
v___jp_2020_:
{
size_t v___x_2022_; size_t v___x_2023_; 
v___x_2022_ = ((size_t)1ULL);
v___x_2023_ = lean_usize_add(v_i_2015_, v___x_2022_);
v_i_2015_ = v___x_2023_;
v_b_2016_ = v_a_2021_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__25___boxed(lean_object* v___x_2109_, lean_object* v_as_2110_, lean_object* v_sz_2111_, lean_object* v_i_2112_, lean_object* v_b_2113_, lean_object* v___y_2114_, lean_object* v___y_2115_, lean_object* v___y_2116_){
_start:
{
uint8_t v___x_36774__boxed_2117_; size_t v_sz_boxed_2118_; size_t v_i_boxed_2119_; lean_object* v_res_2120_; 
v___x_36774__boxed_2117_ = lean_unbox(v___x_2109_);
v_sz_boxed_2118_ = lean_unbox_usize(v_sz_2111_);
lean_dec(v_sz_2111_);
v_i_boxed_2119_ = lean_unbox_usize(v_i_2112_);
lean_dec(v_i_2112_);
v_res_2120_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__25(v___x_36774__boxed_2117_, v_as_2110_, v_sz_boxed_2118_, v_i_boxed_2119_, v_b_2113_, v___y_2114_, v___y_2115_);
lean_dec(v___y_2115_);
lean_dec_ref(v___y_2114_);
lean_dec_ref(v_as_2110_);
return v_res_2120_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22_spec__26___redArg(lean_object* v_a_2121_, lean_object* v_fallback_2122_, lean_object* v_x_2123_){
_start:
{
if (!lean_is_scalar(v_x_2123_))
{
lean_object* v_key_2124_; lean_object* v_value_2125_; lean_object* v_tail_2126_; lean_object* v_fst_2127_; lean_object* v_snd_2128_; lean_object* v_fst_2129_; lean_object* v_snd_2130_; uint8_t v_decide_2131_; 
v_key_2124_ = lean_ctor_get(v_x_2123_, 0);
v_value_2125_ = lean_ctor_get(v_x_2123_, 1);
v_tail_2126_ = lean_ctor_get(v_x_2123_, 2);
v_fst_2127_ = lean_ctor_get(v_key_2124_, 0);
v_snd_2128_ = lean_ctor_get(v_key_2124_, 1);
v_fst_2129_ = lean_ctor_get(v_a_2121_, 0);
v_snd_2130_ = lean_ctor_get(v_a_2121_, 1);
v_decide_2131_ = lean_nat_dec_eq(v_fst_2127_, v_fst_2129_);
if (v_decide_2131_ == 0)
{
v_x_2123_ = v_tail_2126_;
goto _start;
}
else
{
uint8_t v_decide_2133_; 
v_decide_2133_ = lean_nat_dec_eq(v_snd_2128_, v_snd_2130_);
if (v_decide_2133_ == 0)
{
v_x_2123_ = v_tail_2126_;
goto _start;
}
else
{
lean_inc(v_value_2125_);
return v_value_2125_;
}
}
}
else
{
lean_inc(v_fallback_2122_);
return v_fallback_2122_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22_spec__26___redArg___boxed(lean_object* v_a_2135_, lean_object* v_fallback_2136_, lean_object* v_x_2137_){
_start:
{
lean_object* v_res_2138_; 
v_res_2138_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22_spec__26___redArg(v_a_2135_, v_fallback_2136_, v_x_2137_);
lean_dec(v_x_2137_);
lean_dec(v_fallback_2136_);
lean_dec_ref(v_a_2135_);
return v_res_2138_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22___redArg(lean_object* v_m_2139_, lean_object* v_a_2140_, lean_object* v_fallback_2141_){
_start:
{
lean_object* v_buckets_2142_; lean_object* v_fst_2143_; lean_object* v_snd_2144_; lean_object* v___x_2145_; uint64_t v___x_2146_; uint64_t v___x_2147_; uint64_t v___x_2148_; uint64_t v___x_2149_; uint64_t v___x_2150_; uint64_t v_fold_2151_; uint64_t v___x_2152_; uint64_t v___x_2153_; uint64_t v___x_2154_; size_t v___x_2155_; size_t v___x_2156_; size_t v___x_2157_; size_t v___x_2158_; size_t v___x_2159_; lean_object* v___x_2160_; lean_object* v___x_2161_; 
v_buckets_2142_ = lean_ctor_get(v_m_2139_, 1);
v_fst_2143_ = lean_ctor_get(v_a_2140_, 0);
v_snd_2144_ = lean_ctor_get(v_a_2140_, 1);
v___x_2145_ = lean_array_get_size(v_buckets_2142_);
v___x_2146_ = l_String_instHashableRaw_hash(v_fst_2143_);
v___x_2147_ = l_String_instHashableRaw_hash(v_snd_2144_);
v___x_2148_ = lean_uint64_mix_hash(v___x_2146_, v___x_2147_);
v___x_2149_ = 32ULL;
v___x_2150_ = lean_uint64_shift_right(v___x_2148_, v___x_2149_);
v_fold_2151_ = lean_uint64_xor(v___x_2148_, v___x_2150_);
v___x_2152_ = 16ULL;
v___x_2153_ = lean_uint64_shift_right(v_fold_2151_, v___x_2152_);
v___x_2154_ = lean_uint64_xor(v_fold_2151_, v___x_2153_);
v___x_2155_ = lean_uint64_to_usize(v___x_2154_);
v___x_2156_ = lean_usize_of_nat(v___x_2145_);
v___x_2157_ = ((size_t)1ULL);
v___x_2158_ = lean_usize_sub(v___x_2156_, v___x_2157_);
v___x_2159_ = lean_usize_land(v___x_2155_, v___x_2158_);
v___x_2160_ = lean_array_uget_borrowed(v_buckets_2142_, v___x_2159_);
v___x_2161_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22_spec__26___redArg(v_a_2140_, v_fallback_2141_, v___x_2160_);
return v___x_2161_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22___redArg___boxed(lean_object* v_m_2162_, lean_object* v_a_2163_, lean_object* v_fallback_2164_){
_start:
{
lean_object* v_res_2165_; 
v_res_2165_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22___redArg(v_m_2162_, v_a_2163_, v_fallback_2164_);
lean_dec(v_fallback_2164_);
lean_dec_ref(v_a_2163_);
lean_dec_ref(v_m_2162_);
return v_res_2165_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__28___redArg(lean_object* v_a_2166_, lean_object* v_x_2167_){
_start:
{
if (!lean_is_scalar(v_x_2167_))
{
lean_object* v_key_2169_; lean_object* v_tail_2170_; lean_object* v_fst_2171_; lean_object* v_snd_2172_; lean_object* v_fst_2173_; lean_object* v_snd_2174_; uint8_t v_decide_2175_; 
v_key_2169_ = lean_ctor_get(v_x_2167_, 0);
v_tail_2170_ = lean_ctor_get(v_x_2167_, 2);
v_fst_2171_ = lean_ctor_get(v_key_2169_, 0);
v_snd_2172_ = lean_ctor_get(v_key_2169_, 1);
v_fst_2173_ = lean_ctor_get(v_a_2166_, 0);
v_snd_2174_ = lean_ctor_get(v_a_2166_, 1);
v_decide_2175_ = lean_nat_dec_eq(v_fst_2171_, v_fst_2173_);
if (v_decide_2175_ == 0)
{
v_x_2167_ = v_tail_2170_;
goto _start;
}
else
{
uint8_t v_decide_2177_; 
v_decide_2177_ = lean_nat_dec_eq(v_snd_2172_, v_snd_2174_);
if (v_decide_2177_ == 0)
{
v_x_2167_ = v_tail_2170_;
goto _start;
}
else
{
return v_decide_2177_;
}
}
}
else
{
uint8_t v___x_2168_; 
v___x_2168_ = 0;
return v___x_2168_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__28___redArg___boxed(lean_object* v_a_2179_, lean_object* v_x_2180_){
_start:
{
uint8_t v_res_2181_; lean_object* v_r_2182_; 
v_res_2181_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__28___redArg(v_a_2179_, v_x_2180_);
lean_dec(v_x_2180_);
lean_dec_ref(v_a_2179_);
v_r_2182_ = lean_box(v_res_2181_);
return v_r_2182_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29_spec__41_spec__51___redArg(lean_object* v_x_2183_, lean_object* v_x_2184_){
_start:
{
if (!lean_is_scalar(v_x_2184_))
{
lean_object* v_key_2185_; lean_object* v_value_2186_; lean_object* v_tail_2187_; lean_object* v___x_2189_; uint8_t v_isShared_2190_; uint8_t v_isSharedCheck_2214_; 
v_key_2185_ = lean_ctor_get(v_x_2184_, 0);
v_value_2186_ = lean_ctor_get(v_x_2184_, 1);
v_tail_2187_ = lean_ctor_get(v_x_2184_, 2);
v_isSharedCheck_2214_ = !lean_is_exclusive(v_x_2184_);
if (v_isSharedCheck_2214_ == 0)
{
v___x_2189_ = v_x_2184_;
v_isShared_2190_ = v_isSharedCheck_2214_;
goto v_resetjp_2188_;
}
else
{
lean_inc(v_tail_2187_);
lean_inc(v_value_2186_);
lean_inc(v_key_2185_);
lean_dec(v_x_2184_);
v___x_2189_ = lean_box(0);
v_isShared_2190_ = v_isSharedCheck_2214_;
goto v_resetjp_2188_;
}
v_resetjp_2188_:
{
lean_object* v_fst_2191_; lean_object* v_snd_2192_; lean_object* v___x_2193_; uint64_t v___x_2194_; uint64_t v___x_2195_; uint64_t v___x_2196_; uint64_t v___x_2197_; uint64_t v___x_2198_; uint64_t v_fold_2199_; uint64_t v___x_2200_; uint64_t v___x_2201_; uint64_t v___x_2202_; size_t v___x_2203_; size_t v___x_2204_; size_t v___x_2205_; size_t v___x_2206_; size_t v___x_2207_; lean_object* v___x_2208_; lean_object* v___x_2210_; 
v_fst_2191_ = lean_ctor_get(v_key_2185_, 0);
v_snd_2192_ = lean_ctor_get(v_key_2185_, 1);
v___x_2193_ = lean_array_get_size(v_x_2183_);
v___x_2194_ = l_String_instHashableRaw_hash(v_fst_2191_);
v___x_2195_ = l_String_instHashableRaw_hash(v_snd_2192_);
v___x_2196_ = lean_uint64_mix_hash(v___x_2194_, v___x_2195_);
v___x_2197_ = 32ULL;
v___x_2198_ = lean_uint64_shift_right(v___x_2196_, v___x_2197_);
v_fold_2199_ = lean_uint64_xor(v___x_2196_, v___x_2198_);
v___x_2200_ = 16ULL;
v___x_2201_ = lean_uint64_shift_right(v_fold_2199_, v___x_2200_);
v___x_2202_ = lean_uint64_xor(v_fold_2199_, v___x_2201_);
v___x_2203_ = lean_uint64_to_usize(v___x_2202_);
v___x_2204_ = lean_usize_of_nat(v___x_2193_);
v___x_2205_ = ((size_t)1ULL);
v___x_2206_ = lean_usize_sub(v___x_2204_, v___x_2205_);
v___x_2207_ = lean_usize_land(v___x_2203_, v___x_2206_);
v___x_2208_ = lean_array_uget_borrowed(v_x_2183_, v___x_2207_);
lean_inc(v___x_2208_);
if (v_isShared_2190_ == 0)
{
lean_ctor_set(v___x_2189_, 2, v___x_2208_);
v___x_2210_ = v___x_2189_;
goto v_reusejp_2209_;
}
else
{
lean_object* v_reuseFailAlloc_2213_; 
v_reuseFailAlloc_2213_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2213_, 0, v_key_2185_);
lean_ctor_set(v_reuseFailAlloc_2213_, 1, v_value_2186_);
lean_ctor_set(v_reuseFailAlloc_2213_, 2, v___x_2208_);
v___x_2210_ = v_reuseFailAlloc_2213_;
goto v_reusejp_2209_;
}
v_reusejp_2209_:
{
lean_object* v___x_2211_; 
v___x_2211_ = lean_array_uset(v_x_2183_, v___x_2207_, v___x_2210_);
v_x_2183_ = v___x_2211_;
v_x_2184_ = v_tail_2187_;
goto _start;
}
}
}
else
{
return v_x_2183_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29_spec__41___redArg(lean_object* v_i_2215_, lean_object* v_source_2216_, lean_object* v_target_2217_){
_start:
{
lean_object* v___x_2218_; uint8_t v___x_2219_; 
v___x_2218_ = lean_array_get_size(v_source_2216_);
v___x_2219_ = lean_nat_dec_lt(v_i_2215_, v___x_2218_);
if (v___x_2219_ == 0)
{
lean_dec_ref(v_source_2216_);
lean_dec(v_i_2215_);
return v_target_2217_;
}
else
{
lean_object* v_xs_2220_; lean_object* v_es_2221_; lean_object* v___x_2222_; lean_object* v_source_2223_; lean_object* v_target_2224_; lean_object* v___x_2225_; lean_object* v___x_2226_; 
v_xs_2220_ = lean_ensure_exclusive_array(v_source_2216_);
v_es_2221_ = lean_array_fget_borrowed(v_xs_2220_, v_i_2215_);
v___x_2222_ = lean_box(0);
v_source_2223_ = lean_array_fset_exclusive_no_dec(v_xs_2220_, v_i_2215_, v___x_2222_);
v_target_2224_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29_spec__41_spec__51___redArg(v_target_2217_, v_es_2221_);
v___x_2225_ = lean_unsigned_to_nat(1u);
v___x_2226_ = lean_nat_add(v_i_2215_, v___x_2225_);
lean_dec(v_i_2215_);
v_i_2215_ = v___x_2226_;
v_source_2216_ = v_source_2223_;
v_target_2217_ = v_target_2224_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29___redArg(lean_object* v_data_2228_){
_start:
{
lean_object* v___x_2229_; lean_object* v___x_2230_; lean_object* v_nbuckets_2231_; lean_object* v___x_2232_; lean_object* v___x_2233_; lean_object* v___x_2234_; lean_object* v___x_2235_; lean_object* v___x_2236_; 
v___x_2229_ = lean_array_get_size(v_data_2228_);
v___x_2230_ = lean_unsigned_to_nat(2u);
v_nbuckets_2231_ = lean_nat_mul(v___x_2229_, v___x_2230_);
v___x_2232_ = lean_unsigned_to_nat(0u);
v___x_2233_ = lean_box(0);
v___x_2234_ = lean_mk_array(v_nbuckets_2231_, v___x_2233_);
v___x_2235_ = lean_array_propagate_mark(v_data_2228_, v___x_2234_);
v___x_2236_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29_spec__41___redArg(v___x_2232_, v_data_2228_, v___x_2235_);
return v___x_2236_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__30___redArg(lean_object* v_a_2237_, lean_object* v_b_2238_, lean_object* v_x_2239_){
_start:
{
if (!lean_is_scalar(v_x_2239_))
{
lean_object* v_key_2240_; lean_object* v_value_2241_; lean_object* v_tail_2242_; lean_object* v___x_2244_; uint8_t v_isShared_2245_; uint8_t v_isSharedCheck_2258_; 
v_key_2240_ = lean_ctor_get(v_x_2239_, 0);
v_value_2241_ = lean_ctor_get(v_x_2239_, 1);
v_tail_2242_ = lean_ctor_get(v_x_2239_, 2);
v_isSharedCheck_2258_ = !lean_is_exclusive(v_x_2239_);
if (v_isSharedCheck_2258_ == 0)
{
v___x_2244_ = v_x_2239_;
v_isShared_2245_ = v_isSharedCheck_2258_;
goto v_resetjp_2243_;
}
else
{
lean_inc(v_tail_2242_);
lean_inc(v_value_2241_);
lean_inc(v_key_2240_);
lean_dec(v_x_2239_);
v___x_2244_ = lean_box(0);
v_isShared_2245_ = v_isSharedCheck_2258_;
goto v_resetjp_2243_;
}
v_resetjp_2243_:
{
lean_object* v_fst_2251_; lean_object* v_snd_2252_; lean_object* v_fst_2253_; lean_object* v_snd_2254_; uint8_t v_decide_2255_; 
v_fst_2251_ = lean_ctor_get(v_key_2240_, 0);
v_snd_2252_ = lean_ctor_get(v_key_2240_, 1);
v_fst_2253_ = lean_ctor_get(v_a_2237_, 0);
v_snd_2254_ = lean_ctor_get(v_a_2237_, 1);
v_decide_2255_ = lean_nat_dec_eq(v_fst_2251_, v_fst_2253_);
if (v_decide_2255_ == 0)
{
goto v___jp_2246_;
}
else
{
uint8_t v_decide_2256_; 
v_decide_2256_ = lean_nat_dec_eq(v_snd_2252_, v_snd_2254_);
if (v_decide_2256_ == 0)
{
goto v___jp_2246_;
}
else
{
lean_object* v___x_2257_; 
lean_del_object(v___x_2244_);
lean_dec(v_value_2241_);
lean_dec(v_key_2240_);
v___x_2257_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2257_, 0, v_a_2237_);
lean_ctor_set(v___x_2257_, 1, v_b_2238_);
lean_ctor_set(v___x_2257_, 2, v_tail_2242_);
return v___x_2257_;
}
}
v___jp_2246_:
{
lean_object* v___x_2247_; lean_object* v___x_2249_; 
v___x_2247_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__30___redArg(v_a_2237_, v_b_2238_, v_tail_2242_);
if (v_isShared_2245_ == 0)
{
lean_ctor_set(v___x_2244_, 2, v___x_2247_);
v___x_2249_ = v___x_2244_;
goto v_reusejp_2248_;
}
else
{
lean_object* v_reuseFailAlloc_2250_; 
v_reuseFailAlloc_2250_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2250_, 0, v_key_2240_);
lean_ctor_set(v_reuseFailAlloc_2250_, 1, v_value_2241_);
lean_ctor_set(v_reuseFailAlloc_2250_, 2, v___x_2247_);
v___x_2249_ = v_reuseFailAlloc_2250_;
goto v_reusejp_2248_;
}
v_reusejp_2248_:
{
return v___x_2249_;
}
}
}
}
else
{
lean_dec(v_b_2238_);
lean_dec_ref(v_a_2237_);
return v_x_2239_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23___redArg(lean_object* v_m_2259_, lean_object* v_a_2260_, lean_object* v_b_2261_){
_start:
{
lean_object* v_size_2262_; lean_object* v_buckets_2263_; lean_object* v___x_2265_; uint8_t v_isShared_2266_; uint8_t v_isSharedCheck_2310_; 
v_size_2262_ = lean_ctor_get(v_m_2259_, 0);
v_buckets_2263_ = lean_ctor_get(v_m_2259_, 1);
v_isSharedCheck_2310_ = !lean_is_exclusive(v_m_2259_);
if (v_isSharedCheck_2310_ == 0)
{
v___x_2265_ = v_m_2259_;
v_isShared_2266_ = v_isSharedCheck_2310_;
goto v_resetjp_2264_;
}
else
{
lean_inc(v_buckets_2263_);
lean_inc(v_size_2262_);
lean_dec(v_m_2259_);
v___x_2265_ = lean_box(0);
v_isShared_2266_ = v_isSharedCheck_2310_;
goto v_resetjp_2264_;
}
v_resetjp_2264_:
{
lean_object* v_fst_2267_; lean_object* v_snd_2268_; lean_object* v___x_2269_; uint64_t v___x_2270_; uint64_t v___x_2271_; uint64_t v___x_2272_; uint64_t v___x_2273_; uint64_t v___x_2274_; uint64_t v_fold_2275_; uint64_t v___x_2276_; uint64_t v___x_2277_; uint64_t v___x_2278_; size_t v___x_2279_; size_t v___x_2280_; size_t v___x_2281_; size_t v___x_2282_; size_t v___x_2283_; lean_object* v_bkt_2284_; uint8_t v___x_2285_; 
v_fst_2267_ = lean_ctor_get(v_a_2260_, 0);
v_snd_2268_ = lean_ctor_get(v_a_2260_, 1);
v___x_2269_ = lean_array_get_size(v_buckets_2263_);
v___x_2270_ = l_String_instHashableRaw_hash(v_fst_2267_);
v___x_2271_ = l_String_instHashableRaw_hash(v_snd_2268_);
v___x_2272_ = lean_uint64_mix_hash(v___x_2270_, v___x_2271_);
v___x_2273_ = 32ULL;
v___x_2274_ = lean_uint64_shift_right(v___x_2272_, v___x_2273_);
v_fold_2275_ = lean_uint64_xor(v___x_2272_, v___x_2274_);
v___x_2276_ = 16ULL;
v___x_2277_ = lean_uint64_shift_right(v_fold_2275_, v___x_2276_);
v___x_2278_ = lean_uint64_xor(v_fold_2275_, v___x_2277_);
v___x_2279_ = lean_uint64_to_usize(v___x_2278_);
v___x_2280_ = lean_usize_of_nat(v___x_2269_);
v___x_2281_ = ((size_t)1ULL);
v___x_2282_ = lean_usize_sub(v___x_2280_, v___x_2281_);
v___x_2283_ = lean_usize_land(v___x_2279_, v___x_2282_);
v_bkt_2284_ = lean_array_uget_borrowed(v_buckets_2263_, v___x_2283_);
v___x_2285_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__28___redArg(v_a_2260_, v_bkt_2284_);
if (v___x_2285_ == 0)
{
lean_object* v___x_2286_; lean_object* v_size_x27_2287_; lean_object* v___x_2288_; lean_object* v_buckets_x27_2289_; lean_object* v___x_2290_; lean_object* v___x_2291_; lean_object* v___x_2292_; lean_object* v___x_2293_; lean_object* v___x_2294_; uint8_t v___x_2295_; 
v___x_2286_ = lean_unsigned_to_nat(1u);
v_size_x27_2287_ = lean_nat_add(v_size_2262_, v___x_2286_);
lean_dec(v_size_2262_);
lean_inc(v_bkt_2284_);
v___x_2288_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2288_, 0, v_a_2260_);
lean_ctor_set(v___x_2288_, 1, v_b_2261_);
lean_ctor_set(v___x_2288_, 2, v_bkt_2284_);
v_buckets_x27_2289_ = lean_array_uset(v_buckets_2263_, v___x_2283_, v___x_2288_);
v___x_2290_ = lean_unsigned_to_nat(4u);
v___x_2291_ = lean_nat_mul(v_size_x27_2287_, v___x_2290_);
v___x_2292_ = lean_unsigned_to_nat(3u);
v___x_2293_ = lean_nat_div(v___x_2291_, v___x_2292_);
lean_dec(v___x_2291_);
v___x_2294_ = lean_array_get_size(v_buckets_x27_2289_);
v___x_2295_ = lean_nat_dec_le(v___x_2293_, v___x_2294_);
lean_dec(v___x_2293_);
if (v___x_2295_ == 0)
{
lean_object* v_val_2296_; lean_object* v___x_2298_; 
v_val_2296_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29___redArg(v_buckets_x27_2289_);
if (v_isShared_2266_ == 0)
{
lean_ctor_set(v___x_2265_, 1, v_val_2296_);
lean_ctor_set(v___x_2265_, 0, v_size_x27_2287_);
v___x_2298_ = v___x_2265_;
goto v_reusejp_2297_;
}
else
{
lean_object* v_reuseFailAlloc_2299_; 
v_reuseFailAlloc_2299_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2299_, 0, v_size_x27_2287_);
lean_ctor_set(v_reuseFailAlloc_2299_, 1, v_val_2296_);
v___x_2298_ = v_reuseFailAlloc_2299_;
goto v_reusejp_2297_;
}
v_reusejp_2297_:
{
return v___x_2298_;
}
}
else
{
lean_object* v___x_2301_; 
if (v_isShared_2266_ == 0)
{
lean_ctor_set(v___x_2265_, 1, v_buckets_x27_2289_);
lean_ctor_set(v___x_2265_, 0, v_size_x27_2287_);
v___x_2301_ = v___x_2265_;
goto v_reusejp_2300_;
}
else
{
lean_object* v_reuseFailAlloc_2302_; 
v_reuseFailAlloc_2302_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2302_, 0, v_size_x27_2287_);
lean_ctor_set(v_reuseFailAlloc_2302_, 1, v_buckets_x27_2289_);
v___x_2301_ = v_reuseFailAlloc_2302_;
goto v_reusejp_2300_;
}
v_reusejp_2300_:
{
return v___x_2301_;
}
}
}
else
{
lean_object* v___x_2303_; lean_object* v_buckets_x27_2304_; lean_object* v___x_2305_; lean_object* v___x_2306_; lean_object* v___x_2308_; 
lean_inc(v_bkt_2284_);
v___x_2303_ = lean_box(0);
v_buckets_x27_2304_ = lean_array_uset(v_buckets_2263_, v___x_2283_, v___x_2303_);
v___x_2305_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__30___redArg(v_a_2260_, v_b_2261_, v_bkt_2284_);
v___x_2306_ = lean_array_uset(v_buckets_x27_2304_, v___x_2283_, v___x_2305_);
if (v_isShared_2266_ == 0)
{
lean_ctor_set(v___x_2265_, 1, v___x_2306_);
v___x_2308_ = v___x_2265_;
goto v_reusejp_2307_;
}
else
{
lean_object* v_reuseFailAlloc_2309_; 
v_reuseFailAlloc_2309_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2309_, 0, v_size_2262_);
lean_ctor_set(v_reuseFailAlloc_2309_, 1, v___x_2306_);
v___x_2308_ = v_reuseFailAlloc_2309_;
goto v_reusejp_2307_;
}
v_reusejp_2307_:
{
return v___x_2308_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56___redArg(uint8_t v___x_2313_, lean_object* v_as_2314_, size_t v_sz_2315_, size_t v_i_2316_, lean_object* v_b_2317_, lean_object* v___y_2318_){
_start:
{
uint8_t v___x_2320_; 
v___x_2320_ = lean_usize_dec_lt(v_i_2316_, v_sz_2315_);
if (v___x_2320_ == 0)
{
lean_object* v___x_2321_; 
v___x_2321_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2321_, 0, v_b_2317_);
return v___x_2321_;
}
else
{
lean_object* v_snd_2322_; lean_object* v___x_2324_; uint8_t v_isShared_2325_; uint8_t v_isSharedCheck_2359_; 
v_snd_2322_ = lean_ctor_get(v_b_2317_, 1);
v_isSharedCheck_2359_ = !lean_is_exclusive(v_b_2317_);
if (v_isSharedCheck_2359_ == 0)
{
lean_object* v_unused_2360_; 
v_unused_2360_ = lean_ctor_get(v_b_2317_, 0);
lean_dec(v_unused_2360_);
v___x_2324_ = v_b_2317_;
v_isShared_2325_ = v_isSharedCheck_2359_;
goto v_resetjp_2323_;
}
else
{
lean_inc(v_snd_2322_);
lean_dec(v_b_2317_);
v___x_2324_ = lean_box(0);
v_isShared_2325_ = v_isSharedCheck_2359_;
goto v_resetjp_2323_;
}
v_resetjp_2323_:
{
lean_object* v_ref_2326_; lean_object* v_a_2327_; lean_object* v_ref_2328_; lean_object* v_msg_2329_; lean_object* v___x_2331_; uint8_t v_isShared_2332_; uint8_t v_isSharedCheck_2358_; 
v_ref_2326_ = lean_ctor_get(v___y_2318_, 2);
v_a_2327_ = lean_array_uget(v_as_2314_, v_i_2316_);
v_ref_2328_ = lean_ctor_get(v_a_2327_, 0);
v_msg_2329_ = lean_ctor_get(v_a_2327_, 1);
v_isSharedCheck_2358_ = !lean_is_exclusive(v_a_2327_);
if (v_isSharedCheck_2358_ == 0)
{
v___x_2331_ = v_a_2327_;
v_isShared_2332_ = v_isSharedCheck_2358_;
goto v_resetjp_2330_;
}
else
{
lean_inc(v_msg_2329_);
lean_inc(v_ref_2328_);
lean_dec(v_a_2327_);
v___x_2331_ = lean_box(0);
v_isShared_2332_ = v_isSharedCheck_2358_;
goto v_resetjp_2330_;
}
v_resetjp_2330_:
{
lean_object* v___x_2333_; lean_object* v___y_2335_; lean_object* v___y_2336_; lean_object* v_ref_2350_; lean_object* v___y_2352_; lean_object* v___x_2355_; 
v___x_2333_ = lean_box(0);
v_ref_2350_ = l_Lean_replaceRef(v_ref_2328_, v_ref_2326_);
lean_dec(v_ref_2328_);
v___x_2355_ = l_Lean_Syntax_getPos_x3f(v_ref_2350_, v___x_2313_);
if (!lean_is_scalar(v___x_2355_))
{
lean_object* v_val_2357_; 
v_val_2357_ = lean_ctor_get(v___x_2355_, 0);
lean_inc(v_val_2357_);
lean_dec_ref_known(v___x_2355_, 1);
v___y_2352_ = v_val_2357_;
goto v___jp_2351_;
}
else
{
lean_object* v___x_2356_; 
v___x_2356_ = lean_unsigned_to_nat(0u);
v___y_2352_ = v___x_2356_;
goto v___jp_2351_;
}
v___jp_2334_:
{
lean_object* v___x_2338_; 
if (v_isShared_2325_ == 0)
{
lean_ctor_set(v___x_2324_, 1, v___y_2336_);
lean_ctor_set(v___x_2324_, 0, v___y_2335_);
v___x_2338_ = v___x_2324_;
goto v_reusejp_2337_;
}
else
{
lean_object* v_reuseFailAlloc_2349_; 
v_reuseFailAlloc_2349_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2349_, 0, v___y_2335_);
lean_ctor_set(v_reuseFailAlloc_2349_, 1, v___y_2336_);
v___x_2338_ = v_reuseFailAlloc_2349_;
goto v_reusejp_2337_;
}
v_reusejp_2337_:
{
lean_object* v___x_2339_; lean_object* v___x_2340_; lean_object* v___x_2341_; lean_object* v_pos2traces_2342_; lean_object* v___x_2344_; 
v___x_2339_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56___redArg___closed__0));
v___x_2340_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22___redArg(v_snd_2322_, v___x_2338_, v___x_2339_);
v___x_2341_ = lean_array_push(v___x_2340_, v_msg_2329_);
v_pos2traces_2342_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23___redArg(v_snd_2322_, v___x_2338_, v___x_2341_);
if (v_isShared_2332_ == 0)
{
lean_ctor_set(v___x_2331_, 1, v_pos2traces_2342_);
lean_ctor_set(v___x_2331_, 0, v___x_2333_);
v___x_2344_ = v___x_2331_;
goto v_reusejp_2343_;
}
else
{
lean_object* v_reuseFailAlloc_2348_; 
v_reuseFailAlloc_2348_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2348_, 0, v___x_2333_);
lean_ctor_set(v_reuseFailAlloc_2348_, 1, v_pos2traces_2342_);
v___x_2344_ = v_reuseFailAlloc_2348_;
goto v_reusejp_2343_;
}
v_reusejp_2343_:
{
size_t v___x_2345_; size_t v___x_2346_; 
v___x_2345_ = ((size_t)1ULL);
v___x_2346_ = lean_usize_add(v_i_2316_, v___x_2345_);
v_i_2316_ = v___x_2346_;
v_b_2317_ = v___x_2344_;
goto _start;
}
}
}
v___jp_2351_:
{
lean_object* v___x_2353_; 
v___x_2353_ = l_Lean_Syntax_getTailPos_x3f(v_ref_2350_, v___x_2313_);
lean_dec(v_ref_2350_);
if (!lean_is_scalar(v___x_2353_))
{
lean_object* v_val_2354_; 
v_val_2354_ = lean_ctor_get(v___x_2353_, 0);
lean_inc(v_val_2354_);
lean_dec_ref_known(v___x_2353_, 1);
v___y_2335_ = v___y_2352_;
v___y_2336_ = v_val_2354_;
goto v___jp_2334_;
}
else
{
lean_inc(v___y_2352_);
v___y_2335_ = v___y_2352_;
v___y_2336_ = v___y_2352_;
goto v___jp_2334_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56___redArg___boxed(lean_object* v___x_2361_, lean_object* v_as_2362_, lean_object* v_sz_2363_, lean_object* v_i_2364_, lean_object* v_b_2365_, lean_object* v___y_2366_, lean_object* v___y_2367_){
_start:
{
uint8_t v___x_37220__boxed_2368_; size_t v_sz_boxed_2369_; size_t v_i_boxed_2370_; lean_object* v_res_2371_; 
v___x_37220__boxed_2368_ = lean_unbox(v___x_2361_);
v_sz_boxed_2369_ = lean_unbox_usize(v_sz_2363_);
lean_dec(v_sz_2363_);
v_i_boxed_2370_ = lean_unbox_usize(v_i_2364_);
lean_dec(v_i_2364_);
v_res_2371_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56___redArg(v___x_37220__boxed_2368_, v_as_2362_, v_sz_boxed_2369_, v_i_boxed_2370_, v_b_2365_, v___y_2366_);
lean_dec_ref(v___y_2366_);
lean_dec_ref(v_as_2362_);
return v_res_2371_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46(uint8_t v___x_2372_, lean_object* v_as_2373_, size_t v_sz_2374_, size_t v_i_2375_, lean_object* v_b_2376_, lean_object* v___y_2377_, lean_object* v___y_2378_){
_start:
{
uint8_t v___x_2380_; 
v___x_2380_ = lean_usize_dec_lt(v_i_2375_, v_sz_2374_);
if (v___x_2380_ == 0)
{
lean_object* v___x_2381_; 
v___x_2381_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2381_, 0, v_b_2376_);
return v___x_2381_;
}
else
{
lean_object* v_snd_2382_; lean_object* v___x_2384_; uint8_t v_isShared_2385_; uint8_t v_isSharedCheck_2419_; 
v_snd_2382_ = lean_ctor_get(v_b_2376_, 1);
v_isSharedCheck_2419_ = !lean_is_exclusive(v_b_2376_);
if (v_isSharedCheck_2419_ == 0)
{
lean_object* v_unused_2420_; 
v_unused_2420_ = lean_ctor_get(v_b_2376_, 0);
lean_dec(v_unused_2420_);
v___x_2384_ = v_b_2376_;
v_isShared_2385_ = v_isSharedCheck_2419_;
goto v_resetjp_2383_;
}
else
{
lean_inc(v_snd_2382_);
lean_dec(v_b_2376_);
v___x_2384_ = lean_box(0);
v_isShared_2385_ = v_isSharedCheck_2419_;
goto v_resetjp_2383_;
}
v_resetjp_2383_:
{
lean_object* v_ref_2386_; lean_object* v_a_2387_; lean_object* v_ref_2388_; lean_object* v_msg_2389_; lean_object* v___x_2391_; uint8_t v_isShared_2392_; uint8_t v_isSharedCheck_2418_; 
v_ref_2386_ = lean_ctor_get(v___y_2377_, 2);
v_a_2387_ = lean_array_uget(v_as_2373_, v_i_2375_);
v_ref_2388_ = lean_ctor_get(v_a_2387_, 0);
v_msg_2389_ = lean_ctor_get(v_a_2387_, 1);
v_isSharedCheck_2418_ = !lean_is_exclusive(v_a_2387_);
if (v_isSharedCheck_2418_ == 0)
{
v___x_2391_ = v_a_2387_;
v_isShared_2392_ = v_isSharedCheck_2418_;
goto v_resetjp_2390_;
}
else
{
lean_inc(v_msg_2389_);
lean_inc(v_ref_2388_);
lean_dec(v_a_2387_);
v___x_2391_ = lean_box(0);
v_isShared_2392_ = v_isSharedCheck_2418_;
goto v_resetjp_2390_;
}
v_resetjp_2390_:
{
lean_object* v___x_2393_; lean_object* v___y_2395_; lean_object* v___y_2396_; lean_object* v_ref_2410_; lean_object* v___y_2412_; lean_object* v___x_2415_; 
v___x_2393_ = lean_box(0);
v_ref_2410_ = l_Lean_replaceRef(v_ref_2388_, v_ref_2386_);
lean_dec(v_ref_2388_);
v___x_2415_ = l_Lean_Syntax_getPos_x3f(v_ref_2410_, v___x_2372_);
if (!lean_is_scalar(v___x_2415_))
{
lean_object* v_val_2417_; 
v_val_2417_ = lean_ctor_get(v___x_2415_, 0);
lean_inc(v_val_2417_);
lean_dec_ref_known(v___x_2415_, 1);
v___y_2412_ = v_val_2417_;
goto v___jp_2411_;
}
else
{
lean_object* v___x_2416_; 
v___x_2416_ = lean_unsigned_to_nat(0u);
v___y_2412_ = v___x_2416_;
goto v___jp_2411_;
}
v___jp_2394_:
{
lean_object* v___x_2398_; 
if (v_isShared_2385_ == 0)
{
lean_ctor_set(v___x_2384_, 1, v___y_2396_);
lean_ctor_set(v___x_2384_, 0, v___y_2395_);
v___x_2398_ = v___x_2384_;
goto v_reusejp_2397_;
}
else
{
lean_object* v_reuseFailAlloc_2409_; 
v_reuseFailAlloc_2409_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2409_, 0, v___y_2395_);
lean_ctor_set(v_reuseFailAlloc_2409_, 1, v___y_2396_);
v___x_2398_ = v_reuseFailAlloc_2409_;
goto v_reusejp_2397_;
}
v_reusejp_2397_:
{
lean_object* v___x_2399_; lean_object* v___x_2400_; lean_object* v___x_2401_; lean_object* v_pos2traces_2402_; lean_object* v___x_2404_; 
v___x_2399_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56___redArg___closed__0));
v___x_2400_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22___redArg(v_snd_2382_, v___x_2398_, v___x_2399_);
v___x_2401_ = lean_array_push(v___x_2400_, v_msg_2389_);
v_pos2traces_2402_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23___redArg(v_snd_2382_, v___x_2398_, v___x_2401_);
if (v_isShared_2392_ == 0)
{
lean_ctor_set(v___x_2391_, 1, v_pos2traces_2402_);
lean_ctor_set(v___x_2391_, 0, v___x_2393_);
v___x_2404_ = v___x_2391_;
goto v_reusejp_2403_;
}
else
{
lean_object* v_reuseFailAlloc_2408_; 
v_reuseFailAlloc_2408_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2408_, 0, v___x_2393_);
lean_ctor_set(v_reuseFailAlloc_2408_, 1, v_pos2traces_2402_);
v___x_2404_ = v_reuseFailAlloc_2408_;
goto v_reusejp_2403_;
}
v_reusejp_2403_:
{
size_t v___x_2405_; size_t v___x_2406_; lean_object* v___x_2407_; 
v___x_2405_ = ((size_t)1ULL);
v___x_2406_ = lean_usize_add(v_i_2375_, v___x_2405_);
v___x_2407_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56___redArg(v___x_2372_, v_as_2373_, v_sz_2374_, v___x_2406_, v___x_2404_, v___y_2377_);
return v___x_2407_;
}
}
}
v___jp_2411_:
{
lean_object* v___x_2413_; 
v___x_2413_ = l_Lean_Syntax_getTailPos_x3f(v_ref_2410_, v___x_2372_);
lean_dec(v_ref_2410_);
if (!lean_is_scalar(v___x_2413_))
{
lean_object* v_val_2414_; 
v_val_2414_ = lean_ctor_get(v___x_2413_, 0);
lean_inc(v_val_2414_);
lean_dec_ref_known(v___x_2413_, 1);
v___y_2395_ = v___y_2412_;
v___y_2396_ = v_val_2414_;
goto v___jp_2394_;
}
else
{
lean_inc(v___y_2412_);
v___y_2395_ = v___y_2412_;
v___y_2396_ = v___y_2412_;
goto v___jp_2394_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46___boxed(lean_object* v___x_2421_, lean_object* v_as_2422_, lean_object* v_sz_2423_, lean_object* v_i_2424_, lean_object* v_b_2425_, lean_object* v___y_2426_, lean_object* v___y_2427_, lean_object* v___y_2428_){
_start:
{
uint8_t v___x_37301__boxed_2429_; size_t v_sz_boxed_2430_; size_t v_i_boxed_2431_; lean_object* v_res_2432_; 
v___x_37301__boxed_2429_ = lean_unbox(v___x_2421_);
v_sz_boxed_2430_ = lean_unbox_usize(v_sz_2423_);
lean_dec(v_sz_2423_);
v_i_boxed_2431_ = lean_unbox_usize(v_i_2424_);
lean_dec(v_i_2424_);
v_res_2432_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46(v___x_37301__boxed_2429_, v_as_2422_, v_sz_boxed_2430_, v_i_boxed_2431_, v_b_2425_, v___y_2426_, v___y_2427_);
lean_dec(v___y_2427_);
lean_dec_ref(v___y_2426_);
lean_dec_ref(v_as_2422_);
return v_res_2432_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32(lean_object* v_init_2433_, uint8_t v___x_2434_, lean_object* v_n_2435_, lean_object* v_b_2436_, lean_object* v___y_2437_, lean_object* v___y_2438_){
_start:
{
if (lean_ptr_tag(v_n_2435_) == 0)
{
lean_object* v_cs_2440_; lean_object* v___x_2441_; lean_object* v___x_2442_; size_t v_sz_2443_; size_t v___x_2444_; lean_object* v___x_2445_; 
v_cs_2440_ = lean_ctor_get(v_n_2435_, 0);
v___x_2441_ = lean_box(0);
v___x_2442_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2442_, 0, v___x_2441_);
lean_ctor_set(v___x_2442_, 1, v_b_2436_);
v_sz_2443_ = lean_array_size(v_cs_2440_);
v___x_2444_ = ((size_t)0ULL);
v___x_2445_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__45(v_init_2433_, v___x_2434_, v_cs_2440_, v_sz_2443_, v___x_2444_, v___x_2442_, v___y_2437_, v___y_2438_);
if (lean_ptr_tag(v___x_2445_) == 0)
{
lean_object* v_a_2446_; lean_object* v___x_2448_; uint8_t v_isShared_2449_; uint8_t v_isSharedCheck_2460_; 
v_a_2446_ = lean_ctor_get(v___x_2445_, 0);
v_isSharedCheck_2460_ = !lean_is_exclusive(v___x_2445_);
if (v_isSharedCheck_2460_ == 0)
{
v___x_2448_ = v___x_2445_;
v_isShared_2449_ = v_isSharedCheck_2460_;
goto v_resetjp_2447_;
}
else
{
lean_inc(v_a_2446_);
lean_dec(v___x_2445_);
v___x_2448_ = lean_box(0);
v_isShared_2449_ = v_isSharedCheck_2460_;
goto v_resetjp_2447_;
}
v_resetjp_2447_:
{
lean_object* v_fst_2450_; 
v_fst_2450_ = lean_ctor_get(v_a_2446_, 0);
if (!lean_is_scalar(v_fst_2450_))
{
lean_object* v_val_2456_; lean_object* v___x_2458_; 
lean_inc_ref(v_fst_2450_);
lean_dec(v_a_2446_);
v_val_2456_ = lean_ctor_get(v_fst_2450_, 0);
lean_inc(v_val_2456_);
lean_dec_ref_known(v_fst_2450_, 1);
if (v_isShared_2449_ == 0)
{
lean_ctor_set(v___x_2448_, 0, v_val_2456_);
v___x_2458_ = v___x_2448_;
goto v_reusejp_2457_;
}
else
{
lean_object* v_reuseFailAlloc_2459_; 
v_reuseFailAlloc_2459_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2459_, 0, v_val_2456_);
v___x_2458_ = v_reuseFailAlloc_2459_;
goto v_reusejp_2457_;
}
v_reusejp_2457_:
{
return v___x_2458_;
}
}
else
{
lean_object* v_snd_2451_; lean_object* v___x_2452_; lean_object* v___x_2454_; 
v_snd_2451_ = lean_ctor_get(v_a_2446_, 1);
lean_inc(v_snd_2451_);
lean_dec(v_a_2446_);
v___x_2452_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2452_, 0, v_snd_2451_);
if (v_isShared_2449_ == 0)
{
lean_ctor_set(v___x_2448_, 0, v___x_2452_);
v___x_2454_ = v___x_2448_;
goto v_reusejp_2453_;
}
else
{
lean_object* v_reuseFailAlloc_2455_; 
v_reuseFailAlloc_2455_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2455_, 0, v___x_2452_);
v___x_2454_ = v_reuseFailAlloc_2455_;
goto v_reusejp_2453_;
}
v_reusejp_2453_:
{
return v___x_2454_;
}
}
}
}
else
{
lean_object* v_a_2461_; lean_object* v___x_2463_; uint8_t v_isShared_2464_; uint8_t v_isSharedCheck_2468_; 
v_a_2461_ = lean_ctor_get(v___x_2445_, 0);
v_isSharedCheck_2468_ = !lean_is_exclusive(v___x_2445_);
if (v_isSharedCheck_2468_ == 0)
{
v___x_2463_ = v___x_2445_;
v_isShared_2464_ = v_isSharedCheck_2468_;
goto v_resetjp_2462_;
}
else
{
lean_inc(v_a_2461_);
lean_dec(v___x_2445_);
v___x_2463_ = lean_box(0);
v_isShared_2464_ = v_isSharedCheck_2468_;
goto v_resetjp_2462_;
}
v_resetjp_2462_:
{
lean_object* v___x_2466_; 
if (v_isShared_2464_ == 0)
{
v___x_2466_ = v___x_2463_;
goto v_reusejp_2465_;
}
else
{
lean_object* v_reuseFailAlloc_2467_; 
v_reuseFailAlloc_2467_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2467_, 0, v_a_2461_);
v___x_2466_ = v_reuseFailAlloc_2467_;
goto v_reusejp_2465_;
}
v_reusejp_2465_:
{
return v___x_2466_;
}
}
}
}
else
{
lean_object* v_vs_2469_; lean_object* v___x_2470_; lean_object* v___x_2471_; size_t v_sz_2472_; size_t v___x_2473_; lean_object* v___x_2474_; 
v_vs_2469_ = lean_ctor_get(v_n_2435_, 0);
v___x_2470_ = lean_box(0);
v___x_2471_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2471_, 0, v___x_2470_);
lean_ctor_set(v___x_2471_, 1, v_b_2436_);
v_sz_2472_ = lean_array_size(v_vs_2469_);
v___x_2473_ = ((size_t)0ULL);
v___x_2474_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46(v___x_2434_, v_vs_2469_, v_sz_2472_, v___x_2473_, v___x_2471_, v___y_2437_, v___y_2438_);
if (lean_ptr_tag(v___x_2474_) == 0)
{
lean_object* v_a_2475_; lean_object* v___x_2477_; uint8_t v_isShared_2478_; uint8_t v_isSharedCheck_2489_; 
v_a_2475_ = lean_ctor_get(v___x_2474_, 0);
v_isSharedCheck_2489_ = !lean_is_exclusive(v___x_2474_);
if (v_isSharedCheck_2489_ == 0)
{
v___x_2477_ = v___x_2474_;
v_isShared_2478_ = v_isSharedCheck_2489_;
goto v_resetjp_2476_;
}
else
{
lean_inc(v_a_2475_);
lean_dec(v___x_2474_);
v___x_2477_ = lean_box(0);
v_isShared_2478_ = v_isSharedCheck_2489_;
goto v_resetjp_2476_;
}
v_resetjp_2476_:
{
lean_object* v_fst_2479_; 
v_fst_2479_ = lean_ctor_get(v_a_2475_, 0);
if (!lean_is_scalar(v_fst_2479_))
{
lean_object* v_val_2485_; lean_object* v___x_2487_; 
lean_inc_ref(v_fst_2479_);
lean_dec(v_a_2475_);
v_val_2485_ = lean_ctor_get(v_fst_2479_, 0);
lean_inc(v_val_2485_);
lean_dec_ref_known(v_fst_2479_, 1);
if (v_isShared_2478_ == 0)
{
lean_ctor_set(v___x_2477_, 0, v_val_2485_);
v___x_2487_ = v___x_2477_;
goto v_reusejp_2486_;
}
else
{
lean_object* v_reuseFailAlloc_2488_; 
v_reuseFailAlloc_2488_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2488_, 0, v_val_2485_);
v___x_2487_ = v_reuseFailAlloc_2488_;
goto v_reusejp_2486_;
}
v_reusejp_2486_:
{
return v___x_2487_;
}
}
else
{
lean_object* v_snd_2480_; lean_object* v___x_2481_; lean_object* v___x_2483_; 
v_snd_2480_ = lean_ctor_get(v_a_2475_, 1);
lean_inc(v_snd_2480_);
lean_dec(v_a_2475_);
v___x_2481_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2481_, 0, v_snd_2480_);
if (v_isShared_2478_ == 0)
{
lean_ctor_set(v___x_2477_, 0, v___x_2481_);
v___x_2483_ = v___x_2477_;
goto v_reusejp_2482_;
}
else
{
lean_object* v_reuseFailAlloc_2484_; 
v_reuseFailAlloc_2484_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2484_, 0, v___x_2481_);
v___x_2483_ = v_reuseFailAlloc_2484_;
goto v_reusejp_2482_;
}
v_reusejp_2482_:
{
return v___x_2483_;
}
}
}
}
else
{
lean_object* v_a_2490_; lean_object* v___x_2492_; uint8_t v_isShared_2493_; uint8_t v_isSharedCheck_2497_; 
v_a_2490_ = lean_ctor_get(v___x_2474_, 0);
v_isSharedCheck_2497_ = !lean_is_exclusive(v___x_2474_);
if (v_isSharedCheck_2497_ == 0)
{
v___x_2492_ = v___x_2474_;
v_isShared_2493_ = v_isSharedCheck_2497_;
goto v_resetjp_2491_;
}
else
{
lean_inc(v_a_2490_);
lean_dec(v___x_2474_);
v___x_2492_ = lean_box(0);
v_isShared_2493_ = v_isSharedCheck_2497_;
goto v_resetjp_2491_;
}
v_resetjp_2491_:
{
lean_object* v___x_2495_; 
if (v_isShared_2493_ == 0)
{
v___x_2495_ = v___x_2492_;
goto v_reusejp_2494_;
}
else
{
lean_object* v_reuseFailAlloc_2496_; 
v_reuseFailAlloc_2496_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2496_, 0, v_a_2490_);
v___x_2495_ = v_reuseFailAlloc_2496_;
goto v_reusejp_2494_;
}
v_reusejp_2494_:
{
return v___x_2495_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__45(lean_object* v_init_2498_, uint8_t v___x_2499_, lean_object* v_as_2500_, size_t v_sz_2501_, size_t v_i_2502_, lean_object* v_b_2503_, lean_object* v___y_2504_, lean_object* v___y_2505_){
_start:
{
uint8_t v___x_2507_; 
v___x_2507_ = lean_usize_dec_lt(v_i_2502_, v_sz_2501_);
if (v___x_2507_ == 0)
{
lean_object* v___x_2508_; 
v___x_2508_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2508_, 0, v_b_2503_);
return v___x_2508_;
}
else
{
lean_object* v_snd_2509_; lean_object* v___x_2511_; uint8_t v_isShared_2512_; uint8_t v_isSharedCheck_2543_; 
v_snd_2509_ = lean_ctor_get(v_b_2503_, 1);
v_isSharedCheck_2543_ = !lean_is_exclusive(v_b_2503_);
if (v_isSharedCheck_2543_ == 0)
{
lean_object* v_unused_2544_; 
v_unused_2544_ = lean_ctor_get(v_b_2503_, 0);
lean_dec(v_unused_2544_);
v___x_2511_ = v_b_2503_;
v_isShared_2512_ = v_isSharedCheck_2543_;
goto v_resetjp_2510_;
}
else
{
lean_inc(v_snd_2509_);
lean_dec(v_b_2503_);
v___x_2511_ = lean_box(0);
v_isShared_2512_ = v_isSharedCheck_2543_;
goto v_resetjp_2510_;
}
v_resetjp_2510_:
{
lean_object* v___x_2513_; lean_object* v_a_2514_; lean_object* v___x_2515_; 
v___x_2513_ = lean_box(0);
v_a_2514_ = lean_array_uget_borrowed(v_as_2500_, v_i_2502_);
lean_inc(v_snd_2509_);
v___x_2515_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32(v_init_2498_, v___x_2499_, v_a_2514_, v_snd_2509_, v___y_2504_, v___y_2505_);
if (lean_ptr_tag(v___x_2515_) == 0)
{
lean_object* v_a_2516_; lean_object* v___x_2518_; uint8_t v_isShared_2519_; uint8_t v_isSharedCheck_2534_; 
v_a_2516_ = lean_ctor_get(v___x_2515_, 0);
v_isSharedCheck_2534_ = !lean_is_exclusive(v___x_2515_);
if (v_isSharedCheck_2534_ == 0)
{
v___x_2518_ = v___x_2515_;
v_isShared_2519_ = v_isSharedCheck_2534_;
goto v_resetjp_2517_;
}
else
{
lean_inc(v_a_2516_);
lean_dec(v___x_2515_);
v___x_2518_ = lean_box(0);
v_isShared_2519_ = v_isSharedCheck_2534_;
goto v_resetjp_2517_;
}
v_resetjp_2517_:
{
if (lean_obj_tag(v_a_2516_) == 0)
{
lean_object* v___x_2520_; lean_object* v___x_2522_; 
v___x_2520_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2520_, 0, v_a_2516_);
if (v_isShared_2512_ == 0)
{
lean_ctor_set(v___x_2511_, 0, v___x_2520_);
v___x_2522_ = v___x_2511_;
goto v_reusejp_2521_;
}
else
{
lean_object* v_reuseFailAlloc_2526_; 
v_reuseFailAlloc_2526_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2526_, 0, v___x_2520_);
lean_ctor_set(v_reuseFailAlloc_2526_, 1, v_snd_2509_);
v___x_2522_ = v_reuseFailAlloc_2526_;
goto v_reusejp_2521_;
}
v_reusejp_2521_:
{
lean_object* v___x_2524_; 
if (v_isShared_2519_ == 0)
{
lean_ctor_set(v___x_2518_, 0, v___x_2522_);
v___x_2524_ = v___x_2518_;
goto v_reusejp_2523_;
}
else
{
lean_object* v_reuseFailAlloc_2525_; 
v_reuseFailAlloc_2525_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2525_, 0, v___x_2522_);
v___x_2524_ = v_reuseFailAlloc_2525_;
goto v_reusejp_2523_;
}
v_reusejp_2523_:
{
return v___x_2524_;
}
}
}
else
{
lean_object* v_a_2527_; lean_object* v___x_2529_; 
lean_del_object(v___x_2518_);
lean_dec(v_snd_2509_);
v_a_2527_ = lean_ctor_get(v_a_2516_, 0);
lean_inc(v_a_2527_);
lean_dec_ref_known(v_a_2516_, 1);
if (v_isShared_2512_ == 0)
{
lean_ctor_set(v___x_2511_, 1, v_a_2527_);
lean_ctor_set(v___x_2511_, 0, v___x_2513_);
v___x_2529_ = v___x_2511_;
goto v_reusejp_2528_;
}
else
{
lean_object* v_reuseFailAlloc_2533_; 
v_reuseFailAlloc_2533_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2533_, 0, v___x_2513_);
lean_ctor_set(v_reuseFailAlloc_2533_, 1, v_a_2527_);
v___x_2529_ = v_reuseFailAlloc_2533_;
goto v_reusejp_2528_;
}
v_reusejp_2528_:
{
size_t v___x_2530_; size_t v___x_2531_; 
v___x_2530_ = ((size_t)1ULL);
v___x_2531_ = lean_usize_add(v_i_2502_, v___x_2530_);
v_i_2502_ = v___x_2531_;
v_b_2503_ = v___x_2529_;
goto _start;
}
}
}
}
else
{
lean_object* v_a_2535_; lean_object* v___x_2537_; uint8_t v_isShared_2538_; uint8_t v_isSharedCheck_2542_; 
lean_del_object(v___x_2511_);
lean_dec(v_snd_2509_);
v_a_2535_ = lean_ctor_get(v___x_2515_, 0);
v_isSharedCheck_2542_ = !lean_is_exclusive(v___x_2515_);
if (v_isSharedCheck_2542_ == 0)
{
v___x_2537_ = v___x_2515_;
v_isShared_2538_ = v_isSharedCheck_2542_;
goto v_resetjp_2536_;
}
else
{
lean_inc(v_a_2535_);
lean_dec(v___x_2515_);
v___x_2537_ = lean_box(0);
v_isShared_2538_ = v_isSharedCheck_2542_;
goto v_resetjp_2536_;
}
v_resetjp_2536_:
{
lean_object* v___x_2540_; 
if (v_isShared_2538_ == 0)
{
v___x_2540_ = v___x_2537_;
goto v_reusejp_2539_;
}
else
{
lean_object* v_reuseFailAlloc_2541_; 
v_reuseFailAlloc_2541_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2541_, 0, v_a_2535_);
v___x_2540_ = v_reuseFailAlloc_2541_;
goto v_reusejp_2539_;
}
v_reusejp_2539_:
{
return v___x_2540_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__45___boxed(lean_object* v_init_2545_, lean_object* v___x_2546_, lean_object* v_as_2547_, lean_object* v_sz_2548_, lean_object* v_i_2549_, lean_object* v_b_2550_, lean_object* v___y_2551_, lean_object* v___y_2552_, lean_object* v___y_2553_){
_start:
{
uint8_t v___x_37382__boxed_2554_; size_t v_sz_boxed_2555_; size_t v_i_boxed_2556_; lean_object* v_res_2557_; 
v___x_37382__boxed_2554_ = lean_unbox(v___x_2546_);
v_sz_boxed_2555_ = lean_unbox_usize(v_sz_2548_);
lean_dec(v_sz_2548_);
v_i_boxed_2556_ = lean_unbox_usize(v_i_2549_);
lean_dec(v_i_2549_);
v_res_2557_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__45(v_init_2545_, v___x_37382__boxed_2554_, v_as_2547_, v_sz_boxed_2555_, v_i_boxed_2556_, v_b_2550_, v___y_2551_, v___y_2552_);
lean_dec(v___y_2552_);
lean_dec_ref(v___y_2551_);
lean_dec_ref(v_as_2547_);
lean_dec_ref(v_init_2545_);
return v_res_2557_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32___boxed(lean_object* v_init_2558_, lean_object* v___x_2559_, lean_object* v_n_2560_, lean_object* v_b_2561_, lean_object* v___y_2562_, lean_object* v___y_2563_, lean_object* v___y_2564_){
_start:
{
uint8_t v___x_37402__boxed_2565_; lean_object* v_res_2566_; 
v___x_37402__boxed_2565_ = lean_unbox(v___x_2559_);
v_res_2566_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32(v_init_2558_, v___x_37402__boxed_2565_, v_n_2560_, v_b_2561_, v___y_2562_, v___y_2563_);
lean_dec(v___y_2563_);
lean_dec_ref(v___y_2562_);
lean_dec_ref(v_n_2560_);
lean_dec_ref(v_init_2558_);
return v_res_2566_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33_spec__48___redArg(uint8_t v___x_2567_, lean_object* v_as_2568_, size_t v_sz_2569_, size_t v_i_2570_, lean_object* v_b_2571_, lean_object* v___y_2572_){
_start:
{
uint8_t v___x_2574_; 
v___x_2574_ = lean_usize_dec_lt(v_i_2570_, v_sz_2569_);
if (v___x_2574_ == 0)
{
lean_object* v___x_2575_; 
v___x_2575_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2575_, 0, v_b_2571_);
return v___x_2575_;
}
else
{
lean_object* v_snd_2576_; lean_object* v___x_2578_; uint8_t v_isShared_2579_; uint8_t v_isSharedCheck_2613_; 
v_snd_2576_ = lean_ctor_get(v_b_2571_, 1);
v_isSharedCheck_2613_ = !lean_is_exclusive(v_b_2571_);
if (v_isSharedCheck_2613_ == 0)
{
lean_object* v_unused_2614_; 
v_unused_2614_ = lean_ctor_get(v_b_2571_, 0);
lean_dec(v_unused_2614_);
v___x_2578_ = v_b_2571_;
v_isShared_2579_ = v_isSharedCheck_2613_;
goto v_resetjp_2577_;
}
else
{
lean_inc(v_snd_2576_);
lean_dec(v_b_2571_);
v___x_2578_ = lean_box(0);
v_isShared_2579_ = v_isSharedCheck_2613_;
goto v_resetjp_2577_;
}
v_resetjp_2577_:
{
lean_object* v_ref_2580_; lean_object* v_a_2581_; lean_object* v_ref_2582_; lean_object* v_msg_2583_; lean_object* v___x_2585_; uint8_t v_isShared_2586_; uint8_t v_isSharedCheck_2612_; 
v_ref_2580_ = lean_ctor_get(v___y_2572_, 2);
v_a_2581_ = lean_array_uget(v_as_2568_, v_i_2570_);
v_ref_2582_ = lean_ctor_get(v_a_2581_, 0);
v_msg_2583_ = lean_ctor_get(v_a_2581_, 1);
v_isSharedCheck_2612_ = !lean_is_exclusive(v_a_2581_);
if (v_isSharedCheck_2612_ == 0)
{
v___x_2585_ = v_a_2581_;
v_isShared_2586_ = v_isSharedCheck_2612_;
goto v_resetjp_2584_;
}
else
{
lean_inc(v_msg_2583_);
lean_inc(v_ref_2582_);
lean_dec(v_a_2581_);
v___x_2585_ = lean_box(0);
v_isShared_2586_ = v_isSharedCheck_2612_;
goto v_resetjp_2584_;
}
v_resetjp_2584_:
{
lean_object* v___x_2587_; lean_object* v___y_2589_; lean_object* v___y_2590_; lean_object* v_ref_2604_; lean_object* v___y_2606_; lean_object* v___x_2609_; 
v___x_2587_ = lean_box(0);
v_ref_2604_ = l_Lean_replaceRef(v_ref_2582_, v_ref_2580_);
lean_dec(v_ref_2582_);
v___x_2609_ = l_Lean_Syntax_getPos_x3f(v_ref_2604_, v___x_2567_);
if (!lean_is_scalar(v___x_2609_))
{
lean_object* v_val_2611_; 
v_val_2611_ = lean_ctor_get(v___x_2609_, 0);
lean_inc(v_val_2611_);
lean_dec_ref_known(v___x_2609_, 1);
v___y_2606_ = v_val_2611_;
goto v___jp_2605_;
}
else
{
lean_object* v___x_2610_; 
v___x_2610_ = lean_unsigned_to_nat(0u);
v___y_2606_ = v___x_2610_;
goto v___jp_2605_;
}
v___jp_2588_:
{
lean_object* v___x_2592_; 
if (v_isShared_2579_ == 0)
{
lean_ctor_set(v___x_2578_, 1, v___y_2590_);
lean_ctor_set(v___x_2578_, 0, v___y_2589_);
v___x_2592_ = v___x_2578_;
goto v_reusejp_2591_;
}
else
{
lean_object* v_reuseFailAlloc_2603_; 
v_reuseFailAlloc_2603_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2603_, 0, v___y_2589_);
lean_ctor_set(v_reuseFailAlloc_2603_, 1, v___y_2590_);
v___x_2592_ = v_reuseFailAlloc_2603_;
goto v_reusejp_2591_;
}
v_reusejp_2591_:
{
lean_object* v___x_2593_; lean_object* v___x_2594_; lean_object* v___x_2595_; lean_object* v_pos2traces_2596_; lean_object* v___x_2598_; 
v___x_2593_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56___redArg___closed__0));
v___x_2594_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22___redArg(v_snd_2576_, v___x_2592_, v___x_2593_);
v___x_2595_ = lean_array_push(v___x_2594_, v_msg_2583_);
v_pos2traces_2596_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23___redArg(v_snd_2576_, v___x_2592_, v___x_2595_);
if (v_isShared_2586_ == 0)
{
lean_ctor_set(v___x_2585_, 1, v_pos2traces_2596_);
lean_ctor_set(v___x_2585_, 0, v___x_2587_);
v___x_2598_ = v___x_2585_;
goto v_reusejp_2597_;
}
else
{
lean_object* v_reuseFailAlloc_2602_; 
v_reuseFailAlloc_2602_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2602_, 0, v___x_2587_);
lean_ctor_set(v_reuseFailAlloc_2602_, 1, v_pos2traces_2596_);
v___x_2598_ = v_reuseFailAlloc_2602_;
goto v_reusejp_2597_;
}
v_reusejp_2597_:
{
size_t v___x_2599_; size_t v___x_2600_; 
v___x_2599_ = ((size_t)1ULL);
v___x_2600_ = lean_usize_add(v_i_2570_, v___x_2599_);
v_i_2570_ = v___x_2600_;
v_b_2571_ = v___x_2598_;
goto _start;
}
}
}
v___jp_2605_:
{
lean_object* v___x_2607_; 
v___x_2607_ = l_Lean_Syntax_getTailPos_x3f(v_ref_2604_, v___x_2567_);
lean_dec(v_ref_2604_);
if (!lean_is_scalar(v___x_2607_))
{
lean_object* v_val_2608_; 
v_val_2608_ = lean_ctor_get(v___x_2607_, 0);
lean_inc(v_val_2608_);
lean_dec_ref_known(v___x_2607_, 1);
v___y_2589_ = v___y_2606_;
v___y_2590_ = v_val_2608_;
goto v___jp_2588_;
}
else
{
lean_inc(v___y_2606_);
v___y_2589_ = v___y_2606_;
v___y_2590_ = v___y_2606_;
goto v___jp_2588_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33_spec__48___redArg___boxed(lean_object* v___x_2615_, lean_object* v_as_2616_, lean_object* v_sz_2617_, lean_object* v_i_2618_, lean_object* v_b_2619_, lean_object* v___y_2620_, lean_object* v___y_2621_){
_start:
{
uint8_t v___x_37585__boxed_2622_; size_t v_sz_boxed_2623_; size_t v_i_boxed_2624_; lean_object* v_res_2625_; 
v___x_37585__boxed_2622_ = lean_unbox(v___x_2615_);
v_sz_boxed_2623_ = lean_unbox_usize(v_sz_2617_);
lean_dec(v_sz_2617_);
v_i_boxed_2624_ = lean_unbox_usize(v_i_2618_);
lean_dec(v_i_2618_);
v_res_2625_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33_spec__48___redArg(v___x_37585__boxed_2622_, v_as_2616_, v_sz_boxed_2623_, v_i_boxed_2624_, v_b_2619_, v___y_2620_);
lean_dec_ref(v___y_2620_);
lean_dec_ref(v_as_2616_);
return v_res_2625_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33(uint8_t v___x_2626_, lean_object* v_as_2627_, size_t v_sz_2628_, size_t v_i_2629_, lean_object* v_b_2630_, lean_object* v___y_2631_, lean_object* v___y_2632_){
_start:
{
uint8_t v___x_2634_; 
v___x_2634_ = lean_usize_dec_lt(v_i_2629_, v_sz_2628_);
if (v___x_2634_ == 0)
{
lean_object* v___x_2635_; 
v___x_2635_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2635_, 0, v_b_2630_);
return v___x_2635_;
}
else
{
lean_object* v_snd_2636_; lean_object* v___x_2638_; uint8_t v_isShared_2639_; uint8_t v_isSharedCheck_2673_; 
v_snd_2636_ = lean_ctor_get(v_b_2630_, 1);
v_isSharedCheck_2673_ = !lean_is_exclusive(v_b_2630_);
if (v_isSharedCheck_2673_ == 0)
{
lean_object* v_unused_2674_; 
v_unused_2674_ = lean_ctor_get(v_b_2630_, 0);
lean_dec(v_unused_2674_);
v___x_2638_ = v_b_2630_;
v_isShared_2639_ = v_isSharedCheck_2673_;
goto v_resetjp_2637_;
}
else
{
lean_inc(v_snd_2636_);
lean_dec(v_b_2630_);
v___x_2638_ = lean_box(0);
v_isShared_2639_ = v_isSharedCheck_2673_;
goto v_resetjp_2637_;
}
v_resetjp_2637_:
{
lean_object* v_ref_2640_; lean_object* v_a_2641_; lean_object* v_ref_2642_; lean_object* v_msg_2643_; lean_object* v___x_2645_; uint8_t v_isShared_2646_; uint8_t v_isSharedCheck_2672_; 
v_ref_2640_ = lean_ctor_get(v___y_2631_, 2);
v_a_2641_ = lean_array_uget(v_as_2627_, v_i_2629_);
v_ref_2642_ = lean_ctor_get(v_a_2641_, 0);
v_msg_2643_ = lean_ctor_get(v_a_2641_, 1);
v_isSharedCheck_2672_ = !lean_is_exclusive(v_a_2641_);
if (v_isSharedCheck_2672_ == 0)
{
v___x_2645_ = v_a_2641_;
v_isShared_2646_ = v_isSharedCheck_2672_;
goto v_resetjp_2644_;
}
else
{
lean_inc(v_msg_2643_);
lean_inc(v_ref_2642_);
lean_dec(v_a_2641_);
v___x_2645_ = lean_box(0);
v_isShared_2646_ = v_isSharedCheck_2672_;
goto v_resetjp_2644_;
}
v_resetjp_2644_:
{
lean_object* v___x_2647_; lean_object* v___y_2649_; lean_object* v___y_2650_; lean_object* v_ref_2664_; lean_object* v___y_2666_; lean_object* v___x_2669_; 
v___x_2647_ = lean_box(0);
v_ref_2664_ = l_Lean_replaceRef(v_ref_2642_, v_ref_2640_);
lean_dec(v_ref_2642_);
v___x_2669_ = l_Lean_Syntax_getPos_x3f(v_ref_2664_, v___x_2626_);
if (!lean_is_scalar(v___x_2669_))
{
lean_object* v_val_2671_; 
v_val_2671_ = lean_ctor_get(v___x_2669_, 0);
lean_inc(v_val_2671_);
lean_dec_ref_known(v___x_2669_, 1);
v___y_2666_ = v_val_2671_;
goto v___jp_2665_;
}
else
{
lean_object* v___x_2670_; 
v___x_2670_ = lean_unsigned_to_nat(0u);
v___y_2666_ = v___x_2670_;
goto v___jp_2665_;
}
v___jp_2648_:
{
lean_object* v___x_2652_; 
if (v_isShared_2639_ == 0)
{
lean_ctor_set(v___x_2638_, 1, v___y_2650_);
lean_ctor_set(v___x_2638_, 0, v___y_2649_);
v___x_2652_ = v___x_2638_;
goto v_reusejp_2651_;
}
else
{
lean_object* v_reuseFailAlloc_2663_; 
v_reuseFailAlloc_2663_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2663_, 0, v___y_2649_);
lean_ctor_set(v_reuseFailAlloc_2663_, 1, v___y_2650_);
v___x_2652_ = v_reuseFailAlloc_2663_;
goto v_reusejp_2651_;
}
v_reusejp_2651_:
{
lean_object* v___x_2653_; lean_object* v___x_2654_; lean_object* v___x_2655_; lean_object* v_pos2traces_2656_; lean_object* v___x_2658_; 
v___x_2653_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56___redArg___closed__0));
v___x_2654_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22___redArg(v_snd_2636_, v___x_2652_, v___x_2653_);
v___x_2655_ = lean_array_push(v___x_2654_, v_msg_2643_);
v_pos2traces_2656_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23___redArg(v_snd_2636_, v___x_2652_, v___x_2655_);
if (v_isShared_2646_ == 0)
{
lean_ctor_set(v___x_2645_, 1, v_pos2traces_2656_);
lean_ctor_set(v___x_2645_, 0, v___x_2647_);
v___x_2658_ = v___x_2645_;
goto v_reusejp_2657_;
}
else
{
lean_object* v_reuseFailAlloc_2662_; 
v_reuseFailAlloc_2662_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2662_, 0, v___x_2647_);
lean_ctor_set(v_reuseFailAlloc_2662_, 1, v_pos2traces_2656_);
v___x_2658_ = v_reuseFailAlloc_2662_;
goto v_reusejp_2657_;
}
v_reusejp_2657_:
{
size_t v___x_2659_; size_t v___x_2660_; lean_object* v___x_2661_; 
v___x_2659_ = ((size_t)1ULL);
v___x_2660_ = lean_usize_add(v_i_2629_, v___x_2659_);
v___x_2661_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33_spec__48___redArg(v___x_2626_, v_as_2627_, v_sz_2628_, v___x_2660_, v___x_2658_, v___y_2631_);
return v___x_2661_;
}
}
}
v___jp_2665_:
{
lean_object* v___x_2667_; 
v___x_2667_ = l_Lean_Syntax_getTailPos_x3f(v_ref_2664_, v___x_2626_);
lean_dec(v_ref_2664_);
if (!lean_is_scalar(v___x_2667_))
{
lean_object* v_val_2668_; 
v_val_2668_ = lean_ctor_get(v___x_2667_, 0);
lean_inc(v_val_2668_);
lean_dec_ref_known(v___x_2667_, 1);
v___y_2649_ = v___y_2666_;
v___y_2650_ = v_val_2668_;
goto v___jp_2648_;
}
else
{
lean_inc(v___y_2666_);
v___y_2649_ = v___y_2666_;
v___y_2650_ = v___y_2666_;
goto v___jp_2648_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33___boxed(lean_object* v___x_2675_, lean_object* v_as_2676_, lean_object* v_sz_2677_, lean_object* v_i_2678_, lean_object* v_b_2679_, lean_object* v___y_2680_, lean_object* v___y_2681_, lean_object* v___y_2682_){
_start:
{
uint8_t v___x_37665__boxed_2683_; size_t v_sz_boxed_2684_; size_t v_i_boxed_2685_; lean_object* v_res_2686_; 
v___x_37665__boxed_2683_ = lean_unbox(v___x_2675_);
v_sz_boxed_2684_ = lean_unbox_usize(v_sz_2677_);
lean_dec(v_sz_2677_);
v_i_boxed_2685_ = lean_unbox_usize(v_i_2678_);
lean_dec(v_i_2678_);
v_res_2686_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33(v___x_37665__boxed_2683_, v_as_2676_, v_sz_boxed_2684_, v_i_boxed_2685_, v_b_2679_, v___y_2680_, v___y_2681_);
lean_dec(v___y_2681_);
lean_dec_ref(v___y_2680_);
lean_dec_ref(v_as_2676_);
return v_res_2686_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24(uint8_t v___x_2687_, lean_object* v_t_2688_, lean_object* v_init_2689_, lean_object* v___y_2690_, lean_object* v___y_2691_){
_start:
{
lean_object* v_root_2693_; lean_object* v_tail_2694_; lean_object* v___x_2695_; 
v_root_2693_ = lean_ctor_get(v_t_2688_, 0);
v_tail_2694_ = lean_ctor_get(v_t_2688_, 1);
lean_inc_ref(v_init_2689_);
v___x_2695_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32(v_init_2689_, v___x_2687_, v_root_2693_, v_init_2689_, v___y_2690_, v___y_2691_);
lean_dec_ref(v_init_2689_);
if (lean_ptr_tag(v___x_2695_) == 0)
{
lean_object* v_a_2696_; lean_object* v___x_2698_; uint8_t v_isShared_2699_; uint8_t v_isSharedCheck_2732_; 
v_a_2696_ = lean_ctor_get(v___x_2695_, 0);
v_isSharedCheck_2732_ = !lean_is_exclusive(v___x_2695_);
if (v_isSharedCheck_2732_ == 0)
{
v___x_2698_ = v___x_2695_;
v_isShared_2699_ = v_isSharedCheck_2732_;
goto v_resetjp_2697_;
}
else
{
lean_inc(v_a_2696_);
lean_dec(v___x_2695_);
v___x_2698_ = lean_box(0);
v_isShared_2699_ = v_isSharedCheck_2732_;
goto v_resetjp_2697_;
}
v_resetjp_2697_:
{
if (lean_obj_tag(v_a_2696_) == 0)
{
lean_object* v_a_2700_; lean_object* v___x_2702_; 
v_a_2700_ = lean_ctor_get(v_a_2696_, 0);
lean_inc(v_a_2700_);
lean_dec_ref_known(v_a_2696_, 1);
if (v_isShared_2699_ == 0)
{
lean_ctor_set(v___x_2698_, 0, v_a_2700_);
v___x_2702_ = v___x_2698_;
goto v_reusejp_2701_;
}
else
{
lean_object* v_reuseFailAlloc_2703_; 
v_reuseFailAlloc_2703_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2703_, 0, v_a_2700_);
v___x_2702_ = v_reuseFailAlloc_2703_;
goto v_reusejp_2701_;
}
v_reusejp_2701_:
{
return v___x_2702_;
}
}
else
{
lean_object* v_a_2704_; lean_object* v___x_2705_; lean_object* v___x_2706_; size_t v_sz_2707_; size_t v___x_2708_; lean_object* v___x_2709_; 
lean_del_object(v___x_2698_);
v_a_2704_ = lean_ctor_get(v_a_2696_, 0);
lean_inc(v_a_2704_);
lean_dec_ref_known(v_a_2696_, 1);
v___x_2705_ = lean_box(0);
v___x_2706_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2706_, 0, v___x_2705_);
lean_ctor_set(v___x_2706_, 1, v_a_2704_);
v_sz_2707_ = lean_array_size(v_tail_2694_);
v___x_2708_ = ((size_t)0ULL);
v___x_2709_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33(v___x_2687_, v_tail_2694_, v_sz_2707_, v___x_2708_, v___x_2706_, v___y_2690_, v___y_2691_);
if (lean_ptr_tag(v___x_2709_) == 0)
{
lean_object* v_a_2710_; lean_object* v___x_2712_; uint8_t v_isShared_2713_; uint8_t v_isSharedCheck_2723_; 
v_a_2710_ = lean_ctor_get(v___x_2709_, 0);
v_isSharedCheck_2723_ = !lean_is_exclusive(v___x_2709_);
if (v_isSharedCheck_2723_ == 0)
{
v___x_2712_ = v___x_2709_;
v_isShared_2713_ = v_isSharedCheck_2723_;
goto v_resetjp_2711_;
}
else
{
lean_inc(v_a_2710_);
lean_dec(v___x_2709_);
v___x_2712_ = lean_box(0);
v_isShared_2713_ = v_isSharedCheck_2723_;
goto v_resetjp_2711_;
}
v_resetjp_2711_:
{
lean_object* v_fst_2714_; 
v_fst_2714_ = lean_ctor_get(v_a_2710_, 0);
if (!lean_is_scalar(v_fst_2714_))
{
lean_object* v_val_2719_; lean_object* v___x_2721_; 
lean_inc_ref(v_fst_2714_);
lean_dec(v_a_2710_);
v_val_2719_ = lean_ctor_get(v_fst_2714_, 0);
lean_inc(v_val_2719_);
lean_dec_ref_known(v_fst_2714_, 1);
if (v_isShared_2713_ == 0)
{
lean_ctor_set(v___x_2712_, 0, v_val_2719_);
v___x_2721_ = v___x_2712_;
goto v_reusejp_2720_;
}
else
{
lean_object* v_reuseFailAlloc_2722_; 
v_reuseFailAlloc_2722_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2722_, 0, v_val_2719_);
v___x_2721_ = v_reuseFailAlloc_2722_;
goto v_reusejp_2720_;
}
v_reusejp_2720_:
{
return v___x_2721_;
}
}
else
{
lean_object* v_snd_2715_; lean_object* v___x_2717_; 
v_snd_2715_ = lean_ctor_get(v_a_2710_, 1);
lean_inc(v_snd_2715_);
lean_dec(v_a_2710_);
if (v_isShared_2713_ == 0)
{
lean_ctor_set(v___x_2712_, 0, v_snd_2715_);
v___x_2717_ = v___x_2712_;
goto v_reusejp_2716_;
}
else
{
lean_object* v_reuseFailAlloc_2718_; 
v_reuseFailAlloc_2718_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2718_, 0, v_snd_2715_);
v___x_2717_ = v_reuseFailAlloc_2718_;
goto v_reusejp_2716_;
}
v_reusejp_2716_:
{
return v___x_2717_;
}
}
}
}
else
{
lean_object* v_a_2724_; lean_object* v___x_2726_; uint8_t v_isShared_2727_; uint8_t v_isSharedCheck_2731_; 
v_a_2724_ = lean_ctor_get(v___x_2709_, 0);
v_isSharedCheck_2731_ = !lean_is_exclusive(v___x_2709_);
if (v_isSharedCheck_2731_ == 0)
{
v___x_2726_ = v___x_2709_;
v_isShared_2727_ = v_isSharedCheck_2731_;
goto v_resetjp_2725_;
}
else
{
lean_inc(v_a_2724_);
lean_dec(v___x_2709_);
v___x_2726_ = lean_box(0);
v_isShared_2727_ = v_isSharedCheck_2731_;
goto v_resetjp_2725_;
}
v_resetjp_2725_:
{
lean_object* v___x_2729_; 
if (v_isShared_2727_ == 0)
{
v___x_2729_ = v___x_2726_;
goto v_reusejp_2728_;
}
else
{
lean_object* v_reuseFailAlloc_2730_; 
v_reuseFailAlloc_2730_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2730_, 0, v_a_2724_);
v___x_2729_ = v_reuseFailAlloc_2730_;
goto v_reusejp_2728_;
}
v_reusejp_2728_:
{
return v___x_2729_;
}
}
}
}
}
}
else
{
lean_object* v_a_2733_; lean_object* v___x_2735_; uint8_t v_isShared_2736_; uint8_t v_isSharedCheck_2740_; 
v_a_2733_ = lean_ctor_get(v___x_2695_, 0);
v_isSharedCheck_2740_ = !lean_is_exclusive(v___x_2695_);
if (v_isSharedCheck_2740_ == 0)
{
v___x_2735_ = v___x_2695_;
v_isShared_2736_ = v_isSharedCheck_2740_;
goto v_resetjp_2734_;
}
else
{
lean_inc(v_a_2733_);
lean_dec(v___x_2695_);
v___x_2735_ = lean_box(0);
v_isShared_2736_ = v_isSharedCheck_2740_;
goto v_resetjp_2734_;
}
v_resetjp_2734_:
{
lean_object* v___x_2738_; 
if (v_isShared_2736_ == 0)
{
v___x_2738_ = v___x_2735_;
goto v_reusejp_2737_;
}
else
{
lean_object* v_reuseFailAlloc_2739_; 
v_reuseFailAlloc_2739_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2739_, 0, v_a_2733_);
v___x_2738_ = v_reuseFailAlloc_2739_;
goto v_reusejp_2737_;
}
v_reusejp_2737_:
{
return v___x_2738_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24___boxed(lean_object* v___x_2741_, lean_object* v_t_2742_, lean_object* v_init_2743_, lean_object* v___y_2744_, lean_object* v___y_2745_, lean_object* v___y_2746_){
_start:
{
uint8_t v___x_37746__boxed_2747_; lean_object* v_res_2748_; 
v___x_37746__boxed_2747_ = lean_unbox(v___x_2741_);
v_res_2748_ = l_Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24(v___x_37746__boxed_2747_, v_t_2742_, v_init_2743_, v___y_2744_, v___y_2745_);
lean_dec(v___y_2745_);
lean_dec_ref(v___y_2744_);
lean_dec_ref(v_t_2742_);
return v_res_2748_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__0(void){
_start:
{
lean_object* v___x_2749_; lean_object* v___x_2750_; lean_object* v___x_2751_; 
v___x_2749_ = lean_unsigned_to_nat(32u);
v___x_2750_ = lean_mk_empty_array_with_capacity(v___x_2749_);
v___x_2751_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2751_, 0, v___x_2750_);
return v___x_2751_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__1(void){
_start:
{
size_t v___x_2752_; lean_object* v___x_2753_; lean_object* v___x_2754_; lean_object* v___x_2755_; lean_object* v___x_2756_; lean_object* v___x_2757_; 
v___x_2752_ = ((size_t)5ULL);
v___x_2753_ = lean_unsigned_to_nat(0u);
v___x_2754_ = lean_unsigned_to_nat(32u);
v___x_2755_ = lean_mk_empty_array_with_capacity(v___x_2754_);
v___x_2756_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__0);
v___x_2757_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2757_, 0, v___x_2756_);
lean_ctor_set(v___x_2757_, 1, v___x_2755_);
lean_ctor_set(v___x_2757_, 2, v___x_2753_);
lean_ctor_set(v___x_2757_, 3, v___x_2753_);
lean_ctor_set_usize(v___x_2757_, 4, v___x_2752_);
return v___x_2757_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg(lean_object* v___y_2758_){
_start:
{
lean_object* v___x_2760_; lean_object* v_traceState_2761_; lean_object* v_traces_2762_; lean_object* v___x_2763_; lean_object* v_traceState_2764_; lean_object* v_env_2765_; lean_object* v_nextMacroScope_2766_; lean_object* v_ngen_2767_; lean_object* v_auxDeclNGen_2768_; lean_object* v_cache_2769_; lean_object* v_recordedDeps_2770_; lean_object* v_messages_2771_; lean_object* v_infoState_2772_; lean_object* v_snapshotTasks_2773_; lean_object* v___x_2775_; uint8_t v_isShared_2776_; uint8_t v_isSharedCheck_2792_; 
v___x_2760_ = lean_st_ref_get(v___y_2758_);
v_traceState_2761_ = lean_ctor_get(v___x_2760_, 4);
lean_inc_ref(v_traceState_2761_);
lean_dec(v___x_2760_);
v_traces_2762_ = lean_ctor_get(v_traceState_2761_, 0);
lean_inc_ref(v_traces_2762_);
lean_dec_ref(v_traceState_2761_);
v___x_2763_ = lean_st_ref_take(v___y_2758_);
v_traceState_2764_ = lean_ctor_get(v___x_2763_, 4);
v_env_2765_ = lean_ctor_get(v___x_2763_, 0);
v_nextMacroScope_2766_ = lean_ctor_get(v___x_2763_, 1);
v_ngen_2767_ = lean_ctor_get(v___x_2763_, 2);
v_auxDeclNGen_2768_ = lean_ctor_get(v___x_2763_, 3);
v_cache_2769_ = lean_ctor_get(v___x_2763_, 5);
v_recordedDeps_2770_ = lean_ctor_get(v___x_2763_, 6);
v_messages_2771_ = lean_ctor_get(v___x_2763_, 7);
v_infoState_2772_ = lean_ctor_get(v___x_2763_, 8);
v_snapshotTasks_2773_ = lean_ctor_get(v___x_2763_, 9);
v_isSharedCheck_2792_ = !lean_is_exclusive(v___x_2763_);
if (v_isSharedCheck_2792_ == 0)
{
v___x_2775_ = v___x_2763_;
v_isShared_2776_ = v_isSharedCheck_2792_;
goto v_resetjp_2774_;
}
else
{
lean_inc(v_snapshotTasks_2773_);
lean_inc(v_infoState_2772_);
lean_inc(v_messages_2771_);
lean_inc(v_recordedDeps_2770_);
lean_inc(v_cache_2769_);
lean_inc(v_traceState_2764_);
lean_inc(v_auxDeclNGen_2768_);
lean_inc(v_ngen_2767_);
lean_inc(v_nextMacroScope_2766_);
lean_inc(v_env_2765_);
lean_dec(v___x_2763_);
v___x_2775_ = lean_box(0);
v_isShared_2776_ = v_isSharedCheck_2792_;
goto v_resetjp_2774_;
}
v_resetjp_2774_:
{
uint64_t v_tid_2777_; lean_object* v___x_2779_; uint8_t v_isShared_2780_; uint8_t v_isSharedCheck_2790_; 
v_tid_2777_ = lean_ctor_get_uint64(v_traceState_2764_, sizeof(void*)*1);
v_isSharedCheck_2790_ = !lean_is_exclusive(v_traceState_2764_);
if (v_isSharedCheck_2790_ == 0)
{
lean_object* v_unused_2791_; 
v_unused_2791_ = lean_ctor_get(v_traceState_2764_, 0);
lean_dec(v_unused_2791_);
v___x_2779_ = v_traceState_2764_;
v_isShared_2780_ = v_isSharedCheck_2790_;
goto v_resetjp_2778_;
}
else
{
lean_dec(v_traceState_2764_);
v___x_2779_ = lean_box(0);
v_isShared_2780_ = v_isSharedCheck_2790_;
goto v_resetjp_2778_;
}
v_resetjp_2778_:
{
lean_object* v___x_2781_; lean_object* v___x_2783_; 
v___x_2781_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__1);
if (v_isShared_2780_ == 0)
{
lean_ctor_set(v___x_2779_, 0, v___x_2781_);
v___x_2783_ = v___x_2779_;
goto v_reusejp_2782_;
}
else
{
lean_object* v_reuseFailAlloc_2789_; 
v_reuseFailAlloc_2789_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2789_, 0, v___x_2781_);
lean_ctor_set_uint64(v_reuseFailAlloc_2789_, sizeof(void*)*1, v_tid_2777_);
v___x_2783_ = v_reuseFailAlloc_2789_;
goto v_reusejp_2782_;
}
v_reusejp_2782_:
{
lean_object* v___x_2785_; 
if (v_isShared_2776_ == 0)
{
lean_ctor_set(v___x_2775_, 4, v___x_2783_);
v___x_2785_ = v___x_2775_;
goto v_reusejp_2784_;
}
else
{
lean_object* v_reuseFailAlloc_2788_; 
v_reuseFailAlloc_2788_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2788_, 0, v_env_2765_);
lean_ctor_set(v_reuseFailAlloc_2788_, 1, v_nextMacroScope_2766_);
lean_ctor_set(v_reuseFailAlloc_2788_, 2, v_ngen_2767_);
lean_ctor_set(v_reuseFailAlloc_2788_, 3, v_auxDeclNGen_2768_);
lean_ctor_set(v_reuseFailAlloc_2788_, 4, v___x_2783_);
lean_ctor_set(v_reuseFailAlloc_2788_, 5, v_cache_2769_);
lean_ctor_set(v_reuseFailAlloc_2788_, 6, v_recordedDeps_2770_);
lean_ctor_set(v_reuseFailAlloc_2788_, 7, v_messages_2771_);
lean_ctor_set(v_reuseFailAlloc_2788_, 8, v_infoState_2772_);
lean_ctor_set(v_reuseFailAlloc_2788_, 9, v_snapshotTasks_2773_);
v___x_2785_ = v_reuseFailAlloc_2788_;
goto v_reusejp_2784_;
}
v_reusejp_2784_:
{
lean_object* v___x_2786_; lean_object* v___x_2787_; 
v___x_2786_ = lean_st_ref_put(v___y_2758_, v___x_2785_);
v___x_2787_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2787_, 0, v_traces_2762_);
return v___x_2787_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___boxed(lean_object* v___y_2793_, lean_object* v___y_2794_){
_start:
{
lean_object* v_res_2795_; 
v_res_2795_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg(v___y_2793_);
lean_dec(v___y_2793_);
return v_res_2795_;
}
}
LEAN_EXPORT uint8_t l_Lean_addTraceAsMessages___at___00main_spec__11___lam__0(lean_object* v_x_2796_, lean_object* v_x_2797_){
_start:
{
lean_object* v_fst_2798_; lean_object* v_fst_2799_; lean_object* v_fst_2800_; lean_object* v_fst_2801_; uint8_t v___x_2802_; 
v_fst_2798_ = lean_ctor_get(v_x_2796_, 0);
v_fst_2799_ = lean_ctor_get(v_x_2797_, 0);
v_fst_2800_ = lean_ctor_get(v_fst_2798_, 0);
v_fst_2801_ = lean_ctor_get(v_fst_2799_, 0);
v___x_2802_ = lean_nat_dec_lt(v_fst_2800_, v_fst_2801_);
return v___x_2802_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___at___00main_spec__11___lam__0___boxed(lean_object* v_x_2803_, lean_object* v_x_2804_){
_start:
{
uint8_t v_res_2805_; lean_object* v_r_2806_; 
v_res_2805_ = l_Lean_addTraceAsMessages___at___00main_spec__11___lam__0(v_x_2803_, v_x_2804_);
lean_dec_ref(v_x_2804_);
lean_dec_ref(v_x_2803_);
v_r_2806_ = lean_box(v_res_2805_);
return v_r_2806_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__27(lean_object* v_x_2807_, lean_object* v_x_2808_){
_start:
{
if (!lean_is_scalar(v_x_2808_))
{
lean_object* v_key_2809_; lean_object* v_value_2810_; lean_object* v_tail_2811_; lean_object* v___x_2812_; lean_object* v___x_2813_; 
v_key_2809_ = lean_ctor_get(v_x_2808_, 0);
v_value_2810_ = lean_ctor_get(v_x_2808_, 1);
v_tail_2811_ = lean_ctor_get(v_x_2808_, 2);
lean_inc(v_value_2810_);
lean_inc(v_key_2809_);
v___x_2812_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2812_, 0, v_key_2809_);
lean_ctor_set(v___x_2812_, 1, v_value_2810_);
v___x_2813_ = lean_array_push(v_x_2807_, v___x_2812_);
v_x_2807_ = v___x_2813_;
v_x_2808_ = v_tail_2811_;
goto _start;
}
else
{
return v_x_2807_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__27___boxed(lean_object* v_x_2815_, lean_object* v_x_2816_){
_start:
{
lean_object* v_res_2817_; 
v_res_2817_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__27(v_x_2815_, v_x_2816_);
lean_dec(v_x_2816_);
return v_res_2817_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__28(lean_object* v_as_2818_, size_t v_i_2819_, size_t v_stop_2820_, lean_object* v_b_2821_){
_start:
{
uint8_t v___x_2822_; 
v___x_2822_ = lean_usize_dec_eq(v_i_2819_, v_stop_2820_);
if (v___x_2822_ == 0)
{
lean_object* v___x_2823_; lean_object* v___x_2824_; size_t v___x_2825_; size_t v___x_2826_; 
v___x_2823_ = lean_array_uget_borrowed(v_as_2818_, v_i_2819_);
v___x_2824_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__27(v_b_2821_, v___x_2823_);
v___x_2825_ = ((size_t)1ULL);
v___x_2826_ = lean_usize_add(v_i_2819_, v___x_2825_);
v_i_2819_ = v___x_2826_;
v_b_2821_ = v___x_2824_;
goto _start;
}
else
{
return v_b_2821_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__28___boxed(lean_object* v_as_2828_, lean_object* v_i_2829_, lean_object* v_stop_2830_, lean_object* v_b_2831_){
_start:
{
size_t v_i_boxed_2832_; size_t v_stop_boxed_2833_; lean_object* v_res_2834_; 
v_i_boxed_2832_ = lean_unbox_usize(v_i_2829_);
lean_dec(v_i_2829_);
v_stop_boxed_2833_ = lean_unbox_usize(v_stop_2830_);
lean_dec(v_stop_2830_);
v_res_2834_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__28(v_as_2828_, v_i_boxed_2832_, v_stop_boxed_2833_, v_b_2831_);
lean_dec_ref(v_as_2828_);
return v_res_2834_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get_x3f___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__19(lean_object* v_opts_2835_, lean_object* v_opt_2836_){
_start:
{
lean_object* v_name_2837_; lean_object* v_map_2838_; lean_object* v___x_2839_; 
v_name_2837_ = lean_ctor_get(v_opt_2836_, 0);
v_map_2838_ = lean_ctor_get(v_opts_2835_, 0);
v___x_2839_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_2838_, v_name_2837_);
if (!lean_is_scalar(v___x_2839_))
{
lean_object* v_val_2841_; lean_object* v___x_2843_; uint8_t v_isShared_2844_; uint8_t v_isSharedCheck_2850_; 
v_val_2841_ = lean_ctor_get(v___x_2839_, 0);
v_isSharedCheck_2850_ = !lean_is_exclusive(v___x_2839_);
if (v_isSharedCheck_2850_ == 0)
{
v___x_2843_ = v___x_2839_;
v_isShared_2844_ = v_isSharedCheck_2850_;
goto v_resetjp_2842_;
}
else
{
lean_inc(v_val_2841_);
lean_dec(v___x_2839_);
v___x_2843_ = lean_box(0);
v_isShared_2844_ = v_isSharedCheck_2850_;
goto v_resetjp_2842_;
}
v_resetjp_2842_:
{
if (lean_obj_tag(v_val_2841_) == 0)
{
lean_object* v_v_2845_; lean_object* v___x_2847_; 
v_v_2845_ = lean_ctor_get(v_val_2841_, 0);
lean_inc_ref(v_v_2845_);
lean_dec_ref_known(v_val_2841_, 1);
if (v_isShared_2844_ == 0)
{
lean_ctor_set(v___x_2843_, 0, v_v_2845_);
v___x_2847_ = v___x_2843_;
goto v_reusejp_2846_;
}
else
{
lean_object* v_reuseFailAlloc_2848_; 
v_reuseFailAlloc_2848_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2848_, 0, v_v_2845_);
v___x_2847_ = v_reuseFailAlloc_2848_;
goto v_reusejp_2846_;
}
v_reusejp_2846_:
{
return v___x_2847_;
}
}
else
{
lean_object* v___x_2849_; 
lean_del_object(v___x_2843_);
lean_dec(v_val_2841_);
v___x_2849_ = lean_box(0);
return v___x_2849_;
}
}
}
else
{
lean_object* v___x_2840_; 
v___x_2840_ = lean_box(0);
return v___x_2840_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get_x3f___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__19___boxed(lean_object* v_opts_2851_, lean_object* v_opt_2852_){
_start:
{
lean_object* v_res_2853_; 
v_res_2853_ = l_Lean_Option_get_x3f___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__19(v_opts_2851_, v_opt_2852_);
lean_dec_ref(v_opt_2852_);
lean_dec_ref(v_opts_2851_);
return v_res_2853_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26___redArg(lean_object* v_as_2854_, size_t v_lo_2855_, size_t v_hi_2856_, size_t v_i_2857_, size_t v_k_2858_){
_start:
{
uint8_t v___x_2859_; 
v___x_2859_ = lean_usize_dec_lt(v_k_2858_, v_hi_2856_);
if (v___x_2859_ == 0)
{
uint8_t v___x_2860_; 
v___x_2860_ = lean_usize_dec_eq(v_lo_2855_, v_hi_2856_);
if (v___x_2860_ == 0)
{
lean_object* v_as_2861_; uint8_t v___x_2862_; 
v_as_2861_ = lean_array_uswap(v_as_2854_, v_i_2857_, v_hi_2856_);
v___x_2862_ = lean_usize_dec_le(v_hi_2856_, v_i_2857_);
if (v___x_2862_ == 0)
{
lean_object* v___x_2863_; size_t v___x_2864_; size_t v___x_2865_; 
v___x_2863_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26___redArg(v_as_2861_, v_lo_2855_, v_i_2857_, v_lo_2855_, v_lo_2855_);
v___x_2864_ = ((size_t)1ULL);
v___x_2865_ = lean_usize_add(v_i_2857_, v___x_2864_);
v_as_2854_ = v___x_2863_;
v_lo_2855_ = v___x_2865_;
v_i_2857_ = v___x_2865_;
v_k_2858_ = v___x_2865_;
goto _start;
}
else
{
return v_as_2861_;
}
}
else
{
return v_as_2854_;
}
}
else
{
lean_object* v___y_2868_; uint8_t v___x_2880_; 
v___x_2880_ = lean_usize_dec_eq(v_k_2858_, v_lo_2855_);
if (v___x_2880_ == 0)
{
v___y_2868_ = v_as_2854_;
goto v___jp_2867_;
}
else
{
size_t v___x_2881_; size_t v___x_2882_; size_t v___x_2883_; size_t v_mid_2884_; lean_object* v___y_2886_; lean_object* v___y_2892_; lean_object* v___x_2897_; lean_object* v___x_2898_; uint8_t v___x_2899_; 
v___x_2881_ = lean_usize_sub(v_hi_2856_, v_lo_2855_);
v___x_2882_ = ((size_t)1ULL);
v___x_2883_ = lean_usize_shift_right(v___x_2881_, v___x_2882_);
v_mid_2884_ = lean_usize_add(v_lo_2855_, v___x_2883_);
v___x_2897_ = lean_array_uget_borrowed(v_as_2854_, v_mid_2884_);
v___x_2898_ = lean_array_uget_borrowed(v_as_2854_, v_lo_2855_);
v___x_2899_ = l_Lean_addTraceAsMessages___at___00main_spec__11___lam__0(v___x_2897_, v___x_2898_);
if (v___x_2899_ == 0)
{
v___y_2892_ = v_as_2854_;
goto v___jp_2891_;
}
else
{
lean_object* v___x_2900_; 
v___x_2900_ = lean_array_uswap(v_as_2854_, v_lo_2855_, v_mid_2884_);
v___y_2892_ = v___x_2900_;
goto v___jp_2891_;
}
v___jp_2885_:
{
lean_object* v___x_2887_; lean_object* v___x_2888_; uint8_t v___x_2889_; 
v___x_2887_ = lean_array_uget_borrowed(v___y_2886_, v_mid_2884_);
v___x_2888_ = lean_array_uget_borrowed(v___y_2886_, v_hi_2856_);
v___x_2889_ = l_Lean_addTraceAsMessages___at___00main_spec__11___lam__0(v___x_2887_, v___x_2888_);
if (v___x_2889_ == 0)
{
v___y_2868_ = v___y_2886_;
goto v___jp_2867_;
}
else
{
lean_object* v___x_2890_; 
v___x_2890_ = lean_array_uswap(v___y_2886_, v_mid_2884_, v_hi_2856_);
v___y_2868_ = v___x_2890_;
goto v___jp_2867_;
}
}
v___jp_2891_:
{
lean_object* v___x_2893_; lean_object* v___x_2894_; uint8_t v___x_2895_; 
v___x_2893_ = lean_array_uget_borrowed(v___y_2892_, v_hi_2856_);
v___x_2894_ = lean_array_uget_borrowed(v___y_2892_, v_lo_2855_);
v___x_2895_ = l_Lean_addTraceAsMessages___at___00main_spec__11___lam__0(v___x_2893_, v___x_2894_);
if (v___x_2895_ == 0)
{
v___y_2886_ = v___y_2892_;
goto v___jp_2885_;
}
else
{
lean_object* v___x_2896_; 
v___x_2896_ = lean_array_uswap(v___y_2892_, v_lo_2855_, v_hi_2856_);
v___y_2886_ = v___x_2896_;
goto v___jp_2885_;
}
}
}
v___jp_2867_:
{
lean_object* v___x_2869_; lean_object* v___x_2870_; uint8_t v___x_2871_; 
v___x_2869_ = lean_array_uget_borrowed(v___y_2868_, v_k_2858_);
v___x_2870_ = lean_array_uget_borrowed(v___y_2868_, v_hi_2856_);
v___x_2871_ = l_Lean_addTraceAsMessages___at___00main_spec__11___lam__0(v___x_2869_, v___x_2870_);
if (v___x_2871_ == 0)
{
size_t v___x_2872_; size_t v___x_2873_; 
v___x_2872_ = ((size_t)1ULL);
v___x_2873_ = lean_usize_add(v_k_2858_, v___x_2872_);
v_as_2854_ = v___y_2868_;
v_k_2858_ = v___x_2873_;
goto _start;
}
else
{
lean_object* v___x_2875_; size_t v___x_2876_; size_t v___x_2877_; size_t v___x_2878_; 
v___x_2875_ = lean_array_uswap(v___y_2868_, v_i_2857_, v_k_2858_);
v___x_2876_ = ((size_t)1ULL);
v___x_2877_ = lean_usize_add(v_i_2857_, v___x_2876_);
v___x_2878_ = lean_usize_add(v_k_2858_, v___x_2876_);
v_as_2854_ = v___x_2875_;
v_i_2857_ = v___x_2877_;
v_k_2858_ = v___x_2878_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26___redArg___boxed(lean_object* v_as_2901_, lean_object* v_lo_2902_, lean_object* v_hi_2903_, lean_object* v_i_2904_, lean_object* v_k_2905_){
_start:
{
size_t v_lo_boxed_2906_; size_t v_hi_boxed_2907_; size_t v_i_boxed_2908_; size_t v_k_boxed_2909_; lean_object* v_res_2910_; 
v_lo_boxed_2906_ = lean_unbox_usize(v_lo_2902_);
lean_dec(v_lo_2902_);
v_hi_boxed_2907_ = lean_unbox_usize(v_hi_2903_);
lean_dec(v_hi_2903_);
v_i_boxed_2908_ = lean_unbox_usize(v_i_2904_);
lean_dec(v_i_2904_);
v_k_boxed_2909_ = lean_unbox_usize(v_k_2905_);
lean_dec(v_k_2905_);
v_res_2910_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26___redArg(v_as_2901_, v_lo_boxed_2906_, v_hi_boxed_2907_, v_i_boxed_2908_, v_k_boxed_2909_);
return v_res_2910_;
}
}
static lean_object* _init_l_Lean_addTraceAsMessages___at___00main_spec__11___closed__1(void){
_start:
{
lean_object* v___x_2912_; lean_object* v___x_2913_; lean_object* v___x_2914_; 
v___x_2912_ = lean_box(0);
v___x_2913_ = lean_unsigned_to_nat(16u);
v___x_2914_ = lean_mk_array(v___x_2913_, v___x_2912_);
return v___x_2914_;
}
}
static lean_object* _init_l_Lean_addTraceAsMessages___at___00main_spec__11___closed__2(void){
_start:
{
lean_object* v___x_2915_; lean_object* v___x_2916_; lean_object* v_pos2traces_2917_; 
v___x_2915_ = lean_obj_once(&l_Lean_addTraceAsMessages___at___00main_spec__11___closed__1, &l_Lean_addTraceAsMessages___at___00main_spec__11___closed__1_once, _init_l_Lean_addTraceAsMessages___at___00main_spec__11___closed__1);
v___x_2916_ = lean_unsigned_to_nat(0u);
v_pos2traces_2917_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_pos2traces_2917_, 0, v___x_2916_);
lean_ctor_set(v_pos2traces_2917_, 1, v___x_2915_);
return v_pos2traces_2917_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___at___00main_spec__11(lean_object* v___y_2918_, lean_object* v___y_2919_){
_start:
{
lean_object* v_toCold_2924_; lean_object* v_options_2925_; lean_object* v___x_2926_; lean_object* v___x_2927_; 
v_toCold_2924_ = lean_ctor_get(v___y_2918_, 0);
v_options_2925_ = lean_ctor_get(v_toCold_2924_, 2);
v___x_2926_ = l_Lean_trace_profiler_output;
v___x_2927_ = l_Lean_Option_get_x3f___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__19(v_options_2925_, v___x_2926_);
if (!lean_is_scalar(v___x_2927_))
{
lean_dec_ref_known(v___x_2927_, 1);
goto v___jp_2921_;
}
else
{
lean_object* v___x_2928_; uint8_t v___x_2929_; 
v___x_2928_ = l_Lean_trace_profiler_serve;
v___x_2929_ = l_Lean_Option_get___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__20(v_options_2925_, v___x_2928_);
if (v___x_2929_ == 0)
{
lean_object* v___f_2930_; lean_object* v___x_2931_; lean_object* v_a_2932_; lean_object* v___x_2934_; uint8_t v_isShared_2935_; uint8_t v_isSharedCheck_3000_; 
v___f_2930_ = ((lean_object*)(l_Lean_addTraceAsMessages___at___00main_spec__11___closed__0));
v___x_2931_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg(v___y_2919_);
v_a_2932_ = lean_ctor_get(v___x_2931_, 0);
v_isSharedCheck_3000_ = !lean_is_exclusive(v___x_2931_);
if (v_isSharedCheck_3000_ == 0)
{
v___x_2934_ = v___x_2931_;
v_isShared_2935_ = v_isSharedCheck_3000_;
goto v_resetjp_2933_;
}
else
{
lean_inc(v_a_2932_);
lean_dec(v___x_2931_);
v___x_2934_ = lean_box(0);
v_isShared_2935_ = v_isSharedCheck_3000_;
goto v_resetjp_2933_;
}
v_resetjp_2933_:
{
uint8_t v___x_2936_; 
v___x_2936_ = l_Lean_PersistentArray_isEmpty___redArg(v_a_2932_);
if (v___x_2936_ == 0)
{
lean_object* v___x_2937_; lean_object* v_pos2traces_2938_; lean_object* v___x_2939_; 
lean_del_object(v___x_2934_);
v___x_2937_ = lean_unsigned_to_nat(0u);
v_pos2traces_2938_ = lean_obj_once(&l_Lean_addTraceAsMessages___at___00main_spec__11___closed__2, &l_Lean_addTraceAsMessages___at___00main_spec__11___closed__2_once, _init_l_Lean_addTraceAsMessages___at___00main_spec__11___closed__2);
v___x_2939_ = l_Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24(v___x_2936_, v_a_2932_, v_pos2traces_2938_, v___y_2918_, v___y_2919_);
lean_dec(v_a_2932_);
if (lean_ptr_tag(v___x_2939_) == 0)
{
lean_object* v_a_2940_; lean_object* v___y_2942_; lean_object* v___y_2956_; lean_object* v___y_2957_; lean_object* v___y_2958_; lean_object* v___y_2959_; lean_object* v___y_2968_; lean_object* v___y_2969_; lean_object* v___y_2970_; lean_object* v___y_2971_; lean_object* v___y_2974_; lean_object* v_size_2980_; lean_object* v_buckets_2981_; lean_object* v___x_2982_; lean_object* v___x_2983_; uint8_t v___x_2984_; 
v_a_2940_ = lean_ctor_get(v___x_2939_, 0);
lean_inc(v_a_2940_);
lean_dec_ref_known(v___x_2939_, 1);
v_size_2980_ = lean_ctor_get(v_a_2940_, 0);
lean_inc(v_size_2980_);
v_buckets_2981_ = lean_ctor_get(v_a_2940_, 1);
lean_inc_ref(v_buckets_2981_);
lean_dec(v_a_2940_);
v___x_2982_ = lean_mk_empty_array_with_capacity(v_size_2980_);
lean_dec(v_size_2980_);
v___x_2983_ = lean_array_get_size(v_buckets_2981_);
v___x_2984_ = lean_nat_dec_lt(v___x_2937_, v___x_2983_);
if (v___x_2984_ == 0)
{
lean_dec_ref(v_buckets_2981_);
v___y_2974_ = v___x_2982_;
goto v___jp_2973_;
}
else
{
size_t v___x_2985_; size_t v___x_2986_; lean_object* v___x_2987_; 
v___x_2985_ = ((size_t)0ULL);
v___x_2986_ = lean_usize_of_nat(v___x_2983_);
v___x_2987_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__28(v_buckets_2981_, v___x_2985_, v___x_2986_, v___x_2982_);
lean_dec_ref(v_buckets_2981_);
v___y_2974_ = v___x_2987_;
goto v___jp_2973_;
}
v___jp_2941_:
{
lean_object* v___x_2943_; size_t v_sz_2944_; size_t v___x_2945_; lean_object* v___x_2946_; 
v___x_2943_ = lean_box(0);
v_sz_2944_ = lean_array_size(v___y_2942_);
v___x_2945_ = ((size_t)0ULL);
v___x_2946_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__25(v___x_2929_, v___y_2942_, v_sz_2944_, v___x_2945_, v___x_2943_, v___y_2918_, v___y_2919_);
lean_dec_ref(v___y_2942_);
if (lean_ptr_tag(v___x_2946_) == 0)
{
lean_object* v___x_2948_; uint8_t v_isShared_2949_; uint8_t v_isSharedCheck_2953_; 
v_isSharedCheck_2953_ = !lean_is_exclusive(v___x_2946_);
if (v_isSharedCheck_2953_ == 0)
{
lean_object* v_unused_2954_; 
v_unused_2954_ = lean_ctor_get(v___x_2946_, 0);
lean_dec(v_unused_2954_);
v___x_2948_ = v___x_2946_;
v_isShared_2949_ = v_isSharedCheck_2953_;
goto v_resetjp_2947_;
}
else
{
lean_dec(v___x_2946_);
v___x_2948_ = lean_box(0);
v_isShared_2949_ = v_isSharedCheck_2953_;
goto v_resetjp_2947_;
}
v_resetjp_2947_:
{
lean_object* v___x_2951_; 
if (v_isShared_2949_ == 0)
{
lean_ctor_set(v___x_2948_, 0, v___x_2943_);
v___x_2951_ = v___x_2948_;
goto v_reusejp_2950_;
}
else
{
lean_object* v_reuseFailAlloc_2952_; 
v_reuseFailAlloc_2952_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2952_, 0, v___x_2943_);
v___x_2951_ = v_reuseFailAlloc_2952_;
goto v_reusejp_2950_;
}
v_reusejp_2950_:
{
return v___x_2951_;
}
}
}
else
{
return v___x_2946_;
}
}
v___jp_2955_:
{
size_t v___x_2960_; lean_object* v___x_2961_; uint8_t v___x_2962_; 
v___x_2960_ = lean_usize_of_nat(v___y_2956_);
v___x_2961_ = lean_usize_to_nat(v___x_2960_);
v___x_2962_ = lean_nat_dec_eq(v___x_2961_, v___y_2956_);
lean_dec(v___x_2961_);
if (v___x_2962_ == 0)
{
lean_object* v___x_2963_; 
v___x_2963_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_2930_, v___y_2956_, v___y_2958_, v___y_2957_, v___y_2959_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_2959_);
lean_dec(v___y_2956_);
v___y_2942_ = v___x_2963_;
goto v___jp_2941_;
}
else
{
size_t v_lo_2964_; size_t v_hi_2965_; lean_object* v___x_2966_; 
lean_dec(v___y_2956_);
v_lo_2964_ = lean_usize_of_nat(v___y_2957_);
lean_dec(v___y_2957_);
v_hi_2965_ = lean_usize_of_nat(v___y_2959_);
lean_dec(v___y_2959_);
v___x_2966_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26___redArg(v___y_2958_, v_lo_2964_, v_hi_2965_, v_lo_2964_, v_lo_2964_);
v___y_2942_ = v___x_2966_;
goto v___jp_2941_;
}
}
v___jp_2967_:
{
uint8_t v___x_2972_; 
v___x_2972_ = lean_nat_dec_le(v___y_2971_, v___y_2968_);
if (v___x_2972_ == 0)
{
lean_dec(v___y_2968_);
lean_inc(v___y_2971_);
v___y_2956_ = v___y_2969_;
v___y_2957_ = v___y_2971_;
v___y_2958_ = v___y_2970_;
v___y_2959_ = v___y_2971_;
goto v___jp_2955_;
}
else
{
v___y_2956_ = v___y_2969_;
v___y_2957_ = v___y_2971_;
v___y_2958_ = v___y_2970_;
v___y_2959_ = v___y_2968_;
goto v___jp_2955_;
}
}
v___jp_2973_:
{
lean_object* v___x_2975_; uint8_t v___x_2976_; 
v___x_2975_ = lean_array_get_size(v___y_2974_);
v___x_2976_ = lean_nat_dec_eq(v___x_2975_, v___x_2937_);
if (v___x_2976_ == 0)
{
lean_object* v___x_2977_; lean_object* v___x_2978_; uint8_t v___x_2979_; 
v___x_2977_ = lean_unsigned_to_nat(1u);
v___x_2978_ = lean_nat_sub(v___x_2975_, v___x_2977_);
v___x_2979_ = lean_nat_dec_le(v___x_2937_, v___x_2978_);
if (v___x_2979_ == 0)
{
lean_inc(v___x_2978_);
v___y_2968_ = v___x_2978_;
v___y_2969_ = v___x_2975_;
v___y_2970_ = v___y_2974_;
v___y_2971_ = v___x_2978_;
goto v___jp_2967_;
}
else
{
v___y_2968_ = v___x_2978_;
v___y_2969_ = v___x_2975_;
v___y_2970_ = v___y_2974_;
v___y_2971_ = v___x_2937_;
goto v___jp_2967_;
}
}
else
{
v___y_2942_ = v___y_2974_;
goto v___jp_2941_;
}
}
}
else
{
lean_object* v_a_2988_; lean_object* v___x_2990_; uint8_t v_isShared_2991_; uint8_t v_isSharedCheck_2995_; 
v_a_2988_ = lean_ctor_get(v___x_2939_, 0);
v_isSharedCheck_2995_ = !lean_is_exclusive(v___x_2939_);
if (v_isSharedCheck_2995_ == 0)
{
v___x_2990_ = v___x_2939_;
v_isShared_2991_ = v_isSharedCheck_2995_;
goto v_resetjp_2989_;
}
else
{
lean_inc(v_a_2988_);
lean_dec(v___x_2939_);
v___x_2990_ = lean_box(0);
v_isShared_2991_ = v_isSharedCheck_2995_;
goto v_resetjp_2989_;
}
v_resetjp_2989_:
{
lean_object* v___x_2993_; 
if (v_isShared_2991_ == 0)
{
v___x_2993_ = v___x_2990_;
goto v_reusejp_2992_;
}
else
{
lean_object* v_reuseFailAlloc_2994_; 
v_reuseFailAlloc_2994_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2994_, 0, v_a_2988_);
v___x_2993_ = v_reuseFailAlloc_2994_;
goto v_reusejp_2992_;
}
v_reusejp_2992_:
{
return v___x_2993_;
}
}
}
}
else
{
lean_object* v___x_2996_; lean_object* v___x_2998_; 
lean_dec(v_a_2932_);
v___x_2996_ = lean_box(0);
if (v_isShared_2935_ == 0)
{
lean_ctor_set(v___x_2934_, 0, v___x_2996_);
v___x_2998_ = v___x_2934_;
goto v_reusejp_2997_;
}
else
{
lean_object* v_reuseFailAlloc_2999_; 
v_reuseFailAlloc_2999_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2999_, 0, v___x_2996_);
v___x_2998_ = v_reuseFailAlloc_2999_;
goto v_reusejp_2997_;
}
v_reusejp_2997_:
{
return v___x_2998_;
}
}
}
}
else
{
goto v___jp_2921_;
}
}
v___jp_2921_:
{
lean_object* v___x_2922_; lean_object* v___x_2923_; 
v___x_2922_ = lean_box(0);
v___x_2923_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2923_, 0, v___x_2922_);
return v___x_2923_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___at___00main_spec__11___boxed(lean_object* v___y_3001_, lean_object* v___y_3002_, lean_object* v___y_3003_){
_start:
{
lean_object* v_res_3004_; 
v_res_3004_ = l_Lean_addTraceAsMessages___at___00main_spec__11(v___y_3001_, v___y_3002_);
lean_dec(v___y_3002_);
lean_dec_ref(v___y_3001_);
return v_res_3004_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__12(lean_object* v_as_3005_, size_t v_sz_3006_, size_t v_i_3007_, lean_object* v_b_3008_, lean_object* v___y_3009_, lean_object* v___y_3010_){
_start:
{
uint8_t v___x_3012_; 
v___x_3012_ = lean_usize_dec_lt(v_i_3007_, v_sz_3006_);
if (v___x_3012_ == 0)
{
lean_object* v___x_3013_; 
v___x_3013_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3013_, 0, v_b_3008_);
return v___x_3013_;
}
else
{
lean_object* v___x_3014_; lean_object* v_a_3015_; lean_object* v___x_3016_; lean_object* v___x_3017_; 
v___x_3014_ = lean_box(0);
v_a_3015_ = lean_array_uget_borrowed(v_as_3005_, v_i_3007_);
v___x_3016_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_3009_);
lean_inc(v_a_3015_);
v___x_3017_ = l_Lean_Compiler_LCNF_resumeCompilation(v_a_3015_, v___x_3016_, v___y_3009_, v___y_3010_);
if (lean_ptr_tag(v___x_3017_) == 0)
{
lean_object* v___x_3018_; 
lean_dec_ref_known(v___x_3017_, 1);
v___x_3018_ = l_Lean_addTraceAsMessages___at___00main_spec__11(v___y_3009_, v___y_3010_);
if (lean_ptr_tag(v___x_3018_) == 0)
{
size_t v___x_3019_; size_t v___x_3020_; 
lean_dec_ref_known(v___x_3018_, 1);
v___x_3019_ = ((size_t)1ULL);
v___x_3020_ = lean_usize_add(v_i_3007_, v___x_3019_);
v_i_3007_ = v___x_3020_;
v_b_3008_ = v___x_3014_;
goto _start;
}
else
{
return v___x_3018_;
}
}
else
{
lean_object* v_a_3022_; lean_object* v___x_3023_; 
v_a_3022_ = lean_ctor_get(v___x_3017_, 0);
lean_inc(v_a_3022_);
lean_dec_ref_known(v___x_3017_, 1);
v___x_3023_ = l_Lean_addTraceAsMessages___at___00main_spec__11(v___y_3009_, v___y_3010_);
if (lean_ptr_tag(v___x_3023_) == 0)
{
lean_object* v___x_3025_; uint8_t v_isShared_3026_; uint8_t v_isSharedCheck_3030_; 
v_isSharedCheck_3030_ = !lean_is_exclusive(v___x_3023_);
if (v_isSharedCheck_3030_ == 0)
{
lean_object* v_unused_3031_; 
v_unused_3031_ = lean_ctor_get(v___x_3023_, 0);
lean_dec(v_unused_3031_);
v___x_3025_ = v___x_3023_;
v_isShared_3026_ = v_isSharedCheck_3030_;
goto v_resetjp_3024_;
}
else
{
lean_dec(v___x_3023_);
v___x_3025_ = lean_box(0);
v_isShared_3026_ = v_isSharedCheck_3030_;
goto v_resetjp_3024_;
}
v_resetjp_3024_:
{
lean_object* v___x_3028_; 
if (v_isShared_3026_ == 0)
{
lean_ctor_set_tag(v___x_3025_, 1);
lean_ctor_set(v___x_3025_, 0, v_a_3022_);
v___x_3028_ = v___x_3025_;
goto v_reusejp_3027_;
}
else
{
lean_object* v_reuseFailAlloc_3029_; 
v_reuseFailAlloc_3029_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3029_, 0, v_a_3022_);
v___x_3028_ = v_reuseFailAlloc_3029_;
goto v_reusejp_3027_;
}
v_reusejp_3027_:
{
return v___x_3028_;
}
}
}
else
{
lean_dec(v_a_3022_);
return v___x_3023_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__12___boxed(lean_object* v_as_3032_, lean_object* v_sz_3033_, lean_object* v_i_3034_, lean_object* v_b_3035_, lean_object* v___y_3036_, lean_object* v___y_3037_, lean_object* v___y_3038_){
_start:
{
size_t v_sz_boxed_3039_; size_t v_i_boxed_3040_; lean_object* v_res_3041_; 
v_sz_boxed_3039_ = lean_unbox_usize(v_sz_3033_);
lean_dec(v_sz_3033_);
v_i_boxed_3040_ = lean_unbox_usize(v_i_3034_);
lean_dec(v_i_3034_);
v_res_3041_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__12(v_as_3032_, v_sz_boxed_3039_, v_i_boxed_3040_, v_b_3035_, v___y_3036_, v___y_3037_);
lean_dec(v___y_3037_);
lean_dec_ref(v___y_3036_);
lean_dec_ref(v_as_3032_);
return v_res_3041_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__14(lean_object* v_as_3042_, size_t v_sz_3043_, size_t v_i_3044_, lean_object* v_b_3045_, lean_object* v___y_3046_, lean_object* v___y_3047_){
_start:
{
uint8_t v___x_3049_; 
v___x_3049_ = lean_usize_dec_lt(v_i_3044_, v_sz_3043_);
if (v___x_3049_ == 0)
{
lean_object* v___x_3050_; 
v___x_3050_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3050_, 0, v_b_3045_);
return v___x_3050_;
}
else
{
lean_object* v_a_3051_; lean_object* v_declNames_3052_; lean_object* v___x_3053_; size_t v_sz_3054_; size_t v___x_3055_; lean_object* v___x_3056_; 
v_a_3051_ = lean_array_uget_borrowed(v_as_3042_, v_i_3044_);
v_declNames_3052_ = lean_ctor_get(v_a_3051_, 0);
v___x_3053_ = lean_box(0);
v_sz_3054_ = lean_array_size(v_declNames_3052_);
v___x_3055_ = ((size_t)0ULL);
v___x_3056_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__12(v_declNames_3052_, v_sz_3054_, v___x_3055_, v___x_3053_, v___y_3046_, v___y_3047_);
if (lean_ptr_tag(v___x_3056_) == 0)
{
lean_object* v___x_3057_; 
lean_dec_ref_known(v___x_3056_, 1);
v___x_3057_ = l_Lean_Core_getAndEmptyMessageLog___redArg(v___y_3047_);
if (lean_ptr_tag(v___x_3057_) == 0)
{
lean_object* v_a_3058_; lean_object* v_unreported_3059_; lean_object* v___x_3060_; 
v_a_3058_ = lean_ctor_get(v___x_3057_, 0);
lean_inc(v_a_3058_);
lean_dec_ref_known(v___x_3057_, 1);
v_unreported_3059_ = lean_ctor_get(v_a_3058_, 1);
lean_inc_ref(v_unreported_3059_);
lean_dec(v_a_3058_);
v___x_3060_ = l_Lean_PersistentArray_forIn___at___00main_spec__13(v_unreported_3059_, v___x_3053_, v___y_3046_, v___y_3047_);
lean_dec_ref(v_unreported_3059_);
if (lean_ptr_tag(v___x_3060_) == 0)
{
size_t v___x_3061_; size_t v___x_3062_; 
lean_dec_ref_known(v___x_3060_, 1);
v___x_3061_ = ((size_t)1ULL);
v___x_3062_ = lean_usize_add(v_i_3044_, v___x_3061_);
v_i_3044_ = v___x_3062_;
v_b_3045_ = v___x_3053_;
goto _start;
}
else
{
return v___x_3060_;
}
}
else
{
lean_object* v_a_3064_; lean_object* v___x_3066_; uint8_t v_isShared_3067_; uint8_t v_isSharedCheck_3071_; 
v_a_3064_ = lean_ctor_get(v___x_3057_, 0);
v_isSharedCheck_3071_ = !lean_is_exclusive(v___x_3057_);
if (v_isSharedCheck_3071_ == 0)
{
v___x_3066_ = v___x_3057_;
v_isShared_3067_ = v_isSharedCheck_3071_;
goto v_resetjp_3065_;
}
else
{
lean_inc(v_a_3064_);
lean_dec(v___x_3057_);
v___x_3066_ = lean_box(0);
v_isShared_3067_ = v_isSharedCheck_3071_;
goto v_resetjp_3065_;
}
v_resetjp_3065_:
{
lean_object* v___x_3069_; 
if (v_isShared_3067_ == 0)
{
v___x_3069_ = v___x_3066_;
goto v_reusejp_3068_;
}
else
{
lean_object* v_reuseFailAlloc_3070_; 
v_reuseFailAlloc_3070_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3070_, 0, v_a_3064_);
v___x_3069_ = v_reuseFailAlloc_3070_;
goto v_reusejp_3068_;
}
v_reusejp_3068_:
{
return v___x_3069_;
}
}
}
}
else
{
return v___x_3056_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__14___boxed(lean_object* v_as_3072_, lean_object* v_sz_3073_, lean_object* v_i_3074_, lean_object* v_b_3075_, lean_object* v___y_3076_, lean_object* v___y_3077_, lean_object* v___y_3078_){
_start:
{
size_t v_sz_boxed_3079_; size_t v_i_boxed_3080_; lean_object* v_res_3081_; 
v_sz_boxed_3079_ = lean_unbox_usize(v_sz_3073_);
lean_dec(v_sz_3073_);
v_i_boxed_3080_ = lean_unbox_usize(v_i_3074_);
lean_dec(v_i_3074_);
v_res_3081_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__14(v_as_3072_, v_sz_boxed_3079_, v_i_boxed_3080_, v_b_3075_, v___y_3076_, v___y_3077_);
lean_dec(v___y_3077_);
lean_dec_ref(v___y_3076_);
lean_dec_ref(v_as_3072_);
return v_res_3081_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__20___lam__0(lean_object* v_addEntryFn_3082_, lean_object* v___x_3083_, lean_object* v_s_3084_){
_start:
{
lean_object* v_importedEntries_3085_; lean_object* v_state_3086_; lean_object* v___x_3088_; uint8_t v_isShared_3089_; uint8_t v_isSharedCheck_3094_; 
v_importedEntries_3085_ = lean_ctor_get(v_s_3084_, 0);
v_state_3086_ = lean_ctor_get(v_s_3084_, 1);
v_isSharedCheck_3094_ = !lean_is_exclusive(v_s_3084_);
if (v_isSharedCheck_3094_ == 0)
{
v___x_3088_ = v_s_3084_;
v_isShared_3089_ = v_isSharedCheck_3094_;
goto v_resetjp_3087_;
}
else
{
lean_inc(v_state_3086_);
lean_inc(v_importedEntries_3085_);
lean_dec(v_s_3084_);
v___x_3088_ = lean_box(0);
v_isShared_3089_ = v_isSharedCheck_3094_;
goto v_resetjp_3087_;
}
v_resetjp_3087_:
{
lean_object* v_state_3090_; lean_object* v___x_3092_; 
v_state_3090_ = lean_apply_2(v_addEntryFn_3082_, v_state_3086_, v___x_3083_);
if (v_isShared_3089_ == 0)
{
lean_ctor_set(v___x_3088_, 1, v_state_3090_);
v___x_3092_ = v___x_3088_;
goto v_reusejp_3091_;
}
else
{
lean_object* v_reuseFailAlloc_3093_; 
v_reuseFailAlloc_3093_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3093_, 0, v_importedEntries_3085_);
lean_ctor_set(v_reuseFailAlloc_3093_, 1, v_state_3090_);
v___x_3092_ = v_reuseFailAlloc_3093_;
goto v_reusejp_3091_;
}
v_reusejp_3091_:
{
return v___x_3092_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__20(lean_object* v_as_3095_, size_t v_i_3096_, size_t v_stop_3097_, lean_object* v_b_3098_){
_start:
{
lean_object* v___y_3100_; uint8_t v___x_3104_; 
v___x_3104_ = lean_usize_dec_eq(v_i_3096_, v_stop_3097_);
if (v___x_3104_ == 0)
{
lean_object* v___x_3105_; lean_object* v_toEnvExtension_3106_; lean_object* v_addEntryFn_3107_; lean_object* v_asyncMode_3108_; uint8_t v_logWrites_3109_; lean_object* v___x_3110_; lean_object* v___x_3111_; lean_object* v___f_3112_; uint8_t v___x_3113_; 
v___x_3105_ = l_Lean_Compiler_LCNF_impureSigExt;
v_toEnvExtension_3106_ = lean_ctor_get(v___x_3105_, 0);
v_addEntryFn_3107_ = lean_ctor_get(v___x_3105_, 3);
v_asyncMode_3108_ = lean_ctor_get(v_toEnvExtension_3106_, 2);
v_logWrites_3109_ = lean_ctor_get_uint8(v_toEnvExtension_3106_, sizeof(void*)*6);
v___x_3110_ = lean_box(0);
v___x_3111_ = lean_array_uget_borrowed(v_as_3095_, v_i_3096_);
lean_inc(v___x_3111_);
lean_inc(v_addEntryFn_3107_);
v___f_3112_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__20___lam__0), 3, 2);
lean_closure_set(v___f_3112_, 0, v_addEntryFn_3107_);
lean_closure_set(v___f_3112_, 1, v___x_3111_);
v___x_3113_ = 1;
if (v_logWrites_3109_ == 0)
{
lean_object* v___x_3114_; 
lean_inc_ref(v_toEnvExtension_3106_);
v___x_3114_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore___redArg(v_toEnvExtension_3106_, v_b_3098_, v___f_3112_, v_asyncMode_3108_, v___x_3110_, v___x_3113_);
v___y_3100_ = v___x_3114_;
goto v___jp_3099_;
}
else
{
lean_object* v___x_3115_; lean_object* v___x_3116_; 
lean_inc_ref_n(v_toEnvExtension_3106_, 2);
v___x_3115_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite___redArg(v_toEnvExtension_3106_, v_b_3098_);
lean_dec_ref(v_b_3098_);
v___x_3116_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore___redArg(v_toEnvExtension_3106_, v___x_3115_, v___f_3112_, v_asyncMode_3108_, v___x_3110_, v___x_3113_);
v___y_3100_ = v___x_3116_;
goto v___jp_3099_;
}
}
else
{
return v_b_3098_;
}
v___jp_3099_:
{
size_t v___x_3101_; size_t v___x_3102_; 
v___x_3101_ = ((size_t)1ULL);
v___x_3102_ = lean_usize_add(v_i_3096_, v___x_3101_);
v_i_3096_ = v___x_3102_;
v_b_3098_ = v___y_3100_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__20___boxed(lean_object* v_as_3117_, lean_object* v_i_3118_, lean_object* v_stop_3119_, lean_object* v_b_3120_){
_start:
{
size_t v_i_boxed_3121_; size_t v_stop_boxed_3122_; lean_object* v_res_3123_; 
v_i_boxed_3121_ = lean_unbox_usize(v_i_3118_);
lean_dec(v_i_3118_);
v_stop_boxed_3122_ = lean_unbox_usize(v_stop_3119_);
lean_dec(v_stop_3119_);
v_res_3123_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__20(v_as_3117_, v_i_boxed_3121_, v_stop_boxed_3122_, v_b_3120_);
lean_dec_ref(v_as_3117_);
return v_res_3123_;
}
}
static lean_object* _init_l_main___closed__1(void){
_start:
{
lean_object* v___x_3125_; 
v___x_3125_ = l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___redArg();
return v___x_3125_;
}
}
static lean_object* _init_l_main___closed__2(void){
_start:
{
lean_object* v___x_3126_; lean_object* v___x_3127_; 
v___x_3126_ = l_Lean_instInhabitedClassState_default;
v___x_3127_ = lean_thunk_pure(v___x_3126_);
return v___x_3127_;
}
}
static lean_object* _init_l_main___closed__3(void){
_start:
{
lean_object* v___x_3128_; lean_object* v___x_3129_; lean_object* v___x_3130_; 
v___x_3128_ = lean_obj_once(&l_main___closed__2, &l_main___closed__2_once, _init_l_main___closed__2);
v___x_3129_ = lean_box(0);
v___x_3130_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3130_, 0, v___x_3129_);
lean_ctor_set(v___x_3130_, 1, v___x_3128_);
return v___x_3130_;
}
}
static lean_object* _init_l_main___closed__4(void){
_start:
{
lean_object* v___x_3131_; lean_object* v___x_3132_; 
v___x_3131_ = l_Lean_Meta_Match_Extension_instInhabitedState;
v___x_3132_ = lean_thunk_pure(v___x_3131_);
return v___x_3132_;
}
}
static lean_object* _init_l_main___closed__5(void){
_start:
{
lean_object* v___x_3133_; lean_object* v___x_3134_; lean_object* v___x_3135_; 
v___x_3133_ = lean_obj_once(&l_main___closed__4, &l_main___closed__4_once, _init_l_main___closed__4);
v___x_3134_ = lean_box(0);
v___x_3135_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3135_, 0, v___x_3134_);
lean_ctor_set(v___x_3135_, 1, v___x_3133_);
return v___x_3135_;
}
}
static lean_object* _init_l_main___closed__6(void){
_start:
{
lean_object* v___x_3136_; 
v___x_3136_ = l_Lean_PersistentHashMap_instInhabited___redArg();
return v___x_3136_;
}
}
static lean_object* _init_l_main___closed__7(void){
_start:
{
lean_object* v___x_3137_; lean_object* v___x_3138_; 
v___x_3137_ = lean_obj_once(&l_main___closed__6, &l_main___closed__6_once, _init_l_main___closed__6);
v___x_3138_ = lean_thunk_pure(v___x_3137_);
return v___x_3138_;
}
}
static lean_object* _init_l_main___closed__8(void){
_start:
{
lean_object* v___x_3139_; lean_object* v___x_3140_; lean_object* v___x_3141_; 
v___x_3139_ = lean_obj_once(&l_main___closed__7, &l_main___closed__7_once, _init_l_main___closed__7);
v___x_3140_ = lean_box(0);
v___x_3141_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3141_, 0, v___x_3140_);
lean_ctor_set(v___x_3141_, 1, v___x_3139_);
return v___x_3141_;
}
}
static lean_object* _init_l_main___closed__9(void){
_start:
{
lean_object* v___x_3142_; lean_object* v___x_3143_; 
v___x_3142_ = lean_obj_once(&l_main___closed__8, &l_main___closed__8_once, _init_l_main___closed__8);
v___x_3143_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_3142_);
return v___x_3143_;
}
}
static lean_object* _init_l_main___closed__10(void){
_start:
{
lean_object* v___x_3144_; 
v___x_3144_ = l_Array_instInhabited___redArg();
return v___x_3144_;
}
}
static lean_object* _init_l_main___closed__11(void){
_start:
{
lean_object* v___x_3145_; lean_object* v___x_3146_; 
v___x_3145_ = lean_box(1);
v___x_3146_ = lean_thunk_pure(v___x_3145_);
return v___x_3146_;
}
}
static lean_object* _init_l_main___closed__12(void){
_start:
{
lean_object* v___x_3147_; lean_object* v___x_3148_; lean_object* v___x_3149_; 
v___x_3147_ = lean_obj_once(&l_main___closed__11, &l_main___closed__11_once, _init_l_main___closed__11);
v___x_3148_ = lean_box(0);
v___x_3149_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3149_, 0, v___x_3148_);
lean_ctor_set(v___x_3149_, 1, v___x_3147_);
return v___x_3149_;
}
}
static lean_object* _init_l_main___closed__21(void){
_start:
{
lean_object* v___x_3159_; lean_object* v___x_3160_; lean_object* v___x_3161_; lean_object* v___x_3162_; lean_object* v___x_3163_; lean_object* v___x_3164_; 
v___x_3159_ = ((lean_object*)(l_main___closed__20));
v___x_3160_ = lean_unsigned_to_nat(27u);
v___x_3161_ = lean_unsigned_to_nat(160u);
v___x_3162_ = ((lean_object*)(l_main___closed__19));
v___x_3163_ = ((lean_object*)(l_main___closed__18));
v___x_3164_ = l_mkPanicMessageWithDecl(v___x_3163_, v___x_3162_, v___x_3161_, v___x_3160_, v___x_3159_);
return v___x_3164_;
}
}
static lean_object* _init_l_main___closed__23(void){
_start:
{
lean_object* v___x_3166_; lean_object* v___x_3167_; lean_object* v___x_3168_; lean_object* v___x_3169_; lean_object* v___x_3170_; lean_object* v___x_3171_; 
v___x_3166_ = ((lean_object*)(l_main___closed__20));
v___x_3167_ = lean_unsigned_to_nat(51u);
v___x_3168_ = lean_unsigned_to_nat(133u);
v___x_3169_ = ((lean_object*)(l_main___closed__19));
v___x_3170_ = ((lean_object*)(l_main___closed__18));
v___x_3171_ = l_mkPanicMessageWithDecl(v___x_3170_, v___x_3169_, v___x_3168_, v___x_3167_, v___x_3166_);
return v___x_3171_;
}
}
static lean_object* _init_l_main___closed__24(void){
_start:
{
lean_object* v___x_3172_; lean_object* v___x_3173_; lean_object* v___x_3174_; 
v___x_3172_ = lean_unsigned_to_nat(1u);
v___x_3173_ = l_Lean_firstFrontendMacroScope;
v___x_3174_ = lean_nat_add(v___x_3173_, v___x_3172_);
return v___x_3174_;
}
}
static lean_object* _init_l_main___closed__28(void){
_start:
{
lean_object* v___x_3181_; uint64_t v___x_3182_; lean_object* v___x_3183_; 
v___x_3181_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__1);
v___x_3182_ = 0ULL;
v___x_3183_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_3183_, 0, v___x_3181_);
lean_ctor_set_uint64(v___x_3183_, sizeof(void*)*1, v___x_3182_);
return v___x_3183_;
}
}
static lean_object* _init_l_main___closed__29(void){
_start:
{
lean_object* v___x_3184_; lean_object* v___x_3185_; 
v___x_3184_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__48_spec__61___closed__0);
v___x_3185_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3185_, 0, v___x_3184_);
return v___x_3185_;
}
}
static lean_object* _init_l_main___closed__30(void){
_start:
{
lean_object* v___x_3186_; lean_object* v___x_3187_; 
v___x_3186_ = lean_obj_once(&l_main___closed__29, &l_main___closed__29_once, _init_l_main___closed__29);
v___x_3187_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3187_, 0, v___x_3186_);
lean_ctor_set(v___x_3187_, 1, v___x_3186_);
return v___x_3187_;
}
}
static lean_object* _init_l_main___closed__32(void){
_start:
{
lean_object* v___x_3190_; lean_object* v___x_3191_; lean_object* v___x_3192_; lean_object* v___x_3193_; 
v___x_3190_ = lean_unsigned_to_nat(0u);
v___x_3191_ = l_Lean_Options_empty;
v___x_3192_ = ((lean_object*)(l_main___closed__31));
v___x_3193_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_3193_, 0, v___x_3192_);
lean_ctor_set(v___x_3193_, 1, v___x_3191_);
lean_ctor_set(v___x_3193_, 2, v___x_3192_);
lean_ctor_set(v___x_3193_, 3, v___x_3190_);
lean_ctor_set(v___x_3193_, 4, v___x_3190_);
lean_ctor_set(v___x_3193_, 5, v___x_3190_);
lean_ctor_set(v___x_3193_, 6, v___x_3192_);
lean_ctor_set(v___x_3193_, 7, v___x_3192_);
return v___x_3193_;
}
}
static lean_object* _init_l_main___closed__33(void){
_start:
{
lean_object* v___x_3194_; lean_object* v___x_3195_; lean_object* v___x_3196_; 
v___x_3194_ = l_Lean_NameSet_empty;
v___x_3195_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__1);
v___x_3196_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3196_, 0, v___x_3195_);
lean_ctor_set(v___x_3196_, 1, v___x_3195_);
lean_ctor_set(v___x_3196_, 2, v___x_3194_);
return v___x_3196_;
}
}
static lean_object* _init_l_main___closed__34(void){
_start:
{
lean_object* v___x_3197_; lean_object* v___x_3198_; uint8_t v___x_3199_; lean_object* v___x_3200_; 
v___x_3197_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__1);
v___x_3198_ = lean_obj_once(&l_main___closed__29, &l_main___closed__29_once, _init_l_main___closed__29);
v___x_3199_ = 1;
v___x_3200_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_3200_, 0, v___x_3198_);
lean_ctor_set(v___x_3200_, 1, v___x_3198_);
lean_ctor_set(v___x_3200_, 2, v___x_3197_);
lean_ctor_set_uint8(v___x_3200_, sizeof(void*)*3, v___x_3199_);
return v___x_3200_;
}
}
static uint8_t _init_l_main___closed__38(void){
_start:
{
uint8_t v___x_3205_; uint8_t v___x_3206_; uint8_t v___x_3207_; 
v___x_3205_ = 2;
v___x_3206_ = 0;
v___x_3207_ = l_Lean_instOrdOLeanLevel_ord(v___x_3206_, v___x_3205_);
return v___x_3207_;
}
}
static lean_object* _init_l_main___boxed__const__1(void){
_start:
{
uint32_t v___x_3208_; lean_object* v___x_3209_; 
v___x_3208_ = 1;
v___x_3209_ = lean_box_uint32(v___x_3208_);
return v___x_3209_;
}
}
static lean_object* _init_l_main___boxed__const__2(void){
_start:
{
uint32_t v___x_3210_; lean_object* v___x_3211_; 
v___x_3210_ = 0;
v___x_3211_ = lean_box_uint32(v___x_3210_);
return v___x_3211_;
}
}
LEAN_EXPORT lean_object* _lean_main(lean_object* v_args_3212_){
_start:
{
if (lean_obj_tag(v_args_3212_) == 1)
{
lean_object* v_tail_3237_; 
v_tail_3237_ = lean_ctor_get(v_args_3212_, 1);
lean_inc(v_tail_3237_);
if (lean_obj_tag(v_tail_3237_) == 1)
{
lean_object* v_tail_3238_; 
v_tail_3238_ = lean_ctor_get(v_tail_3237_, 1);
lean_inc(v_tail_3238_);
if (lean_obj_tag(v_tail_3238_) == 1)
{
lean_object* v_head_3239_; lean_object* v___x_3241_; uint8_t v_isShared_3242_; uint8_t v_isSharedCheck_3928_; 
v_head_3239_ = lean_ctor_get(v_args_3212_, 0);
v_isSharedCheck_3928_ = !lean_is_exclusive(v_args_3212_);
if (v_isSharedCheck_3928_ == 0)
{
lean_object* v_unused_3929_; 
v_unused_3929_ = lean_ctor_get(v_args_3212_, 1);
lean_dec(v_unused_3929_);
v___x_3241_ = v_args_3212_;
v_isShared_3242_ = v_isSharedCheck_3928_;
goto v_resetjp_3240_;
}
else
{
lean_inc(v_head_3239_);
lean_dec(v_args_3212_);
v___x_3241_ = lean_box(0);
v_isShared_3242_ = v_isSharedCheck_3928_;
goto v_resetjp_3240_;
}
v_resetjp_3240_:
{
lean_object* v_head_3243_; lean_object* v___x_3245_; uint8_t v_isShared_3246_; uint8_t v_isSharedCheck_3926_; 
v_head_3243_ = lean_ctor_get(v_tail_3237_, 0);
v_isSharedCheck_3926_ = !lean_is_exclusive(v_tail_3237_);
if (v_isSharedCheck_3926_ == 0)
{
lean_object* v_unused_3927_; 
v_unused_3927_ = lean_ctor_get(v_tail_3237_, 1);
lean_dec(v_unused_3927_);
v___x_3245_ = v_tail_3237_;
v_isShared_3246_ = v_isSharedCheck_3926_;
goto v_resetjp_3244_;
}
else
{
lean_inc(v_head_3243_);
lean_dec(v_tail_3237_);
v___x_3245_ = lean_box(0);
v_isShared_3246_ = v_isSharedCheck_3926_;
goto v_resetjp_3244_;
}
v_resetjp_3244_:
{
lean_object* v_head_3247_; lean_object* v_tail_3248_; lean_object* v___x_3250_; uint8_t v_isShared_3251_; uint8_t v_isSharedCheck_3925_; 
v_head_3247_ = lean_ctor_get(v_tail_3238_, 0);
v_tail_3248_ = lean_ctor_get(v_tail_3238_, 1);
v_isSharedCheck_3925_ = !lean_is_exclusive(v_tail_3238_);
if (v_isSharedCheck_3925_ == 0)
{
v___x_3250_ = v_tail_3238_;
v_isShared_3251_ = v_isSharedCheck_3925_;
goto v_resetjp_3249_;
}
else
{
lean_inc(v_tail_3248_);
lean_inc(v_head_3247_);
lean_dec(v_tail_3238_);
v___x_3250_ = lean_box(0);
v_isShared_3251_ = v_isSharedCheck_3925_;
goto v_resetjp_3249_;
}
v_resetjp_3249_:
{
lean_object* v___x_3252_; lean_object* v___x_3253_; lean_object* v___x_3254_; lean_object* v___x_3255_; lean_object* v___x_3256_; lean_object* v___x_3257_; lean_object* v___x_3258_; lean_object* v___x_3259_; lean_object* v___x_3260_; lean_object* v___x_3261_; 
v___x_3252_ = lean_obj_once(&l_main___closed__1, &l_main___closed__1_once, _init_l_main___closed__1);
v___x_3253_ = lean_box(0);
v___x_3254_ = lean_obj_once(&l_main___closed__3, &l_main___closed__3_once, _init_l_main___closed__3);
v___x_3255_ = lean_obj_once(&l_main___closed__5, &l_main___closed__5_once, _init_l_main___closed__5);
v___x_3256_ = lean_obj_once(&l_main___closed__6, &l_main___closed__6_once, _init_l_main___closed__6);
v___x_3257_ = lean_obj_once(&l_main___closed__9, &l_main___closed__9_once, _init_l_main___closed__9);
v___x_3258_ = lean_obj_once(&l_main___closed__10, &l_main___closed__10_once, _init_l_main___closed__10);
v___x_3259_ = lean_box(1);
v___x_3260_ = lean_obj_once(&l_main___closed__12, &l_main___closed__12_once, _init_l_main___closed__12);
v___x_3261_ = l_Lean_ModuleSetup_load(v_head_3239_);
lean_dec(v_head_3239_);
if (lean_ptr_tag(v___x_3261_) == 0)
{
lean_object* v_a_3262_; lean_object* v_name_3263_; lean_object* v_package_x3f_3264_; lean_object* v_importArts_3265_; lean_object* v_options_3266_; lean_object* v___f_3267_; uint8_t v___x_3268_; lean_object* v___x_3269_; lean_object* v___x_3270_; lean_object* v___x_3272_; 
v_a_3262_ = lean_ctor_get(v___x_3261_, 0);
lean_inc(v_a_3262_);
lean_dec_ref_known(v___x_3261_, 1);
v_name_3263_ = lean_ctor_get(v_a_3262_, 0);
lean_inc(v_name_3263_);
v_package_x3f_3264_ = lean_ctor_get(v_a_3262_, 1);
lean_inc(v_package_x3f_3264_);
v_importArts_3265_ = lean_ctor_get(v_a_3262_, 3);
lean_inc(v_importArts_3265_);
v_options_3266_ = lean_ctor_get(v_a_3262_, 6);
lean_inc(v_options_3266_);
lean_dec(v_a_3262_);
v___f_3267_ = lean_alloc_closure((void*)(l_main___lam__0), 2, 1);
lean_closure_set(v___f_3267_, 0, v_package_x3f_3264_);
v___x_3268_ = 0;
v___x_3269_ = l_Lean_LeanOptions_toOptions(v_options_3266_);
v___x_3270_ = lean_box(v___x_3268_);
if (v_isShared_3251_ == 0)
{
lean_ctor_set_tag(v___x_3250_, 0);
lean_ctor_set(v___x_3250_, 1, v___x_3269_);
lean_ctor_set(v___x_3250_, 0, v___x_3270_);
v___x_3272_ = v___x_3250_;
goto v_reusejp_3271_;
}
else
{
lean_object* v_reuseFailAlloc_3916_; 
v_reuseFailAlloc_3916_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3916_, 0, v___x_3270_);
lean_ctor_set(v_reuseFailAlloc_3916_, 1, v___x_3269_);
v___x_3272_ = v_reuseFailAlloc_3916_;
goto v_reusejp_3271_;
}
v_reusejp_3271_:
{
lean_object* v___x_3273_; 
v___x_3273_ = l_List_forIn_x27_loop___at___00main_spec__2___redArg(v_tail_3248_, v___x_3272_);
lean_dec(v_tail_3248_);
if (lean_ptr_tag(v___x_3273_) == 0)
{
lean_object* v_a_3274_; lean_object* v_fst_3275_; lean_object* v_snd_3276_; lean_object* v___x_3278_; uint8_t v_isShared_3279_; uint8_t v_isSharedCheck_3907_; 
v_a_3274_ = lean_ctor_get(v___x_3273_, 0);
lean_inc(v_a_3274_);
lean_dec_ref_known(v___x_3273_, 1);
v_fst_3275_ = lean_ctor_get(v_a_3274_, 0);
v_snd_3276_ = lean_ctor_get(v_a_3274_, 1);
v_isSharedCheck_3907_ = !lean_is_exclusive(v_a_3274_);
if (v_isSharedCheck_3907_ == 0)
{
v___x_3278_ = v_a_3274_;
v_isShared_3279_ = v_isSharedCheck_3907_;
goto v_resetjp_3277_;
}
else
{
lean_inc(v_snd_3276_);
lean_inc(v_fst_3275_);
lean_dec(v_a_3274_);
v___x_3278_ = lean_box(0);
v_isShared_3279_ = v_isSharedCheck_3907_;
goto v_resetjp_3277_;
}
v_resetjp_3277_:
{
lean_object* v___x_3280_; uint8_t v___x_3281_; lean_object* v___x_3282_; lean_object* v___x_3283_; lean_object* v___x_3284_; lean_object* v___x_3285_; uint8_t v___y_3287_; lean_object* v___y_3288_; lean_object* v___y_3289_; lean_object* v___y_3290_; lean_object* v___y_3291_; lean_object* v___y_3292_; lean_object* v___y_3293_; lean_object* v___y_3294_; uint8_t v___y_3295_; lean_object* v___y_3296_; lean_object* v___y_3297_; lean_object* v___y_3298_; lean_object* v___y_3299_; lean_object* v___y_3300_; lean_object* v___y_3301_; lean_object* v___y_3302_; lean_object* v___y_3303_; lean_object* v___y_3304_; lean_object* v___y_3305_; lean_object* v___y_3306_; lean_object* v___y_3307_; lean_object* v___y_3308_; uint8_t v___y_3447_; lean_object* v___y_3448_; lean_object* v___y_3449_; lean_object* v___y_3450_; lean_object* v___y_3451_; lean_object* v___y_3452_; lean_object* v___y_3453_; lean_object* v___y_3454_; lean_object* v___y_3455_; uint8_t v___y_3456_; lean_object* v___y_3457_; lean_object* v___y_3458_; lean_object* v___y_3459_; lean_object* v___y_3460_; lean_object* v___y_3461_; lean_object* v___y_3462_; lean_object* v___y_3463_; lean_object* v___y_3464_; lean_object* v___y_3465_; lean_object* v___y_3466_; lean_object* v___y_3467_; lean_object* v___y_3468_; lean_object* v___y_3469_; lean_object* v___y_3470_; lean_object* v_nextMacroScope_3471_; lean_object* v_ngen_3472_; lean_object* v_auxDeclNGen_3473_; lean_object* v_traceState_3474_; lean_object* v_recordedDeps_3475_; lean_object* v_messages_3476_; lean_object* v_infoState_3477_; lean_object* v_snapshotTasks_3478_; lean_object* v___y_3479_; lean_object* v___y_3480_; uint8_t v___y_3494_; lean_object* v___y_3495_; lean_object* v___y_3496_; lean_object* v___y_3497_; lean_object* v___y_3498_; lean_object* v___y_3499_; lean_object* v___y_3500_; lean_object* v___y_3501_; uint8_t v___y_3502_; lean_object* v___y_3503_; lean_object* v___y_3504_; lean_object* v___y_3505_; lean_object* v___y_3506_; lean_object* v___y_3507_; lean_object* v___y_3508_; lean_object* v___y_3509_; lean_object* v___y_3510_; lean_object* v___y_3511_; lean_object* v___y_3512_; lean_object* v___y_3513_; lean_object* v___y_3514_; lean_object* v___y_3515_; lean_object* v___y_3516_; uint16_t v___y_3517_; lean_object* v___y_3518_; lean_object* v_fileName_3519_; lean_object* v_fileMap_3520_; lean_object* v_currNamespace_3521_; lean_object* v_openDecls_3522_; lean_object* v_initHeartbeats_3523_; lean_object* v_maxHeartbeats_3524_; lean_object* v_quotContext_3525_; lean_object* v_currMacroScope_3526_; lean_object* v_cancelTk_x3f_3527_; lean_object* v_inheritedTraceOptions_3528_; lean_object* v_currRecDepth_3529_; lean_object* v_ref_3530_; uint8_t v_suppressElabErrors_3531_; uint8_t v_checkDeprecated_3532_; uint8_t v_isRecordingDeps_3533_; lean_object* v___y_3534_; uint8_t v___y_3557_; lean_object* v___y_3558_; lean_object* v___y_3559_; lean_object* v___y_3560_; lean_object* v___y_3561_; lean_object* v___y_3562_; lean_object* v___y_3563_; lean_object* v___y_3564_; lean_object* v___y_3565_; uint8_t v___y_3566_; lean_object* v___y_3567_; lean_object* v___y_3568_; lean_object* v___y_3569_; lean_object* v___y_3570_; uint8_t v___y_3571_; lean_object* v___y_3572_; lean_object* v___y_3573_; lean_object* v___y_3574_; lean_object* v___y_3575_; lean_object* v___y_3576_; lean_object* v___y_3577_; lean_object* v___y_3578_; lean_object* v___y_3579_; lean_object* v___y_3580_; lean_object* v___y_3581_; uint16_t v___y_3582_; lean_object* v___y_3583_; lean_object* v___x_3620_; 
v___x_3280_ = l_Lean_Compiler_compiler_inLeanIR;
v___x_3281_ = 1;
v___x_3282_ = l_Lean_Option_set___at___00main_spec__3(v_snd_3276_, v___x_3280_, v___x_3281_);
v___x_3283_ = l_Lean_maxHeartbeats;
v___x_3284_ = lean_unsigned_to_nat(0u);
v___x_3285_ = l_Lean_Option_set___at___00main_spec__5(v___x_3282_, v___x_3283_, v___x_3284_);
v___x_3620_ = lean_init_search_path();
if (lean_ptr_tag(v___x_3620_) == 0)
{
lean_object* v___x_3621_; lean_object* v___x_3622_; lean_object* v___x_3623_; lean_object* v___x_3624_; lean_object* v___x_3625_; uint8_t v___x_3626_; lean_object* v___y_3628_; lean_object* v___y_3629_; lean_object* v___y_3630_; lean_object* v___y_3631_; lean_object* v___y_3742_; uint8_t v___y_3743_; lean_object* v___y_3744_; lean_object* v___y_3745_; lean_object* v___y_3746_; lean_object* v___y_3747_; lean_object* v___y_3748_; lean_object* v___y_3749_; lean_object* v___y_3759_; lean_object* v___y_3760_; lean_object* v___y_3761_; lean_object* v___y_3762_; lean_object* v___y_3777_; lean_object* v___y_3778_; lean_object* v___y_3779_; lean_object* v___y_3780_; lean_object* v___y_3781_; lean_object* v___y_3782_; lean_object* v___y_3788_; lean_object* v___y_3789_; lean_object* v___y_3790_; lean_object* v___y_3791_; lean_object* v___y_3792_; lean_object* v___y_3799_; lean_object* v___y_3800_; uint8_t v___y_3871_; uint8_t v___x_3898_; 
lean_dec_ref_known(v___x_3620_, 1);
v___x_3621_ = ((lean_object*)(l_main___closed__22));
lean_inc(v_name_3263_);
v___x_3622_ = lean_alloc_ctor(0, 1, 3);
lean_ctor_set(v___x_3622_, 0, v_name_3263_);
lean_ctor_set_uint8(v___x_3622_, sizeof(void*)*1, v___x_3281_);
lean_ctor_set_uint8(v___x_3622_, sizeof(void*)*1 + 1, v___x_3281_);
lean_ctor_set_uint8(v___x_3622_, sizeof(void*)*1 + 2, v___x_3268_);
v___x_3623_ = lean_unsigned_to_nat(1u);
v___x_3624_ = lean_mk_empty_array_with_capacity(v___x_3623_);
v___x_3625_ = lean_array_push(v___x_3624_, v___x_3622_);
v___x_3626_ = 0;
v___x_3898_ = lean_uint8_once(&l_main___closed__38, &l_main___closed__38_once, _init_l_main___closed__38);
if (v___x_3898_ == 0)
{
v___y_3871_ = v___x_3281_;
goto v___jp_3870_;
}
else
{
v___y_3871_ = v___x_3268_;
goto v___jp_3870_;
}
v___jp_3627_:
{
lean_object* v___x_3632_; lean_object* v_moduleData_3633_; lean_object* v___x_3634_; uint8_t v___x_3635_; 
v___x_3632_ = l_Lean_Environment_header(v___y_3631_);
v_moduleData_3633_ = lean_ctor_get(v___x_3632_, 7);
lean_inc_ref(v_moduleData_3633_);
lean_dec_ref(v___x_3632_);
v___x_3634_ = lean_array_get_size(v_moduleData_3633_);
v___x_3635_ = lean_nat_dec_lt(v___y_3629_, v___x_3634_);
if (v___x_3635_ == 0)
{
lean_object* v___x_3636_; lean_object* v___x_3637_; 
lean_dec_ref(v_moduleData_3633_);
lean_dec_ref(v___y_3631_);
lean_dec(v___y_3630_);
lean_dec(v___y_3629_);
lean_dec(v___y_3628_);
lean_dec_ref(v___x_3285_);
lean_del_object(v___x_3278_);
lean_dec(v_fst_3275_);
lean_dec(v_name_3263_);
lean_dec(v_head_3247_);
lean_del_object(v___x_3245_);
lean_dec(v_head_3243_);
v___x_3636_ = lean_obj_once(&l_main___closed__23, &l_main___closed__23_once, _init_l_main___closed__23);
v___x_3637_ = l_panic___at___00main_spec__7(v___x_3636_);
return v___x_3637_;
}
else
{
lean_object* v_base_3638_; lean_object* v_private_3639_; lean_object* v_header_3640_; lean_object* v_serverBaseExts_3641_; lean_object* v_checked_3642_; lean_object* v_asyncConstsMap_3643_; lean_object* v_asyncCtx_x3f_3644_; lean_object* v_importRealizationCtx_x3f_3645_; lean_object* v_localRealizationCtxMap_3646_; lean_object* v_allRealizations_3647_; uint8_t v_isExporting_3648_; uint8_t v_isRecordingDeps_3649_; lean_object* v_synthCacheRaw_x3f_3650_; lean_object* v_declChangeLog_3651_; lean_object* v_recordingConstGen_3652_; lean_object* v_constAddedGens_3653_; lean_object* v_constGen_3654_; lean_object* v___x_3656_; uint8_t v_isShared_3657_; uint8_t v_isSharedCheck_3739_; 
v_base_3638_ = lean_ctor_get(v___y_3631_, 0);
lean_inc_ref(v_base_3638_);
v_private_3639_ = lean_ctor_get(v_base_3638_, 0);
lean_inc(v_private_3639_);
v_header_3640_ = lean_ctor_get(v_private_3639_, 7);
lean_inc_ref(v_header_3640_);
v_serverBaseExts_3641_ = lean_ctor_get(v___y_3631_, 1);
v_checked_3642_ = lean_ctor_get(v___y_3631_, 2);
v_asyncConstsMap_3643_ = lean_ctor_get(v___y_3631_, 3);
v_asyncCtx_x3f_3644_ = lean_ctor_get(v___y_3631_, 4);
v_importRealizationCtx_x3f_3645_ = lean_ctor_get(v___y_3631_, 5);
v_localRealizationCtxMap_3646_ = lean_ctor_get(v___y_3631_, 6);
v_allRealizations_3647_ = lean_ctor_get(v___y_3631_, 7);
v_isExporting_3648_ = lean_ctor_get_uint8(v___y_3631_, sizeof(void*)*13);
v_isRecordingDeps_3649_ = lean_ctor_get_uint8(v___y_3631_, sizeof(void*)*13 + 1);
v_synthCacheRaw_x3f_3650_ = lean_ctor_get(v___y_3631_, 8);
v_declChangeLog_3651_ = lean_ctor_get(v___y_3631_, 9);
v_recordingConstGen_3652_ = lean_ctor_get(v___y_3631_, 10);
v_constAddedGens_3653_ = lean_ctor_get(v___y_3631_, 11);
v_constGen_3654_ = lean_ctor_get(v___y_3631_, 12);
v_isSharedCheck_3739_ = !lean_is_exclusive(v___y_3631_);
if (v_isSharedCheck_3739_ == 0)
{
lean_object* v_unused_3740_; 
v_unused_3740_ = lean_ctor_get(v___y_3631_, 0);
lean_dec(v_unused_3740_);
v___x_3656_ = v___y_3631_;
v_isShared_3657_ = v_isSharedCheck_3739_;
goto v_resetjp_3655_;
}
else
{
lean_inc(v_constGen_3654_);
lean_inc(v_constAddedGens_3653_);
lean_inc(v_recordingConstGen_3652_);
lean_inc(v_declChangeLog_3651_);
lean_inc(v_synthCacheRaw_x3f_3650_);
lean_inc(v_allRealizations_3647_);
lean_inc(v_localRealizationCtxMap_3646_);
lean_inc(v_importRealizationCtx_x3f_3645_);
lean_inc(v_asyncCtx_x3f_3644_);
lean_inc(v_asyncConstsMap_3643_);
lean_inc(v_checked_3642_);
lean_inc(v_serverBaseExts_3641_);
lean_dec(v___y_3631_);
v___x_3656_ = lean_box(0);
v_isShared_3657_ = v_isSharedCheck_3739_;
goto v_resetjp_3655_;
}
v_resetjp_3655_:
{
lean_object* v_public_3658_; lean_object* v___x_3660_; uint8_t v_isShared_3661_; uint8_t v_isSharedCheck_3737_; 
v_public_3658_ = lean_ctor_get(v_base_3638_, 1);
v_isSharedCheck_3737_ = !lean_is_exclusive(v_base_3638_);
if (v_isSharedCheck_3737_ == 0)
{
lean_object* v_unused_3738_; 
v_unused_3738_ = lean_ctor_get(v_base_3638_, 0);
lean_dec(v_unused_3738_);
v___x_3660_ = v_base_3638_;
v_isShared_3661_ = v_isSharedCheck_3737_;
goto v_resetjp_3659_;
}
else
{
lean_inc(v_public_3658_);
lean_dec(v_base_3638_);
v___x_3660_ = lean_box(0);
v_isShared_3661_ = v_isSharedCheck_3737_;
goto v_resetjp_3659_;
}
v_resetjp_3659_:
{
lean_object* v_constants_3662_; uint8_t v_quotInit_3663_; lean_object* v_diagnostics_3664_; lean_object* v_importedExtraConsts_3665_; lean_object* v_extensions_3666_; lean_object* v_irBaseExts_3667_; lean_object* v_extGens_3668_; lean_object* v_trackedGen_3669_; lean_object* v___x_3671_; uint8_t v_isShared_3672_; uint8_t v_isSharedCheck_3735_; 
v_constants_3662_ = lean_ctor_get(v_private_3639_, 0);
v_quotInit_3663_ = lean_ctor_get_uint8(v_private_3639_, sizeof(void*)*8);
v_diagnostics_3664_ = lean_ctor_get(v_private_3639_, 1);
v_importedExtraConsts_3665_ = lean_ctor_get(v_private_3639_, 2);
v_extensions_3666_ = lean_ctor_get(v_private_3639_, 3);
v_irBaseExts_3667_ = lean_ctor_get(v_private_3639_, 4);
v_extGens_3668_ = lean_ctor_get(v_private_3639_, 5);
v_trackedGen_3669_ = lean_ctor_get(v_private_3639_, 6);
v_isSharedCheck_3735_ = !lean_is_exclusive(v_private_3639_);
if (v_isSharedCheck_3735_ == 0)
{
lean_object* v_unused_3736_; 
v_unused_3736_ = lean_ctor_get(v_private_3639_, 7);
lean_dec(v_unused_3736_);
v___x_3671_ = v_private_3639_;
v_isShared_3672_ = v_isSharedCheck_3735_;
goto v_resetjp_3670_;
}
else
{
lean_inc(v_trackedGen_3669_);
lean_inc(v_extGens_3668_);
lean_inc(v_irBaseExts_3667_);
lean_inc(v_extensions_3666_);
lean_inc(v_importedExtraConsts_3665_);
lean_inc(v_diagnostics_3664_);
lean_inc(v_constants_3662_);
lean_dec(v_private_3639_);
v___x_3671_ = lean_box(0);
v_isShared_3672_ = v_isSharedCheck_3735_;
goto v_resetjp_3670_;
}
v_resetjp_3670_:
{
uint32_t v_trustLevel_3673_; lean_object* v_mainModule_3674_; uint8_t v_isModule_3675_; lean_object* v_regions_3676_; uint8_t v_importsPermanent_3677_; lean_object* v_modules_3678_; lean_object* v_moduleNames_3679_; lean_object* v_moduleName2Idx_3680_; lean_object* v_importAllModules_3681_; lean_object* v_moduleData_3682_; lean_object* v___x_3684_; uint8_t v_isShared_3685_; uint8_t v_isSharedCheck_3733_; 
v_trustLevel_3673_ = lean_ctor_get_uint32(v_header_3640_, sizeof(void*)*8);
v_mainModule_3674_ = lean_ctor_get(v_header_3640_, 0);
v_isModule_3675_ = lean_ctor_get_uint8(v_header_3640_, sizeof(void*)*8 + 4);
v_regions_3676_ = lean_ctor_get(v_header_3640_, 2);
v_importsPermanent_3677_ = lean_ctor_get_uint8(v_header_3640_, sizeof(void*)*8 + 5);
v_modules_3678_ = lean_ctor_get(v_header_3640_, 3);
v_moduleNames_3679_ = lean_ctor_get(v_header_3640_, 4);
v_moduleName2Idx_3680_ = lean_ctor_get(v_header_3640_, 5);
v_importAllModules_3681_ = lean_ctor_get(v_header_3640_, 6);
v_moduleData_3682_ = lean_ctor_get(v_header_3640_, 7);
v_isSharedCheck_3733_ = !lean_is_exclusive(v_header_3640_);
if (v_isSharedCheck_3733_ == 0)
{
lean_object* v_unused_3734_; 
v_unused_3734_ = lean_ctor_get(v_header_3640_, 1);
lean_dec(v_unused_3734_);
v___x_3684_ = v_header_3640_;
v_isShared_3685_ = v_isSharedCheck_3733_;
goto v_resetjp_3683_;
}
else
{
lean_inc(v_moduleData_3682_);
lean_inc(v_importAllModules_3681_);
lean_inc(v_moduleName2Idx_3680_);
lean_inc(v_moduleNames_3679_);
lean_inc(v_modules_3678_);
lean_inc(v_regions_3676_);
lean_inc(v_mainModule_3674_);
lean_dec(v_header_3640_);
v___x_3684_ = lean_box(0);
v_isShared_3685_ = v_isSharedCheck_3733_;
goto v_resetjp_3683_;
}
v_resetjp_3683_:
{
lean_object* v___x_3686_; lean_object* v_imports_3687_; lean_object* v___x_3689_; 
v___x_3686_ = lean_array_fget(v_moduleData_3633_, v___y_3629_);
lean_dec_ref(v_moduleData_3633_);
v_imports_3687_ = lean_ctor_get(v___x_3686_, 0);
lean_inc_ref(v_imports_3687_);
lean_dec(v___x_3686_);
if (v_isShared_3685_ == 0)
{
lean_ctor_set(v___x_3684_, 1, v_imports_3687_);
v___x_3689_ = v___x_3684_;
goto v_reusejp_3688_;
}
else
{
lean_object* v_reuseFailAlloc_3732_; 
v_reuseFailAlloc_3732_ = lean_alloc_ctor(0, 8, 6);
lean_ctor_set(v_reuseFailAlloc_3732_, 0, v_mainModule_3674_);
lean_ctor_set(v_reuseFailAlloc_3732_, 1, v_imports_3687_);
lean_ctor_set(v_reuseFailAlloc_3732_, 2, v_regions_3676_);
lean_ctor_set(v_reuseFailAlloc_3732_, 3, v_modules_3678_);
lean_ctor_set(v_reuseFailAlloc_3732_, 4, v_moduleNames_3679_);
lean_ctor_set(v_reuseFailAlloc_3732_, 5, v_moduleName2Idx_3680_);
lean_ctor_set(v_reuseFailAlloc_3732_, 6, v_importAllModules_3681_);
lean_ctor_set(v_reuseFailAlloc_3732_, 7, v_moduleData_3682_);
lean_ctor_set_uint32(v_reuseFailAlloc_3732_, sizeof(void*)*8, v_trustLevel_3673_);
lean_ctor_set_uint8(v_reuseFailAlloc_3732_, sizeof(void*)*8 + 4, v_isModule_3675_);
lean_ctor_set_uint8(v_reuseFailAlloc_3732_, sizeof(void*)*8 + 5, v_importsPermanent_3677_);
v___x_3689_ = v_reuseFailAlloc_3732_;
goto v_reusejp_3688_;
}
v_reusejp_3688_:
{
lean_object* v___x_3691_; 
if (v_isShared_3672_ == 0)
{
lean_ctor_set(v___x_3671_, 7, v___x_3689_);
v___x_3691_ = v___x_3671_;
goto v_reusejp_3690_;
}
else
{
lean_object* v_reuseFailAlloc_3731_; 
v_reuseFailAlloc_3731_ = lean_alloc_ctor(0, 8, 1);
lean_ctor_set(v_reuseFailAlloc_3731_, 0, v_constants_3662_);
lean_ctor_set(v_reuseFailAlloc_3731_, 1, v_diagnostics_3664_);
lean_ctor_set(v_reuseFailAlloc_3731_, 2, v_importedExtraConsts_3665_);
lean_ctor_set(v_reuseFailAlloc_3731_, 3, v_extensions_3666_);
lean_ctor_set(v_reuseFailAlloc_3731_, 4, v_irBaseExts_3667_);
lean_ctor_set(v_reuseFailAlloc_3731_, 5, v_extGens_3668_);
lean_ctor_set(v_reuseFailAlloc_3731_, 6, v_trackedGen_3669_);
lean_ctor_set(v_reuseFailAlloc_3731_, 7, v___x_3689_);
lean_ctor_set_uint8(v_reuseFailAlloc_3731_, sizeof(void*)*8, v_quotInit_3663_);
v___x_3691_ = v_reuseFailAlloc_3731_;
goto v_reusejp_3690_;
}
v_reusejp_3690_:
{
lean_object* v___x_3693_; 
if (v_isShared_3661_ == 0)
{
lean_ctor_set(v___x_3660_, 0, v___x_3691_);
v___x_3693_ = v___x_3660_;
goto v_reusejp_3692_;
}
else
{
lean_object* v_reuseFailAlloc_3730_; 
v_reuseFailAlloc_3730_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3730_, 0, v___x_3691_);
lean_ctor_set(v_reuseFailAlloc_3730_, 1, v_public_3658_);
v___x_3693_ = v_reuseFailAlloc_3730_;
goto v_reusejp_3692_;
}
v_reusejp_3692_:
{
lean_object* v___x_3695_; 
if (v_isShared_3657_ == 0)
{
lean_ctor_set(v___x_3656_, 0, v___x_3693_);
v___x_3695_ = v___x_3656_;
goto v_reusejp_3694_;
}
else
{
lean_object* v_reuseFailAlloc_3729_; 
v_reuseFailAlloc_3729_ = lean_alloc_ctor(0, 13, 2);
lean_ctor_set(v_reuseFailAlloc_3729_, 0, v___x_3693_);
lean_ctor_set(v_reuseFailAlloc_3729_, 1, v_serverBaseExts_3641_);
lean_ctor_set(v_reuseFailAlloc_3729_, 2, v_checked_3642_);
lean_ctor_set(v_reuseFailAlloc_3729_, 3, v_asyncConstsMap_3643_);
lean_ctor_set(v_reuseFailAlloc_3729_, 4, v_asyncCtx_x3f_3644_);
lean_ctor_set(v_reuseFailAlloc_3729_, 5, v_importRealizationCtx_x3f_3645_);
lean_ctor_set(v_reuseFailAlloc_3729_, 6, v_localRealizationCtxMap_3646_);
lean_ctor_set(v_reuseFailAlloc_3729_, 7, v_allRealizations_3647_);
lean_ctor_set(v_reuseFailAlloc_3729_, 8, v_synthCacheRaw_x3f_3650_);
lean_ctor_set(v_reuseFailAlloc_3729_, 9, v_declChangeLog_3651_);
lean_ctor_set(v_reuseFailAlloc_3729_, 10, v_recordingConstGen_3652_);
lean_ctor_set(v_reuseFailAlloc_3729_, 11, v_constAddedGens_3653_);
lean_ctor_set(v_reuseFailAlloc_3729_, 12, v_constGen_3654_);
lean_ctor_set_uint8(v_reuseFailAlloc_3729_, sizeof(void*)*13, v_isExporting_3648_);
lean_ctor_set_uint8(v_reuseFailAlloc_3729_, sizeof(void*)*13 + 1, v_isRecordingDeps_3649_);
v___x_3695_ = v_reuseFailAlloc_3729_;
goto v_reusejp_3694_;
}
v_reusejp_3694_:
{
lean_object* v___x_3696_; lean_object* v___x_3697_; lean_object* v___x_3698_; lean_object* v___x_3699_; lean_object* v___x_3700_; lean_object* v___x_3701_; lean_object* v___x_3702_; lean_object* v___x_3703_; uint16_t v___x_3704_; uint8_t v___x_3705_; lean_object* v___x_3706_; lean_object* v___x_3707_; lean_object* v___x_3708_; lean_object* v___x_3709_; lean_object* v___x_3710_; lean_object* v___x_3711_; lean_object* v___x_3712_; lean_object* v___x_3713_; lean_object* v___x_3714_; lean_object* v___x_3715_; lean_object* v___x_3716_; lean_object* v___x_3717_; lean_object* v___x_3718_; lean_object* v___x_3719_; lean_object* v___x_3720_; lean_object* v___x_3721_; lean_object* v___x_3722_; lean_object* v_env_3723_; uint8_t v___x_3724_; uint16_t v___x_3725_; uint16_t v___x_3726_; uint16_t v___x_3727_; uint8_t v___x_3728_; 
v___x_3696_ = l_Lean_Compiler_LCNF_postponedCompileDeclsExt;
v___x_3697_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_3260_, v___x_3696_, v___x_3695_, v___y_3629_, v___x_3626_);
lean_dec(v___y_3629_);
v___x_3698_ = l_Lean_instInhabitedFileMap_default;
v___x_3699_ = lean_unsigned_to_nat(1000u);
v___x_3700_ = l_Lean_Core_getMaxHeartbeats(v___x_3285_);
v___x_3701_ = l_Lean_firstFrontendMacroScope;
v___x_3702_ = lean_box(0);
v___x_3703_ = lean_box(0);
v___x_3704_ = l_Lean_OptionFlags_ofOptions(v___x_3285_);
v___x_3705_ = 0;
v___x_3706_ = lean_obj_once(&l_main___closed__24, &l_main___closed__24_once, _init_l_main___closed__24);
v___x_3707_ = ((lean_object*)(l_main___closed__27));
lean_inc_n(v___y_3630_, 3);
v___x_3708_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3708_, 0, v___y_3630_);
lean_ctor_set(v___x_3708_, 1, v___x_3623_);
lean_ctor_set(v___x_3708_, 2, v___x_3253_);
v___x_3709_ = lean_obj_once(&l_main___closed__28, &l_main___closed__28_once, _init_l_main___closed__28);
v___x_3710_ = lean_obj_once(&l_main___closed__30, &l_main___closed__30_once, _init_l_main___closed__30);
v___x_3711_ = ((lean_object*)(l_main___closed__31));
v___x_3712_ = l_Lean_Options_empty;
v___x_3713_ = lean_obj_once(&l_main___closed__32, &l_main___closed__32_once, _init_l_main___closed__32);
v___x_3714_ = lean_obj_once(&l_main___closed__33, &l_main___closed__33_once, _init_l_main___closed__33);
v___x_3715_ = lean_obj_once(&l_main___closed__34, &l_main___closed__34_once, _init_l_main___closed__34);
lean_inc_ref(v___x_3708_);
v___x_3716_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_3716_, 0, v___x_3695_);
lean_ctor_set(v___x_3716_, 1, v___x_3706_);
lean_ctor_set(v___x_3716_, 2, v___x_3707_);
lean_ctor_set(v___x_3716_, 3, v___x_3708_);
lean_ctor_set(v___x_3716_, 4, v___x_3709_);
lean_ctor_set(v___x_3716_, 5, v___x_3710_);
lean_ctor_set(v___x_3716_, 6, v___x_3713_);
lean_ctor_set(v___x_3716_, 7, v___x_3714_);
lean_ctor_set(v___x_3716_, 8, v___x_3715_);
lean_ctor_set(v___x_3716_, 9, v___x_3711_);
v___x_3717_ = lean_st_mk_ref(v___x_3716_);
v___x_3718_ = l_Lean_inheritedTraceOptions;
v___x_3719_ = lean_st_ref_get(v___x_3718_);
lean_inc(v___x_3719_);
lean_inc(v___x_3700_);
lean_inc_ref(v___x_3285_);
lean_inc(v_head_3243_);
v___x_3720_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_3720_, 0, v_head_3243_);
lean_ctor_set(v___x_3720_, 1, v___x_3698_);
lean_ctor_set(v___x_3720_, 2, v___x_3285_);
lean_ctor_set(v___x_3720_, 3, v___x_3699_);
lean_ctor_set(v___x_3720_, 4, v___y_3630_);
lean_ctor_set(v___x_3720_, 5, v___x_3253_);
lean_ctor_set(v___x_3720_, 6, v___x_3284_);
lean_ctor_set(v___x_3720_, 7, v___x_3700_);
lean_ctor_set(v___x_3720_, 8, v___y_3630_);
lean_ctor_set(v___x_3720_, 9, v___x_3701_);
lean_ctor_set(v___x_3720_, 10, v___x_3702_);
lean_ctor_set(v___x_3720_, 11, v___x_3719_);
v___x_3721_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_3721_, 0, v___x_3720_);
lean_ctor_set(v___x_3721_, 1, v___x_3284_);
lean_ctor_set(v___x_3721_, 2, v___x_3703_);
lean_ctor_set_uint16(v___x_3721_, sizeof(void*)*3, v___x_3704_);
lean_ctor_set_uint8(v___x_3721_, sizeof(void*)*3 + 2, v___x_3268_);
lean_ctor_set_uint8(v___x_3721_, sizeof(void*)*3 + 3, v___x_3705_);
lean_ctor_set_uint8(v___x_3721_, sizeof(void*)*3 + 4, v___x_3268_);
v___x_3722_ = lean_st_ref_get(v___x_3717_);
v_env_3723_ = lean_ctor_get(v___x_3722_, 0);
lean_inc_ref(v_env_3723_);
lean_dec(v___x_3722_);
v___x_3724_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_3723_);
lean_dec_ref(v_env_3723_);
v___x_3725_ = 512;
v___x_3726_ = lean_uint16_land(v___x_3704_, v___x_3725_);
v___x_3727_ = 0;
v___x_3728_ = lean_uint16_dec_eq(v___x_3726_, v___x_3727_);
if (v___x_3728_ == 0)
{
if (v___x_3724_ == 0)
{
lean_dec(v___x_3719_);
lean_dec(v___x_3700_);
v___y_3557_ = v___x_3635_;
v___y_3558_ = v___x_3702_;
v___y_3559_ = v___x_3701_;
v___y_3560_ = v___x_3712_;
v___y_3561_ = v___x_3710_;
v___y_3562_ = v___y_3628_;
v___y_3563_ = v___x_3253_;
v___y_3564_ = v___x_3703_;
v___y_3565_ = v___x_3698_;
v___y_3566_ = v___x_3705_;
v___y_3567_ = v___x_3696_;
v___y_3568_ = v___x_3707_;
v___y_3569_ = v___x_3721_;
v___y_3570_ = v___x_3713_;
v___y_3571_ = v___x_3635_;
v___y_3572_ = v___x_3708_;
v___y_3573_ = v___x_3710_;
v___y_3574_ = v___x_3714_;
v___y_3575_ = v___x_3715_;
v___y_3576_ = v___x_3711_;
v___y_3577_ = v___x_3717_;
v___y_3578_ = v___x_3697_;
v___y_3579_ = v___x_3712_;
v___y_3580_ = v___x_3706_;
v___y_3581_ = v___y_3630_;
v___y_3582_ = v___x_3704_;
v___y_3583_ = v___x_3709_;
goto v___jp_3556_;
}
else
{
lean_dec_ref_known(v___x_3721_, 3);
lean_inc(v_head_3243_);
lean_inc_n(v___y_3630_, 2);
lean_inc(v___x_3717_);
v___y_3494_ = v___x_3635_;
v___y_3495_ = v___x_3702_;
v___y_3496_ = v___x_3701_;
v___y_3497_ = v___x_3712_;
v___y_3498_ = v___x_3710_;
v___y_3499_ = v___y_3628_;
v___y_3500_ = v___x_3253_;
v___y_3501_ = v___x_3703_;
v___y_3502_ = v___x_3705_;
v___y_3503_ = v___x_3698_;
v___y_3504_ = v___x_3696_;
v___y_3505_ = v___x_3707_;
v___y_3506_ = v___x_3713_;
v___y_3507_ = v___x_3708_;
v___y_3508_ = v___x_3710_;
v___y_3509_ = v___x_3714_;
v___y_3510_ = v___x_3715_;
v___y_3511_ = v___x_3711_;
v___y_3512_ = v___x_3717_;
v___y_3513_ = v___x_3697_;
v___y_3514_ = v___x_3712_;
v___y_3515_ = v___y_3630_;
v___y_3516_ = v___x_3706_;
v___y_3517_ = v___x_3704_;
v___y_3518_ = v___x_3709_;
v_fileName_3519_ = v_head_3243_;
v_fileMap_3520_ = v___x_3698_;
v_currNamespace_3521_ = v___y_3630_;
v_openDecls_3522_ = v___x_3253_;
v_initHeartbeats_3523_ = v___x_3284_;
v_maxHeartbeats_3524_ = v___x_3700_;
v_quotContext_3525_ = v___y_3630_;
v_currMacroScope_3526_ = v___x_3701_;
v_cancelTk_x3f_3527_ = v___x_3702_;
v_inheritedTraceOptions_3528_ = v___x_3719_;
v_currRecDepth_3529_ = v___x_3284_;
v_ref_3530_ = v___x_3703_;
v_suppressElabErrors_3531_ = v___x_3268_;
v_checkDeprecated_3532_ = v___x_3705_;
v_isRecordingDeps_3533_ = v___x_3268_;
v___y_3534_ = v___x_3717_;
goto v___jp_3493_;
}
}
else
{
if (v___x_3724_ == 0)
{
lean_dec_ref_known(v___x_3721_, 3);
lean_inc(v_head_3243_);
lean_inc_n(v___y_3630_, 2);
lean_inc(v___x_3717_);
v___y_3494_ = v___x_3635_;
v___y_3495_ = v___x_3702_;
v___y_3496_ = v___x_3701_;
v___y_3497_ = v___x_3712_;
v___y_3498_ = v___x_3710_;
v___y_3499_ = v___y_3628_;
v___y_3500_ = v___x_3253_;
v___y_3501_ = v___x_3703_;
v___y_3502_ = v___x_3705_;
v___y_3503_ = v___x_3698_;
v___y_3504_ = v___x_3696_;
v___y_3505_ = v___x_3707_;
v___y_3506_ = v___x_3713_;
v___y_3507_ = v___x_3708_;
v___y_3508_ = v___x_3710_;
v___y_3509_ = v___x_3714_;
v___y_3510_ = v___x_3715_;
v___y_3511_ = v___x_3711_;
v___y_3512_ = v___x_3717_;
v___y_3513_ = v___x_3697_;
v___y_3514_ = v___x_3712_;
v___y_3515_ = v___y_3630_;
v___y_3516_ = v___x_3706_;
v___y_3517_ = v___x_3704_;
v___y_3518_ = v___x_3709_;
v_fileName_3519_ = v_head_3243_;
v_fileMap_3520_ = v___x_3698_;
v_currNamespace_3521_ = v___y_3630_;
v_openDecls_3522_ = v___x_3253_;
v_initHeartbeats_3523_ = v___x_3284_;
v_maxHeartbeats_3524_ = v___x_3700_;
v_quotContext_3525_ = v___y_3630_;
v_currMacroScope_3526_ = v___x_3701_;
v_cancelTk_x3f_3527_ = v___x_3702_;
v_inheritedTraceOptions_3528_ = v___x_3719_;
v_currRecDepth_3529_ = v___x_3284_;
v_ref_3530_ = v___x_3703_;
v_suppressElabErrors_3531_ = v___x_3268_;
v_checkDeprecated_3532_ = v___x_3705_;
v_isRecordingDeps_3533_ = v___x_3268_;
v___y_3534_ = v___x_3717_;
goto v___jp_3493_;
}
else
{
lean_dec(v___x_3719_);
lean_dec(v___x_3700_);
v___y_3557_ = v___x_3635_;
v___y_3558_ = v___x_3702_;
v___y_3559_ = v___x_3701_;
v___y_3560_ = v___x_3712_;
v___y_3561_ = v___x_3710_;
v___y_3562_ = v___y_3628_;
v___y_3563_ = v___x_3253_;
v___y_3564_ = v___x_3703_;
v___y_3565_ = v___x_3698_;
v___y_3566_ = v___x_3705_;
v___y_3567_ = v___x_3696_;
v___y_3568_ = v___x_3707_;
v___y_3569_ = v___x_3721_;
v___y_3570_ = v___x_3713_;
v___y_3571_ = v___x_3268_;
v___y_3572_ = v___x_3708_;
v___y_3573_ = v___x_3710_;
v___y_3574_ = v___x_3714_;
v___y_3575_ = v___x_3715_;
v___y_3576_ = v___x_3711_;
v___y_3577_ = v___x_3717_;
v___y_3578_ = v___x_3697_;
v___y_3579_ = v___x_3712_;
v___y_3580_ = v___x_3706_;
v___y_3581_ = v___y_3630_;
v___y_3582_ = v___x_3704_;
v___y_3583_ = v___x_3709_;
goto v___jp_3556_;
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
v___jp_3741_:
{
lean_object* v___x_3751_; 
if (v_isShared_3242_ == 0)
{
lean_ctor_set_tag(v___x_3241_, 0);
lean_ctor_set(v___x_3241_, 1, v___y_3749_);
lean_ctor_set(v___x_3241_, 0, v___y_3746_);
v___x_3751_ = v___x_3241_;
goto v_reusejp_3750_;
}
else
{
lean_object* v_reuseFailAlloc_3757_; 
v_reuseFailAlloc_3757_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3757_, 0, v___y_3746_);
lean_ctor_set(v_reuseFailAlloc_3757_, 1, v___y_3749_);
v___x_3751_ = v_reuseFailAlloc_3757_;
goto v_reusejp_3750_;
}
v_reusejp_3750_:
{
lean_object* v___f_3752_; lean_object* v___x_3753_; 
v___f_3752_ = lean_alloc_closure((void*)(l_main___lam__3___boxed), 2, 1);
lean_closure_set(v___f_3752_, 0, v___x_3751_);
v___x_3753_ = lean_box(0);
if (v___y_3743_ == 0)
{
lean_object* v___x_3754_; 
lean_inc(v___y_3745_);
lean_inc_ref(v___y_3748_);
v___x_3754_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore___redArg(v___y_3748_, v___y_3747_, v___f_3752_, v___x_3753_, v___y_3745_, v___x_3281_);
v___y_3628_ = v___y_3742_;
v___y_3629_ = v___y_3744_;
v___y_3630_ = v___y_3745_;
v___y_3631_ = v___x_3754_;
goto v___jp_3627_;
}
else
{
lean_object* v___x_3755_; lean_object* v___x_3756_; 
lean_inc_ref_n(v___y_3748_, 2);
v___x_3755_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite___redArg(v___y_3748_, v___y_3747_);
lean_dec_ref(v___y_3747_);
lean_inc(v___y_3745_);
v___x_3756_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore___redArg(v___y_3748_, v___x_3755_, v___f_3752_, v___x_3753_, v___y_3745_, v___x_3281_);
v___y_3628_ = v___y_3742_;
v___y_3629_ = v___y_3744_;
v___y_3630_ = v___y_3745_;
v___y_3631_ = v___x_3756_;
goto v___jp_3627_;
}
}
}
v___jp_3758_:
{
lean_object* v___x_3763_; lean_object* v_toEnvExtension_3764_; lean_object* v_asyncMode_3765_; uint8_t v_logWrites_3766_; lean_object* v___x_3767_; lean_object* v_importedEntries_3768_; lean_object* v_state_3769_; lean_object* v___x_3770_; lean_object* v___x_3771_; uint8_t v___x_3772_; 
v___x_3763_ = l_Lean_IR_declMapExt;
v_toEnvExtension_3764_ = lean_ctor_get(v___x_3763_, 0);
v_asyncMode_3765_ = lean_ctor_get(v_toEnvExtension_3764_, 2);
v_logWrites_3766_ = lean_ctor_get_uint8(v_toEnvExtension_3764_, sizeof(void*)*6);
lean_inc(v___y_3761_);
v___x_3767_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_3257_, v_toEnvExtension_3764_, v___y_3762_, v_asyncMode_3765_, v___y_3761_, v___x_3268_);
v_importedEntries_3768_ = lean_ctor_get(v___x_3767_, 0);
lean_inc_ref(v_importedEntries_3768_);
v_state_3769_ = lean_ctor_get(v___x_3767_, 1);
lean_inc(v_state_3769_);
lean_dec(v___x_3767_);
v___x_3770_ = lean_array_get_borrowed(v___x_3258_, v_importedEntries_3768_, v___y_3760_);
v___x_3771_ = lean_array_get_size(v___x_3770_);
v___x_3772_ = lean_nat_dec_lt(v___x_3284_, v___x_3771_);
if (v___x_3772_ == 0)
{
v___y_3742_ = v___y_3759_;
v___y_3743_ = v_logWrites_3766_;
v___y_3744_ = v___y_3760_;
v___y_3745_ = v___y_3761_;
v___y_3746_ = v_importedEntries_3768_;
v___y_3747_ = v___y_3762_;
v___y_3748_ = v_toEnvExtension_3764_;
v___y_3749_ = v_state_3769_;
goto v___jp_3741_;
}
else
{
size_t v___x_3773_; size_t v___x_3774_; lean_object* v___x_3775_; 
v___x_3773_ = ((size_t)0ULL);
v___x_3774_ = lean_usize_of_nat(v___x_3771_);
v___x_3775_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__18(v___y_3762_, v___x_3770_, v___x_3773_, v___x_3774_, v_state_3769_);
v___y_3742_ = v___y_3759_;
v___y_3743_ = v_logWrites_3766_;
v___y_3744_ = v___y_3760_;
v___y_3745_ = v___y_3761_;
v___y_3746_ = v_importedEntries_3768_;
v___y_3747_ = v___y_3762_;
v___y_3748_ = v_toEnvExtension_3764_;
v___y_3749_ = v___x_3775_;
goto v___jp_3741_;
}
}
v___jp_3776_:
{
uint8_t v___x_3783_; 
v___x_3783_ = lean_nat_dec_lt(v___x_3284_, v___y_3780_);
if (v___x_3783_ == 0)
{
lean_dec(v___y_3780_);
lean_dec_ref(v___y_3778_);
v___y_3759_ = v___y_3777_;
v___y_3760_ = v___y_3779_;
v___y_3761_ = v___y_3781_;
v___y_3762_ = v___y_3782_;
goto v___jp_3758_;
}
else
{
size_t v___x_3784_; size_t v___x_3785_; lean_object* v___x_3786_; 
v___x_3784_ = ((size_t)0ULL);
v___x_3785_ = lean_usize_of_nat(v___y_3780_);
lean_dec(v___y_3780_);
v___x_3786_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__19(v___y_3778_, v___x_3784_, v___x_3785_, v___y_3782_);
lean_dec_ref(v___y_3778_);
v___y_3759_ = v___y_3777_;
v___y_3760_ = v___y_3779_;
v___y_3761_ = v___y_3781_;
v___y_3762_ = v___x_3786_;
goto v___jp_3758_;
}
}
v___jp_3787_:
{
lean_object* v___x_3793_; uint8_t v___x_3794_; 
v___x_3793_ = lean_array_get_size(v___y_3792_);
v___x_3794_ = lean_nat_dec_lt(v___x_3284_, v___x_3793_);
if (v___x_3794_ == 0)
{
v___y_3777_ = v___y_3788_;
v___y_3778_ = v___y_3792_;
v___y_3779_ = v___y_3790_;
v___y_3780_ = v___x_3793_;
v___y_3781_ = v___y_3791_;
v___y_3782_ = v___y_3789_;
goto v___jp_3776_;
}
else
{
size_t v___x_3795_; size_t v___x_3796_; lean_object* v___x_3797_; 
v___x_3795_ = ((size_t)0ULL);
v___x_3796_ = lean_usize_of_nat(v___x_3793_);
v___x_3797_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__20(v___y_3792_, v___x_3795_, v___x_3796_, v___y_3789_);
v___y_3777_ = v___y_3788_;
v___y_3778_ = v___y_3792_;
v___y_3779_ = v___y_3790_;
v___y_3780_ = v___x_3793_;
v___y_3781_ = v___y_3791_;
v___y_3782_ = v___x_3797_;
goto v___jp_3776_;
}
}
v___jp_3798_:
{
lean_object* v___x_3801_; lean_object* v_ext_3802_; lean_object* v___x_3803_; 
v___x_3801_ = l_Lean_Compiler_CSimp_ext;
v_ext_3802_ = lean_ctor_get(v___x_3801_, 1);
lean_inc_ref(v_ext_3802_);
lean_inc(v___y_3799_);
v___x_3803_ = l_main___elam__0___redArg(v___y_3799_, v___x_3268_, v___x_3252_, v_ext_3802_, v___y_3800_);
if (lean_ptr_tag(v___x_3803_) == 0)
{
lean_object* v_a_3804_; lean_object* v___x_3805_; lean_object* v_ext_3806_; lean_object* v___x_3807_; 
v_a_3804_ = lean_ctor_get(v___x_3803_, 0);
lean_inc(v_a_3804_);
lean_dec_ref_known(v___x_3803_, 1);
v___x_3805_ = l_Lean_Meta_instanceExtension;
v_ext_3806_ = lean_ctor_get(v___x_3805_, 1);
lean_inc_ref(v_ext_3806_);
lean_inc(v___y_3799_);
v___x_3807_ = l_main___elam__0___redArg(v___y_3799_, v___x_3268_, v___x_3252_, v_ext_3806_, v_a_3804_);
if (lean_ptr_tag(v___x_3807_) == 0)
{
lean_object* v_a_3808_; lean_object* v___x_3809_; lean_object* v___x_3810_; 
v_a_3808_ = lean_ctor_get(v___x_3807_, 0);
lean_inc(v_a_3808_);
lean_dec_ref_known(v___x_3807_, 1);
v___x_3809_ = l_Lean_classExtension;
lean_inc(v___y_3799_);
v___x_3810_ = l_main___elam__0___redArg(v___y_3799_, v___x_3268_, v___x_3254_, v___x_3809_, v_a_3808_);
if (lean_ptr_tag(v___x_3810_) == 0)
{
lean_object* v_a_3811_; lean_object* v___x_3812_; lean_object* v___x_3813_; 
v_a_3811_ = lean_ctor_get(v___x_3810_, 0);
lean_inc(v_a_3811_);
lean_dec_ref_known(v___x_3810_, 1);
v___x_3812_ = l_Lean_Meta_Match_Extension_extension;
lean_inc(v___y_3799_);
v___x_3813_ = l_main___elam__0___redArg(v___y_3799_, v___x_3268_, v___x_3255_, v___x_3812_, v_a_3811_);
if (lean_ptr_tag(v___x_3813_) == 0)
{
lean_object* v_a_3814_; lean_object* v___x_3816_; uint8_t v_isShared_3817_; uint8_t v_isSharedCheck_3837_; 
v_a_3814_ = lean_ctor_get(v___x_3813_, 0);
v_isSharedCheck_3837_ = !lean_is_exclusive(v___x_3813_);
if (v_isSharedCheck_3837_ == 0)
{
v___x_3816_ = v___x_3813_;
v_isShared_3817_ = v_isSharedCheck_3837_;
goto v_resetjp_3815_;
}
else
{
lean_inc(v_a_3814_);
lean_dec(v___x_3813_);
v___x_3816_ = lean_box(0);
v_isShared_3817_ = v_isSharedCheck_3837_;
goto v_resetjp_3815_;
}
v_resetjp_3815_:
{
lean_object* v___x_3818_; 
v___x_3818_ = l_Lean_Environment_getModuleIdx_x3f(v_a_3814_, v_name_3263_);
if (lean_obj_tag(v___x_3818_) == 1)
{
lean_object* v_val_3819_; lean_object* v___x_3820_; lean_object* v___x_3821_; lean_object* v___x_3822_; lean_object* v___x_3823_; uint8_t v___x_3824_; 
lean_del_object(v___x_3816_);
v_val_3819_ = lean_ctor_get(v___x_3818_, 0);
lean_inc(v_val_3819_);
lean_dec_ref_known(v___x_3818_, 1);
v___x_3820_ = l_Lean_Compiler_LCNF_impureSigExt;
v___x_3821_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_3256_, v___x_3820_, v_a_3814_, v_val_3819_, v___x_3626_);
v___x_3822_ = lean_array_get_size(v___x_3821_);
v___x_3823_ = ((lean_object*)(l_main___closed__35));
v___x_3824_ = lean_nat_dec_lt(v___x_3284_, v___x_3822_);
if (v___x_3824_ == 0)
{
lean_dec_ref(v___x_3821_);
lean_inc(v___y_3799_);
v___y_3788_ = v___y_3799_;
v___y_3789_ = v_a_3814_;
v___y_3790_ = v_val_3819_;
v___y_3791_ = v___y_3799_;
v___y_3792_ = v___x_3823_;
goto v___jp_3787_;
}
else
{
size_t v___x_3825_; size_t v___x_3826_; lean_object* v___x_3827_; 
v___x_3825_ = ((size_t)0ULL);
v___x_3826_ = lean_usize_of_nat(v___x_3822_);
v___x_3827_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__21(v_a_3814_, v___x_3821_, v___x_3825_, v___x_3826_, v___x_3823_);
lean_dec_ref(v___x_3821_);
lean_inc(v___y_3799_);
v___y_3788_ = v___y_3799_;
v___y_3789_ = v_a_3814_;
v___y_3790_ = v_val_3819_;
v___y_3791_ = v___y_3799_;
v___y_3792_ = v___x_3827_;
goto v___jp_3787_;
}
}
else
{
lean_object* v___x_3828_; lean_object* v___x_3829_; lean_object* v___x_3830_; lean_object* v___x_3831_; lean_object* v___x_3832_; lean_object* v___x_3833_; lean_object* v___x_3835_; 
lean_dec(v___x_3818_);
lean_dec(v_a_3814_);
lean_dec(v___y_3799_);
lean_dec_ref(v___x_3285_);
lean_del_object(v___x_3278_);
lean_dec(v_fst_3275_);
lean_dec(v_head_3247_);
lean_del_object(v___x_3245_);
lean_dec(v_head_3243_);
lean_del_object(v___x_3241_);
v___x_3828_ = ((lean_object*)(l_main___closed__36));
v___x_3829_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_3263_, v___x_3281_);
v___x_3830_ = lean_string_append(v___x_3828_, v___x_3829_);
lean_dec_ref(v___x_3829_);
v___x_3831_ = ((lean_object*)(l_main___closed__37));
v___x_3832_ = lean_string_append(v___x_3830_, v___x_3831_);
v___x_3833_ = lean_mk_io_user_error(v___x_3832_);
if (v_isShared_3817_ == 0)
{
lean_ctor_set_tag(v___x_3816_, 1);
lean_ctor_set(v___x_3816_, 0, v___x_3833_);
v___x_3835_ = v___x_3816_;
goto v_reusejp_3834_;
}
else
{
lean_object* v_reuseFailAlloc_3836_; 
v_reuseFailAlloc_3836_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3836_, 0, v___x_3833_);
v___x_3835_ = v_reuseFailAlloc_3836_;
goto v_reusejp_3834_;
}
v_reusejp_3834_:
{
return v___x_3835_;
}
}
}
}
else
{
lean_object* v_a_3838_; lean_object* v___x_3840_; uint8_t v_isShared_3841_; uint8_t v_isSharedCheck_3845_; 
lean_dec(v___y_3799_);
lean_dec_ref(v___x_3285_);
lean_del_object(v___x_3278_);
lean_dec(v_fst_3275_);
lean_dec(v_name_3263_);
lean_dec(v_head_3247_);
lean_del_object(v___x_3245_);
lean_dec(v_head_3243_);
lean_del_object(v___x_3241_);
v_a_3838_ = lean_ctor_get(v___x_3813_, 0);
v_isSharedCheck_3845_ = !lean_is_exclusive(v___x_3813_);
if (v_isSharedCheck_3845_ == 0)
{
v___x_3840_ = v___x_3813_;
v_isShared_3841_ = v_isSharedCheck_3845_;
goto v_resetjp_3839_;
}
else
{
lean_inc(v_a_3838_);
lean_dec(v___x_3813_);
v___x_3840_ = lean_box(0);
v_isShared_3841_ = v_isSharedCheck_3845_;
goto v_resetjp_3839_;
}
v_resetjp_3839_:
{
lean_object* v___x_3843_; 
if (v_isShared_3841_ == 0)
{
v___x_3843_ = v___x_3840_;
goto v_reusejp_3842_;
}
else
{
lean_object* v_reuseFailAlloc_3844_; 
v_reuseFailAlloc_3844_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3844_, 0, v_a_3838_);
v___x_3843_ = v_reuseFailAlloc_3844_;
goto v_reusejp_3842_;
}
v_reusejp_3842_:
{
return v___x_3843_;
}
}
}
}
else
{
lean_object* v_a_3846_; lean_object* v___x_3848_; uint8_t v_isShared_3849_; uint8_t v_isSharedCheck_3853_; 
lean_dec(v___y_3799_);
lean_dec_ref(v___x_3285_);
lean_del_object(v___x_3278_);
lean_dec(v_fst_3275_);
lean_dec(v_name_3263_);
lean_dec(v_head_3247_);
lean_del_object(v___x_3245_);
lean_dec(v_head_3243_);
lean_del_object(v___x_3241_);
v_a_3846_ = lean_ctor_get(v___x_3810_, 0);
v_isSharedCheck_3853_ = !lean_is_exclusive(v___x_3810_);
if (v_isSharedCheck_3853_ == 0)
{
v___x_3848_ = v___x_3810_;
v_isShared_3849_ = v_isSharedCheck_3853_;
goto v_resetjp_3847_;
}
else
{
lean_inc(v_a_3846_);
lean_dec(v___x_3810_);
v___x_3848_ = lean_box(0);
v_isShared_3849_ = v_isSharedCheck_3853_;
goto v_resetjp_3847_;
}
v_resetjp_3847_:
{
lean_object* v___x_3851_; 
if (v_isShared_3849_ == 0)
{
v___x_3851_ = v___x_3848_;
goto v_reusejp_3850_;
}
else
{
lean_object* v_reuseFailAlloc_3852_; 
v_reuseFailAlloc_3852_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3852_, 0, v_a_3846_);
v___x_3851_ = v_reuseFailAlloc_3852_;
goto v_reusejp_3850_;
}
v_reusejp_3850_:
{
return v___x_3851_;
}
}
}
}
else
{
lean_object* v_a_3854_; lean_object* v___x_3856_; uint8_t v_isShared_3857_; uint8_t v_isSharedCheck_3861_; 
lean_dec(v___y_3799_);
lean_dec_ref(v___x_3285_);
lean_del_object(v___x_3278_);
lean_dec(v_fst_3275_);
lean_dec(v_name_3263_);
lean_dec(v_head_3247_);
lean_del_object(v___x_3245_);
lean_dec(v_head_3243_);
lean_del_object(v___x_3241_);
v_a_3854_ = lean_ctor_get(v___x_3807_, 0);
v_isSharedCheck_3861_ = !lean_is_exclusive(v___x_3807_);
if (v_isSharedCheck_3861_ == 0)
{
v___x_3856_ = v___x_3807_;
v_isShared_3857_ = v_isSharedCheck_3861_;
goto v_resetjp_3855_;
}
else
{
lean_inc(v_a_3854_);
lean_dec(v___x_3807_);
v___x_3856_ = lean_box(0);
v_isShared_3857_ = v_isSharedCheck_3861_;
goto v_resetjp_3855_;
}
v_resetjp_3855_:
{
lean_object* v___x_3859_; 
if (v_isShared_3857_ == 0)
{
v___x_3859_ = v___x_3856_;
goto v_reusejp_3858_;
}
else
{
lean_object* v_reuseFailAlloc_3860_; 
v_reuseFailAlloc_3860_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3860_, 0, v_a_3854_);
v___x_3859_ = v_reuseFailAlloc_3860_;
goto v_reusejp_3858_;
}
v_reusejp_3858_:
{
return v___x_3859_;
}
}
}
}
else
{
lean_object* v_a_3862_; lean_object* v___x_3864_; uint8_t v_isShared_3865_; uint8_t v_isSharedCheck_3869_; 
lean_dec(v___y_3799_);
lean_dec_ref(v___x_3285_);
lean_del_object(v___x_3278_);
lean_dec(v_fst_3275_);
lean_dec(v_name_3263_);
lean_dec(v_head_3247_);
lean_del_object(v___x_3245_);
lean_dec(v_head_3243_);
lean_del_object(v___x_3241_);
v_a_3862_ = lean_ctor_get(v___x_3803_, 0);
v_isSharedCheck_3869_ = !lean_is_exclusive(v___x_3803_);
if (v_isSharedCheck_3869_ == 0)
{
v___x_3864_ = v___x_3803_;
v_isShared_3865_ = v_isSharedCheck_3869_;
goto v_resetjp_3863_;
}
else
{
lean_inc(v_a_3862_);
lean_dec(v___x_3803_);
v___x_3864_ = lean_box(0);
v_isShared_3865_ = v_isSharedCheck_3869_;
goto v_resetjp_3863_;
}
v_resetjp_3863_:
{
lean_object* v___x_3867_; 
if (v_isShared_3865_ == 0)
{
v___x_3867_ = v___x_3864_;
goto v_reusejp_3866_;
}
else
{
lean_object* v_reuseFailAlloc_3868_; 
v_reuseFailAlloc_3868_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3868_, 0, v_a_3862_);
v___x_3867_ = v_reuseFailAlloc_3868_;
goto v_reusejp_3866_;
}
v_reusejp_3866_:
{
return v___x_3867_;
}
}
}
}
v___jp_3870_:
{
lean_object* v___x_3872_; lean_object* v___x_3873_; lean_object* v___x_3874_; lean_object* v___x_3875_; lean_object* v___x_3876_; lean_object* v___f_3877_; lean_object* v___x_3878_; lean_object* v___x_3879_; lean_object* v___x_3880_; 
v___x_3872_ = l_Lean_instInhabitedImportState_default;
v___x_3873_ = lean_box(v___x_3626_);
v___x_3874_ = lean_box(v___y_3871_);
v___x_3875_ = lean_box(v___x_3281_);
v___x_3876_ = lean_box(v___x_3268_);
lean_inc_ref(v___x_3285_);
lean_inc(v_name_3263_);
v___f_3877_ = lean_alloc_closure((void*)(l_main___lam__1___boxed), 10, 9);
lean_closure_set(v___f_3877_, 0, v___x_3872_);
lean_closure_set(v___f_3877_, 1, v___x_3625_);
lean_closure_set(v___f_3877_, 2, v___x_3873_);
lean_closure_set(v___f_3877_, 3, v_importArts_3265_);
lean_closure_set(v___f_3877_, 4, v___x_3874_);
lean_closure_set(v___f_3877_, 5, v___x_3875_);
lean_closure_set(v___f_3877_, 6, v___x_3876_);
lean_closure_set(v___f_3877_, 7, v_name_3263_);
lean_closure_set(v___f_3877_, 8, v___x_3285_);
v___x_3878_ = lean_alloc_closure((void*)(l_Lean_withImporting___boxed), 3, 2);
lean_closure_set(v___x_3878_, 0, lean_box(0));
lean_closure_set(v___x_3878_, 1, v___f_3877_);
v___x_3879_ = lean_box(0);
v___x_3880_ = l_Lean_profileitIOUnsafe___redArg(v___x_3621_, v___x_3285_, v___x_3878_, v___x_3879_);
if (lean_ptr_tag(v___x_3880_) == 0)
{
lean_object* v_a_3881_; lean_object* v___x_3882_; lean_object* v_toEnvExtension_3883_; lean_object* v_asyncMode_3884_; uint8_t v_logWrites_3885_; lean_object* v___x_3886_; 
v_a_3881_ = lean_ctor_get(v___x_3880_, 0);
lean_inc(v_a_3881_);
lean_dec_ref_known(v___x_3880_, 1);
v___x_3882_ = l___private_Lean_Compiler_ModPkgExt_0__Lean_modPkgExt;
v_toEnvExtension_3883_ = lean_ctor_get(v___x_3882_, 0);
v_asyncMode_3884_ = lean_ctor_get(v_toEnvExtension_3883_, 2);
v_logWrites_3885_ = lean_ctor_get_uint8(v_toEnvExtension_3883_, sizeof(void*)*6);
lean_inc(v_name_3263_);
v___x_3886_ = l_Lean_Environment_setMainModule(v_a_3881_, v_name_3263_);
if (v_logWrites_3885_ == 0)
{
lean_object* v___x_3887_; 
lean_inc_ref(v_toEnvExtension_3883_);
v___x_3887_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore___redArg(v_toEnvExtension_3883_, v___x_3886_, v___f_3267_, v_asyncMode_3884_, v___x_3879_, v___x_3281_);
v___y_3799_ = v___x_3879_;
v___y_3800_ = v___x_3887_;
goto v___jp_3798_;
}
else
{
lean_object* v___x_3888_; lean_object* v___x_3889_; 
lean_inc_ref_n(v_toEnvExtension_3883_, 2);
v___x_3888_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite___redArg(v_toEnvExtension_3883_, v___x_3886_);
lean_dec_ref(v___x_3886_);
v___x_3889_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore___redArg(v_toEnvExtension_3883_, v___x_3888_, v___f_3267_, v_asyncMode_3884_, v___x_3879_, v___x_3281_);
v___y_3799_ = v___x_3879_;
v___y_3800_ = v___x_3889_;
goto v___jp_3798_;
}
}
else
{
lean_object* v_a_3890_; lean_object* v___x_3892_; uint8_t v_isShared_3893_; uint8_t v_isSharedCheck_3897_; 
lean_dec_ref(v___x_3285_);
lean_del_object(v___x_3278_);
lean_dec(v_fst_3275_);
lean_dec_ref(v___f_3267_);
lean_dec(v_name_3263_);
lean_dec(v_head_3247_);
lean_del_object(v___x_3245_);
lean_dec(v_head_3243_);
lean_del_object(v___x_3241_);
v_a_3890_ = lean_ctor_get(v___x_3880_, 0);
v_isSharedCheck_3897_ = !lean_is_exclusive(v___x_3880_);
if (v_isSharedCheck_3897_ == 0)
{
v___x_3892_ = v___x_3880_;
v_isShared_3893_ = v_isSharedCheck_3897_;
goto v_resetjp_3891_;
}
else
{
lean_inc(v_a_3890_);
lean_dec(v___x_3880_);
v___x_3892_ = lean_box(0);
v_isShared_3893_ = v_isSharedCheck_3897_;
goto v_resetjp_3891_;
}
v_resetjp_3891_:
{
lean_object* v___x_3895_; 
if (v_isShared_3893_ == 0)
{
v___x_3895_ = v___x_3892_;
goto v_reusejp_3894_;
}
else
{
lean_object* v_reuseFailAlloc_3896_; 
v_reuseFailAlloc_3896_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3896_, 0, v_a_3890_);
v___x_3895_ = v_reuseFailAlloc_3896_;
goto v_reusejp_3894_;
}
v_reusejp_3894_:
{
return v___x_3895_;
}
}
}
}
}
else
{
lean_object* v_a_3899_; lean_object* v___x_3901_; uint8_t v_isShared_3902_; uint8_t v_isSharedCheck_3906_; 
lean_dec_ref(v___x_3285_);
lean_del_object(v___x_3278_);
lean_dec(v_fst_3275_);
lean_dec_ref(v___f_3267_);
lean_dec(v_importArts_3265_);
lean_dec(v_name_3263_);
lean_dec(v_head_3247_);
lean_del_object(v___x_3245_);
lean_dec(v_head_3243_);
lean_del_object(v___x_3241_);
v_a_3899_ = lean_ctor_get(v___x_3620_, 0);
v_isSharedCheck_3906_ = !lean_is_exclusive(v___x_3620_);
if (v_isSharedCheck_3906_ == 0)
{
v___x_3901_ = v___x_3620_;
v_isShared_3902_ = v_isSharedCheck_3906_;
goto v_resetjp_3900_;
}
else
{
lean_inc(v_a_3899_);
lean_dec(v___x_3620_);
v___x_3901_ = lean_box(0);
v_isShared_3902_ = v_isSharedCheck_3906_;
goto v_resetjp_3900_;
}
v_resetjp_3900_:
{
lean_object* v___x_3904_; 
if (v_isShared_3902_ == 0)
{
v___x_3904_ = v___x_3901_;
goto v_reusejp_3903_;
}
else
{
lean_object* v_reuseFailAlloc_3905_; 
v_reuseFailAlloc_3905_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3905_, 0, v_a_3899_);
v___x_3904_ = v_reuseFailAlloc_3905_;
goto v_reusejp_3903_;
}
v_reusejp_3903_:
{
return v___x_3904_;
}
}
}
v___jp_3286_:
{
lean_object* v___x_3309_; lean_object* v_messages_3310_; lean_object* v_env_3311_; lean_object* v___x_3313_; uint8_t v_isShared_3314_; uint8_t v_isSharedCheck_3437_; 
v___x_3309_ = lean_st_ref_get(v___y_3297_);
lean_dec(v___y_3297_);
v_messages_3310_ = lean_ctor_get(v___x_3309_, 7);
v_env_3311_ = lean_ctor_get(v___x_3309_, 0);
v_isSharedCheck_3437_ = !lean_is_exclusive(v___x_3309_);
if (v_isSharedCheck_3437_ == 0)
{
lean_object* v_unused_3438_; lean_object* v_unused_3439_; lean_object* v_unused_3440_; lean_object* v_unused_3441_; lean_object* v_unused_3442_; lean_object* v_unused_3443_; lean_object* v_unused_3444_; lean_object* v_unused_3445_; 
v_unused_3438_ = lean_ctor_get(v___x_3309_, 9);
lean_dec(v_unused_3438_);
v_unused_3439_ = lean_ctor_get(v___x_3309_, 8);
lean_dec(v_unused_3439_);
v_unused_3440_ = lean_ctor_get(v___x_3309_, 6);
lean_dec(v_unused_3440_);
v_unused_3441_ = lean_ctor_get(v___x_3309_, 5);
lean_dec(v_unused_3441_);
v_unused_3442_ = lean_ctor_get(v___x_3309_, 4);
lean_dec(v_unused_3442_);
v_unused_3443_ = lean_ctor_get(v___x_3309_, 3);
lean_dec(v_unused_3443_);
v_unused_3444_ = lean_ctor_get(v___x_3309_, 2);
lean_dec(v_unused_3444_);
v_unused_3445_ = lean_ctor_get(v___x_3309_, 1);
lean_dec(v_unused_3445_);
v___x_3313_ = v___x_3309_;
v_isShared_3314_ = v_isSharedCheck_3437_;
goto v_resetjp_3312_;
}
else
{
lean_inc(v_messages_3310_);
lean_inc(v_env_3311_);
lean_dec(v___x_3309_);
v___x_3313_ = lean_box(0);
v_isShared_3314_ = v_isSharedCheck_3437_;
goto v_resetjp_3312_;
}
v_resetjp_3312_:
{
lean_object* v_unreported_3315_; lean_object* v___x_3316_; lean_object* v___x_3317_; 
v_unreported_3315_ = lean_ctor_get(v_messages_3310_, 1);
v___x_3316_ = lean_box(0);
v___x_3317_ = l_Lean_PersistentArray_forIn___at___00main_spec__9(v_unreported_3315_, v___x_3316_);
if (lean_ptr_tag(v___x_3317_) == 0)
{
lean_object* v___x_3319_; uint8_t v_isShared_3320_; uint8_t v_isSharedCheck_3427_; 
v_isSharedCheck_3427_ = !lean_is_exclusive(v___x_3317_);
if (v_isSharedCheck_3427_ == 0)
{
lean_object* v_unused_3428_; 
v_unused_3428_ = lean_ctor_get(v___x_3317_, 0);
lean_dec(v_unused_3428_);
v___x_3319_ = v___x_3317_;
v_isShared_3320_ = v_isSharedCheck_3427_;
goto v_resetjp_3318_;
}
else
{
lean_dec(v___x_3317_);
v___x_3319_ = lean_box(0);
v_isShared_3320_ = v_isSharedCheck_3427_;
goto v_resetjp_3318_;
}
v_resetjp_3318_:
{
uint8_t v___x_3321_; 
v___x_3321_ = l_Lean_MessageLog_hasErrors(v_messages_3310_);
lean_dec_ref(v_messages_3310_);
if (v___x_3321_ == 0)
{
lean_object* v___x_3322_; lean_object* v___x_3323_; lean_object* v___x_3324_; 
lean_del_object(v___x_3319_);
v___x_3322_ = ((lean_object*)(l_main___closed__13));
lean_inc(v_head_3243_);
v___x_3323_ = l_System_FilePath_addExtension(v_head_3243_, v___x_3322_);
lean_inc_ref(v_env_3311_);
v___x_3324_ = l___private_LeanIR_0__mkIRSigData(v_env_3311_);
if (lean_ptr_tag(v___x_3324_) == 0)
{
lean_object* v_a_3325_; lean_object* v___x_3326_; 
v_a_3325_ = lean_ctor_get(v___x_3324_, 0);
lean_inc(v_a_3325_);
lean_dec_ref_known(v___x_3324_, 1);
lean_inc_ref(v_env_3311_);
v___x_3326_ = l___private_LeanIR_0__mkIRData(v_env_3311_);
if (lean_ptr_tag(v___x_3326_) == 0)
{
lean_object* v_a_3327_; lean_object* v___x_3328_; lean_object* v___x_3329_; lean_object* v___x_3330_; lean_object* v___x_3332_; 
v_a_3327_ = lean_ctor_get(v___x_3326_, 0);
lean_inc(v_a_3327_);
lean_dec_ref_known(v___x_3326_, 1);
v___x_3328_ = l_Lean_Environment_mainModule(v_env_3311_);
v___x_3329_ = ((lean_object*)(l_main___closed__15));
v___x_3330_ = l_Lean_Name_append(v___x_3328_, v___x_3329_);
if (v_isShared_3279_ == 0)
{
lean_ctor_set(v___x_3278_, 1, v_a_3325_);
lean_ctor_set(v___x_3278_, 0, v___x_3323_);
v___x_3332_ = v___x_3278_;
goto v_reusejp_3331_;
}
else
{
lean_object* v_reuseFailAlloc_3406_; 
v_reuseFailAlloc_3406_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3406_, 0, v___x_3323_);
lean_ctor_set(v_reuseFailAlloc_3406_, 1, v_a_3325_);
v___x_3332_ = v_reuseFailAlloc_3406_;
goto v_reusejp_3331_;
}
v_reusejp_3331_:
{
lean_object* v___x_3334_; 
lean_inc(v_head_3243_);
if (v_isShared_3246_ == 0)
{
lean_ctor_set_tag(v___x_3245_, 0);
lean_ctor_set(v___x_3245_, 1, v_a_3327_);
v___x_3334_ = v___x_3245_;
goto v_reusejp_3333_;
}
else
{
lean_object* v_reuseFailAlloc_3405_; 
v_reuseFailAlloc_3405_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3405_, 0, v_head_3243_);
lean_ctor_set(v_reuseFailAlloc_3405_, 1, v_a_3327_);
v___x_3334_ = v_reuseFailAlloc_3405_;
goto v_reusejp_3333_;
}
v_reusejp_3333_:
{
lean_object* v___x_3335_; lean_object* v___x_3336_; lean_object* v___x_3337_; lean_object* v___x_3338_; lean_object* v___x_3339_; 
v___x_3335_ = lean_unsigned_to_nat(2u);
v___x_3336_ = lean_mk_empty_array_with_capacity(v___x_3335_);
v___x_3337_ = lean_array_push(v___x_3336_, v___x_3332_);
v___x_3338_ = lean_array_push(v___x_3337_, v___x_3334_);
v___x_3339_ = l_Lean_saveModuleDataParts(v___x_3330_, v___x_3338_);
lean_dec(v___x_3330_);
if (lean_ptr_tag(v___x_3339_) == 0)
{
uint8_t v___x_3340_; lean_object* v___x_3341_; 
lean_dec_ref_known(v___x_3339_, 1);
v___x_3340_ = 1;
v___x_3341_ = lean_io_prim_handle_mk(v_head_3247_, v___x_3340_);
if (lean_ptr_tag(v___x_3341_) == 0)
{
lean_object* v_a_3342_; lean_object* v___x_3343_; lean_object* v___x_3344_; uint16_t v___x_3345_; lean_object* v___x_3347_; 
lean_dec(v_head_3247_);
v_a_3342_ = lean_ctor_get(v___x_3341_, 0);
lean_inc(v_a_3342_);
lean_dec_ref_known(v___x_3341_, 1);
v___x_3343_ = ((lean_object*)(l_main___closed__16));
v___x_3344_ = l_Lean_Core_getMaxHeartbeats(v___y_3301_);
v___x_3345_ = l_Lean_OptionFlags_ofOptions(v___y_3301_);
lean_inc_ref(v___y_3306_);
lean_inc_ref(v___y_3307_);
lean_inc_ref(v___y_3305_);
lean_inc_ref(v___y_3299_);
lean_inc_ref(v___y_3302_);
lean_inc_ref(v___y_3308_);
lean_inc_ref(v___y_3298_);
lean_inc(v___y_3304_);
lean_inc_ref(v_env_3311_);
if (v_isShared_3314_ == 0)
{
lean_ctor_set(v___x_3313_, 9, v___y_3306_);
lean_ctor_set(v___x_3313_, 8, v___y_3307_);
lean_ctor_set(v___x_3313_, 7, v___y_3305_);
lean_ctor_set(v___x_3313_, 6, v___y_3299_);
lean_ctor_set(v___x_3313_, 5, v___y_3302_);
lean_ctor_set(v___x_3313_, 4, v___y_3308_);
lean_ctor_set(v___x_3313_, 3, v___y_3300_);
lean_ctor_set(v___x_3313_, 2, v___y_3298_);
lean_ctor_set(v___x_3313_, 1, v___y_3304_);
v___x_3347_ = v___x_3313_;
goto v_reusejp_3346_;
}
else
{
lean_object* v_reuseFailAlloc_3374_; 
v_reuseFailAlloc_3374_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3374_, 0, v_env_3311_);
lean_ctor_set(v_reuseFailAlloc_3374_, 1, v___y_3304_);
lean_ctor_set(v_reuseFailAlloc_3374_, 2, v___y_3298_);
lean_ctor_set(v_reuseFailAlloc_3374_, 3, v___y_3300_);
lean_ctor_set(v_reuseFailAlloc_3374_, 4, v___y_3308_);
lean_ctor_set(v_reuseFailAlloc_3374_, 5, v___y_3302_);
lean_ctor_set(v_reuseFailAlloc_3374_, 6, v___y_3299_);
lean_ctor_set(v_reuseFailAlloc_3374_, 7, v___y_3305_);
lean_ctor_set(v_reuseFailAlloc_3374_, 8, v___y_3307_);
lean_ctor_set(v_reuseFailAlloc_3374_, 9, v___y_3306_);
v___x_3347_ = v_reuseFailAlloc_3374_;
goto v_reusejp_3346_;
}
v_reusejp_3346_:
{
lean_object* v___x_3348_; lean_object* v___x_3349_; lean_object* v___x_3350_; lean_object* v___x_3351_; lean_object* v___x_3352_; lean_object* v___f_3353_; lean_object* v___x_3354_; 
v___x_3348_ = lean_box(v___x_3345_);
v___x_3349_ = lean_box(v___y_3287_);
v___x_3350_ = lean_box(v___x_3268_);
v___x_3351_ = lean_box(v___y_3295_);
v___x_3352_ = lean_box(v___x_3321_);
lean_inc_ref(v___y_3291_);
lean_inc_ref(v___y_3290_);
v___f_3353_ = lean_alloc_closure((void*)(l_main___lam__2___boxed), 20, 19);
lean_closure_set(v___f_3353_, 0, v___x_3347_);
lean_closure_set(v___f_3353_, 1, v___y_3290_);
lean_closure_set(v___f_3353_, 2, v___x_3348_);
lean_closure_set(v___f_3353_, 3, v_name_3263_);
lean_closure_set(v___f_3353_, 4, v_a_3342_);
lean_closure_set(v___f_3353_, 5, v___x_3349_);
lean_closure_set(v___f_3353_, 6, v___y_3291_);
lean_closure_set(v___f_3353_, 7, v_head_3243_);
lean_closure_set(v___f_3353_, 8, v___y_3296_);
lean_closure_set(v___f_3353_, 9, v___y_3292_);
lean_closure_set(v___f_3353_, 10, v___y_3293_);
lean_closure_set(v___f_3353_, 11, v___x_3344_);
lean_closure_set(v___f_3353_, 12, v___y_3289_);
lean_closure_set(v___f_3353_, 13, v___y_3288_);
lean_closure_set(v___f_3353_, 14, v___x_3284_);
lean_closure_set(v___f_3353_, 15, v___y_3294_);
lean_closure_set(v___f_3353_, 16, v___x_3350_);
lean_closure_set(v___f_3353_, 17, v___x_3351_);
lean_closure_set(v___f_3353_, 18, v___x_3352_);
v___x_3354_ = l_Lean_profileitIOUnsafe___redArg(v___x_3343_, v___x_3285_, v___f_3353_, v___y_3303_);
lean_dec_ref(v___x_3285_);
if (lean_ptr_tag(v___x_3354_) == 0)
{
lean_object* v___x_3355_; uint8_t v___x_3356_; 
lean_dec_ref_known(v___x_3354_, 1);
v___x_3355_ = lean_display_cumulative_profiling_times();
v___x_3356_ = lean_unbox(v_fst_3275_);
lean_dec(v_fst_3275_);
if (v___x_3356_ == 0)
{
lean_dec_ref(v_env_3311_);
goto v___jp_3234_;
}
else
{
lean_object* v___x_3357_; 
v___x_3357_ = l_Lean_Environment_displayStats(v_env_3311_);
lean_dec_ref(v_env_3311_);
if (lean_ptr_tag(v___x_3357_) == 0)
{
lean_dec_ref_known(v___x_3357_, 1);
goto v___jp_3234_;
}
else
{
lean_object* v_a_3358_; lean_object* v___x_3360_; uint8_t v_isShared_3361_; uint8_t v_isSharedCheck_3365_; 
v_a_3358_ = lean_ctor_get(v___x_3357_, 0);
v_isSharedCheck_3365_ = !lean_is_exclusive(v___x_3357_);
if (v_isSharedCheck_3365_ == 0)
{
v___x_3360_ = v___x_3357_;
v_isShared_3361_ = v_isSharedCheck_3365_;
goto v_resetjp_3359_;
}
else
{
lean_inc(v_a_3358_);
lean_dec(v___x_3357_);
v___x_3360_ = lean_box(0);
v_isShared_3361_ = v_isSharedCheck_3365_;
goto v_resetjp_3359_;
}
v_resetjp_3359_:
{
lean_object* v___x_3363_; 
if (v_isShared_3361_ == 0)
{
v___x_3363_ = v___x_3360_;
goto v_reusejp_3362_;
}
else
{
lean_object* v_reuseFailAlloc_3364_; 
v_reuseFailAlloc_3364_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3364_, 0, v_a_3358_);
v___x_3363_ = v_reuseFailAlloc_3364_;
goto v_reusejp_3362_;
}
v_reusejp_3362_:
{
return v___x_3363_;
}
}
}
}
}
else
{
lean_object* v_a_3366_; lean_object* v___x_3368_; uint8_t v_isShared_3369_; uint8_t v_isSharedCheck_3373_; 
lean_dec_ref(v_env_3311_);
lean_dec(v_fst_3275_);
v_a_3366_ = lean_ctor_get(v___x_3354_, 0);
v_isSharedCheck_3373_ = !lean_is_exclusive(v___x_3354_);
if (v_isSharedCheck_3373_ == 0)
{
v___x_3368_ = v___x_3354_;
v_isShared_3369_ = v_isSharedCheck_3373_;
goto v_resetjp_3367_;
}
else
{
lean_inc(v_a_3366_);
lean_dec(v___x_3354_);
v___x_3368_ = lean_box(0);
v_isShared_3369_ = v_isSharedCheck_3373_;
goto v_resetjp_3367_;
}
v_resetjp_3367_:
{
lean_object* v___x_3371_; 
if (v_isShared_3369_ == 0)
{
v___x_3371_ = v___x_3368_;
goto v_reusejp_3370_;
}
else
{
lean_object* v_reuseFailAlloc_3372_; 
v_reuseFailAlloc_3372_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3372_, 0, v_a_3366_);
v___x_3371_ = v_reuseFailAlloc_3372_;
goto v_reusejp_3370_;
}
v_reusejp_3370_:
{
return v___x_3371_;
}
}
}
}
}
else
{
lean_object* v___x_3375_; lean_object* v___x_3376_; lean_object* v___x_3377_; lean_object* v___x_3378_; lean_object* v___x_3379_; 
lean_dec_ref_known(v___x_3341_, 1);
lean_del_object(v___x_3313_);
lean_dec_ref(v_env_3311_);
lean_dec(v___y_3303_);
lean_dec_ref(v___y_3300_);
lean_dec_ref(v___y_3296_);
lean_dec(v___y_3294_);
lean_dec(v___y_3293_);
lean_dec(v___y_3292_);
lean_dec(v___y_3289_);
lean_dec(v___y_3288_);
lean_dec_ref(v___x_3285_);
lean_dec(v_fst_3275_);
lean_dec(v_name_3263_);
lean_dec(v_head_3243_);
v___x_3375_ = ((lean_object*)(l_main___closed__17));
v___x_3376_ = lean_string_append(v___x_3375_, v_head_3247_);
lean_dec(v_head_3247_);
v___x_3377_ = ((lean_object*)(l___private_LeanIR_0__setConfigOption___closed__1));
v___x_3378_ = lean_string_append(v___x_3376_, v___x_3377_);
v___x_3379_ = l_IO_eprintln___at___00main_spec__8(v___x_3378_);
if (lean_ptr_tag(v___x_3379_) == 0)
{
lean_object* v___x_3381_; uint8_t v_isShared_3382_; uint8_t v_isSharedCheck_3387_; 
v_isSharedCheck_3387_ = !lean_is_exclusive(v___x_3379_);
if (v_isSharedCheck_3387_ == 0)
{
lean_object* v_unused_3388_; 
v_unused_3388_ = lean_ctor_get(v___x_3379_, 0);
lean_dec(v_unused_3388_);
v___x_3381_ = v___x_3379_;
v_isShared_3382_ = v_isSharedCheck_3387_;
goto v_resetjp_3380_;
}
else
{
lean_dec(v___x_3379_);
v___x_3381_ = lean_box(0);
v_isShared_3382_ = v_isSharedCheck_3387_;
goto v_resetjp_3380_;
}
v_resetjp_3380_:
{
lean_object* v___x_3383_; lean_object* v___x_3385_; 
v___x_3383_ = l_main___boxed__const__1;
if (v_isShared_3382_ == 0)
{
lean_ctor_set(v___x_3381_, 0, v___x_3383_);
v___x_3385_ = v___x_3381_;
goto v_reusejp_3384_;
}
else
{
lean_object* v_reuseFailAlloc_3386_; 
v_reuseFailAlloc_3386_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3386_, 0, v___x_3383_);
v___x_3385_ = v_reuseFailAlloc_3386_;
goto v_reusejp_3384_;
}
v_reusejp_3384_:
{
return v___x_3385_;
}
}
}
else
{
lean_object* v_a_3389_; lean_object* v___x_3391_; uint8_t v_isShared_3392_; uint8_t v_isSharedCheck_3396_; 
v_a_3389_ = lean_ctor_get(v___x_3379_, 0);
v_isSharedCheck_3396_ = !lean_is_exclusive(v___x_3379_);
if (v_isSharedCheck_3396_ == 0)
{
v___x_3391_ = v___x_3379_;
v_isShared_3392_ = v_isSharedCheck_3396_;
goto v_resetjp_3390_;
}
else
{
lean_inc(v_a_3389_);
lean_dec(v___x_3379_);
v___x_3391_ = lean_box(0);
v_isShared_3392_ = v_isSharedCheck_3396_;
goto v_resetjp_3390_;
}
v_resetjp_3390_:
{
lean_object* v___x_3394_; 
if (v_isShared_3392_ == 0)
{
v___x_3394_ = v___x_3391_;
goto v_reusejp_3393_;
}
else
{
lean_object* v_reuseFailAlloc_3395_; 
v_reuseFailAlloc_3395_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3395_, 0, v_a_3389_);
v___x_3394_ = v_reuseFailAlloc_3395_;
goto v_reusejp_3393_;
}
v_reusejp_3393_:
{
return v___x_3394_;
}
}
}
}
}
else
{
lean_object* v_a_3397_; lean_object* v___x_3399_; uint8_t v_isShared_3400_; uint8_t v_isSharedCheck_3404_; 
lean_del_object(v___x_3313_);
lean_dec_ref(v_env_3311_);
lean_dec(v___y_3303_);
lean_dec_ref(v___y_3300_);
lean_dec_ref(v___y_3296_);
lean_dec(v___y_3294_);
lean_dec(v___y_3293_);
lean_dec(v___y_3292_);
lean_dec(v___y_3289_);
lean_dec(v___y_3288_);
lean_dec_ref(v___x_3285_);
lean_dec(v_fst_3275_);
lean_dec(v_name_3263_);
lean_dec(v_head_3247_);
lean_dec(v_head_3243_);
v_a_3397_ = lean_ctor_get(v___x_3339_, 0);
v_isSharedCheck_3404_ = !lean_is_exclusive(v___x_3339_);
if (v_isSharedCheck_3404_ == 0)
{
v___x_3399_ = v___x_3339_;
v_isShared_3400_ = v_isSharedCheck_3404_;
goto v_resetjp_3398_;
}
else
{
lean_inc(v_a_3397_);
lean_dec(v___x_3339_);
v___x_3399_ = lean_box(0);
v_isShared_3400_ = v_isSharedCheck_3404_;
goto v_resetjp_3398_;
}
v_resetjp_3398_:
{
lean_object* v___x_3402_; 
if (v_isShared_3400_ == 0)
{
v___x_3402_ = v___x_3399_;
goto v_reusejp_3401_;
}
else
{
lean_object* v_reuseFailAlloc_3403_; 
v_reuseFailAlloc_3403_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3403_, 0, v_a_3397_);
v___x_3402_ = v_reuseFailAlloc_3403_;
goto v_reusejp_3401_;
}
v_reusejp_3401_:
{
return v___x_3402_;
}
}
}
}
}
}
else
{
lean_object* v_a_3407_; lean_object* v___x_3409_; uint8_t v_isShared_3410_; uint8_t v_isSharedCheck_3414_; 
lean_dec(v_a_3325_);
lean_dec_ref(v___x_3323_);
lean_del_object(v___x_3313_);
lean_dec_ref(v_env_3311_);
lean_dec(v___y_3303_);
lean_dec_ref(v___y_3300_);
lean_dec_ref(v___y_3296_);
lean_dec(v___y_3294_);
lean_dec(v___y_3293_);
lean_dec(v___y_3292_);
lean_dec(v___y_3289_);
lean_dec(v___y_3288_);
lean_dec_ref(v___x_3285_);
lean_del_object(v___x_3278_);
lean_dec(v_fst_3275_);
lean_dec(v_name_3263_);
lean_dec(v_head_3247_);
lean_del_object(v___x_3245_);
lean_dec(v_head_3243_);
v_a_3407_ = lean_ctor_get(v___x_3326_, 0);
v_isSharedCheck_3414_ = !lean_is_exclusive(v___x_3326_);
if (v_isSharedCheck_3414_ == 0)
{
v___x_3409_ = v___x_3326_;
v_isShared_3410_ = v_isSharedCheck_3414_;
goto v_resetjp_3408_;
}
else
{
lean_inc(v_a_3407_);
lean_dec(v___x_3326_);
v___x_3409_ = lean_box(0);
v_isShared_3410_ = v_isSharedCheck_3414_;
goto v_resetjp_3408_;
}
v_resetjp_3408_:
{
lean_object* v___x_3412_; 
if (v_isShared_3410_ == 0)
{
v___x_3412_ = v___x_3409_;
goto v_reusejp_3411_;
}
else
{
lean_object* v_reuseFailAlloc_3413_; 
v_reuseFailAlloc_3413_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3413_, 0, v_a_3407_);
v___x_3412_ = v_reuseFailAlloc_3413_;
goto v_reusejp_3411_;
}
v_reusejp_3411_:
{
return v___x_3412_;
}
}
}
}
else
{
lean_object* v_a_3415_; lean_object* v___x_3417_; uint8_t v_isShared_3418_; uint8_t v_isSharedCheck_3422_; 
lean_dec_ref(v___x_3323_);
lean_del_object(v___x_3313_);
lean_dec_ref(v_env_3311_);
lean_dec(v___y_3303_);
lean_dec_ref(v___y_3300_);
lean_dec_ref(v___y_3296_);
lean_dec(v___y_3294_);
lean_dec(v___y_3293_);
lean_dec(v___y_3292_);
lean_dec(v___y_3289_);
lean_dec(v___y_3288_);
lean_dec_ref(v___x_3285_);
lean_del_object(v___x_3278_);
lean_dec(v_fst_3275_);
lean_dec(v_name_3263_);
lean_dec(v_head_3247_);
lean_del_object(v___x_3245_);
lean_dec(v_head_3243_);
v_a_3415_ = lean_ctor_get(v___x_3324_, 0);
v_isSharedCheck_3422_ = !lean_is_exclusive(v___x_3324_);
if (v_isSharedCheck_3422_ == 0)
{
v___x_3417_ = v___x_3324_;
v_isShared_3418_ = v_isSharedCheck_3422_;
goto v_resetjp_3416_;
}
else
{
lean_inc(v_a_3415_);
lean_dec(v___x_3324_);
v___x_3417_ = lean_box(0);
v_isShared_3418_ = v_isSharedCheck_3422_;
goto v_resetjp_3416_;
}
v_resetjp_3416_:
{
lean_object* v___x_3420_; 
if (v_isShared_3418_ == 0)
{
v___x_3420_ = v___x_3417_;
goto v_reusejp_3419_;
}
else
{
lean_object* v_reuseFailAlloc_3421_; 
v_reuseFailAlloc_3421_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3421_, 0, v_a_3415_);
v___x_3420_ = v_reuseFailAlloc_3421_;
goto v_reusejp_3419_;
}
v_reusejp_3419_:
{
return v___x_3420_;
}
}
}
}
else
{
lean_object* v___x_3423_; lean_object* v___x_3425_; 
lean_del_object(v___x_3313_);
lean_dec_ref(v_env_3311_);
lean_dec(v___y_3303_);
lean_dec_ref(v___y_3300_);
lean_dec_ref(v___y_3296_);
lean_dec(v___y_3294_);
lean_dec(v___y_3293_);
lean_dec(v___y_3292_);
lean_dec(v___y_3289_);
lean_dec(v___y_3288_);
lean_dec_ref(v___x_3285_);
lean_del_object(v___x_3278_);
lean_dec(v_fst_3275_);
lean_dec(v_name_3263_);
lean_dec(v_head_3247_);
lean_del_object(v___x_3245_);
lean_dec(v_head_3243_);
v___x_3423_ = l_main___boxed__const__1;
if (v_isShared_3320_ == 0)
{
lean_ctor_set(v___x_3319_, 0, v___x_3423_);
v___x_3425_ = v___x_3319_;
goto v_reusejp_3424_;
}
else
{
lean_object* v_reuseFailAlloc_3426_; 
v_reuseFailAlloc_3426_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3426_, 0, v___x_3423_);
v___x_3425_ = v_reuseFailAlloc_3426_;
goto v_reusejp_3424_;
}
v_reusejp_3424_:
{
return v___x_3425_;
}
}
}
}
else
{
lean_object* v_a_3429_; lean_object* v___x_3431_; uint8_t v_isShared_3432_; uint8_t v_isSharedCheck_3436_; 
lean_del_object(v___x_3313_);
lean_dec_ref(v_env_3311_);
lean_dec_ref(v_messages_3310_);
lean_dec(v___y_3303_);
lean_dec_ref(v___y_3300_);
lean_dec_ref(v___y_3296_);
lean_dec(v___y_3294_);
lean_dec(v___y_3293_);
lean_dec(v___y_3292_);
lean_dec(v___y_3289_);
lean_dec(v___y_3288_);
lean_dec_ref(v___x_3285_);
lean_del_object(v___x_3278_);
lean_dec(v_fst_3275_);
lean_dec(v_name_3263_);
lean_dec(v_head_3247_);
lean_del_object(v___x_3245_);
lean_dec(v_head_3243_);
v_a_3429_ = lean_ctor_get(v___x_3317_, 0);
v_isSharedCheck_3436_ = !lean_is_exclusive(v___x_3317_);
if (v_isSharedCheck_3436_ == 0)
{
v___x_3431_ = v___x_3317_;
v_isShared_3432_ = v_isSharedCheck_3436_;
goto v_resetjp_3430_;
}
else
{
lean_inc(v_a_3429_);
lean_dec(v___x_3317_);
v___x_3431_ = lean_box(0);
v_isShared_3432_ = v_isSharedCheck_3436_;
goto v_resetjp_3430_;
}
v_resetjp_3430_:
{
lean_object* v___x_3434_; 
if (v_isShared_3432_ == 0)
{
v___x_3434_ = v___x_3431_;
goto v_reusejp_3433_;
}
else
{
lean_object* v_reuseFailAlloc_3435_; 
v_reuseFailAlloc_3435_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3435_, 0, v_a_3429_);
v___x_3434_ = v_reuseFailAlloc_3435_;
goto v_reusejp_3433_;
}
v_reusejp_3433_:
{
return v___x_3434_;
}
}
}
}
}
v___jp_3446_:
{
lean_object* v___x_3481_; lean_object* v___x_3482_; lean_object* v___x_3483_; size_t v_sz_3484_; size_t v___x_3485_; lean_object* v___x_3486_; 
lean_inc_ref(v___y_3461_);
v___x_3481_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_3481_, 0, v___y_3480_);
lean_ctor_set(v___x_3481_, 1, v_nextMacroScope_3471_);
lean_ctor_set(v___x_3481_, 2, v_ngen_3472_);
lean_ctor_set(v___x_3481_, 3, v_auxDeclNGen_3473_);
lean_ctor_set(v___x_3481_, 4, v_traceState_3474_);
lean_ctor_set(v___x_3481_, 5, v___y_3461_);
lean_ctor_set(v___x_3481_, 6, v_recordedDeps_3475_);
lean_ctor_set(v___x_3481_, 7, v_messages_3476_);
lean_ctor_set(v___x_3481_, 8, v_infoState_3477_);
lean_ctor_set(v___x_3481_, 9, v_snapshotTasks_3478_);
v___x_3482_ = lean_st_ref_put(v___y_3457_, v___x_3481_);
v___x_3483_ = lean_box(0);
v_sz_3484_ = lean_array_size(v___y_3467_);
v___x_3485_ = ((size_t)0ULL);
v___x_3486_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__14(v___y_3467_, v_sz_3484_, v___x_3485_, v___x_3483_, v___y_3462_, v___y_3457_);
lean_dec_ref(v___y_3467_);
if (lean_ptr_tag(v___x_3486_) == 0)
{
lean_dec_ref_known(v___x_3486_, 1);
lean_dec_ref(v___y_3462_);
lean_dec(v___y_3457_);
v___y_3287_ = v___y_3447_;
v___y_3288_ = v___y_3448_;
v___y_3289_ = v___y_3449_;
v___y_3290_ = v___y_3450_;
v___y_3291_ = v___y_3451_;
v___y_3292_ = v___y_3452_;
v___y_3293_ = v___y_3453_;
v___y_3294_ = v___y_3454_;
v___y_3295_ = v___y_3456_;
v___y_3296_ = v___y_3455_;
v___y_3297_ = v___y_3466_;
v___y_3298_ = v___y_3458_;
v___y_3299_ = v___y_3459_;
v___y_3300_ = v___y_3460_;
v___y_3301_ = v___y_3468_;
v___y_3302_ = v___y_3461_;
v___y_3303_ = v___y_3469_;
v___y_3304_ = v___y_3470_;
v___y_3305_ = v___y_3463_;
v___y_3306_ = v___y_3465_;
v___y_3307_ = v___y_3464_;
v___y_3308_ = v___y_3479_;
goto v___jp_3286_;
}
else
{
lean_object* v_a_3487_; uint8_t v___x_3488_; 
v_a_3487_ = lean_ctor_get(v___x_3486_, 0);
lean_inc(v_a_3487_);
lean_dec_ref_known(v___x_3486_, 1);
v___x_3488_ = l_Lean_Exception_isInterrupt(v_a_3487_);
if (v___x_3488_ == 0)
{
lean_object* v___x_3489_; lean_object* v___x_3490_; 
v___x_3489_ = l_Lean_Exception_toMessageData(v_a_3487_);
lean_dec(v_a_3487_);
v___x_3490_ = l_Lean_logError___at___00main_spec__15(v___x_3489_, v___y_3462_, v___y_3457_);
lean_dec(v___y_3457_);
lean_dec_ref(v___y_3462_);
if (lean_ptr_tag(v___x_3490_) == 0)
{
lean_dec_ref_known(v___x_3490_, 1);
v___y_3287_ = v___y_3447_;
v___y_3288_ = v___y_3448_;
v___y_3289_ = v___y_3449_;
v___y_3290_ = v___y_3450_;
v___y_3291_ = v___y_3451_;
v___y_3292_ = v___y_3452_;
v___y_3293_ = v___y_3453_;
v___y_3294_ = v___y_3454_;
v___y_3295_ = v___y_3456_;
v___y_3296_ = v___y_3455_;
v___y_3297_ = v___y_3466_;
v___y_3298_ = v___y_3458_;
v___y_3299_ = v___y_3459_;
v___y_3300_ = v___y_3460_;
v___y_3301_ = v___y_3468_;
v___y_3302_ = v___y_3461_;
v___y_3303_ = v___y_3469_;
v___y_3304_ = v___y_3470_;
v___y_3305_ = v___y_3463_;
v___y_3306_ = v___y_3465_;
v___y_3307_ = v___y_3464_;
v___y_3308_ = v___y_3479_;
goto v___jp_3286_;
}
else
{
lean_object* v___x_3491_; lean_object* v___x_3492_; 
lean_dec_ref_known(v___x_3490_, 1);
lean_dec(v___y_3469_);
lean_dec(v___y_3466_);
lean_dec_ref(v___y_3460_);
lean_dec_ref(v___y_3455_);
lean_dec(v___y_3454_);
lean_dec(v___y_3453_);
lean_dec(v___y_3452_);
lean_dec(v___y_3449_);
lean_dec(v___y_3448_);
lean_dec_ref(v___x_3285_);
lean_del_object(v___x_3278_);
lean_dec(v_fst_3275_);
lean_dec(v_name_3263_);
lean_dec(v_head_3247_);
lean_del_object(v___x_3245_);
lean_dec(v_head_3243_);
v___x_3491_ = lean_obj_once(&l_main___closed__21, &l_main___closed__21_once, _init_l_main___closed__21);
v___x_3492_ = l_panic___at___00main_spec__7(v___x_3491_);
return v___x_3492_;
}
}
else
{
lean_dec(v_a_3487_);
lean_dec_ref(v___y_3462_);
lean_dec(v___y_3457_);
v___y_3287_ = v___y_3447_;
v___y_3288_ = v___y_3448_;
v___y_3289_ = v___y_3449_;
v___y_3290_ = v___y_3450_;
v___y_3291_ = v___y_3451_;
v___y_3292_ = v___y_3452_;
v___y_3293_ = v___y_3453_;
v___y_3294_ = v___y_3454_;
v___y_3295_ = v___y_3456_;
v___y_3296_ = v___y_3455_;
v___y_3297_ = v___y_3466_;
v___y_3298_ = v___y_3458_;
v___y_3299_ = v___y_3459_;
v___y_3300_ = v___y_3460_;
v___y_3301_ = v___y_3468_;
v___y_3302_ = v___y_3461_;
v___y_3303_ = v___y_3469_;
v___y_3304_ = v___y_3470_;
v___y_3305_ = v___y_3463_;
v___y_3306_ = v___y_3465_;
v___y_3307_ = v___y_3464_;
v___y_3308_ = v___y_3479_;
goto v___jp_3286_;
}
}
}
v___jp_3493_:
{
lean_object* v___x_3535_; lean_object* v___x_3536_; lean_object* v___x_3537_; lean_object* v___x_3538_; lean_object* v___x_3539_; lean_object* v_env_3540_; lean_object* v_nextMacroScope_3541_; lean_object* v_ngen_3542_; lean_object* v_auxDeclNGen_3543_; lean_object* v_traceState_3544_; lean_object* v_recordedDeps_3545_; lean_object* v_messages_3546_; lean_object* v_infoState_3547_; lean_object* v_snapshotTasks_3548_; lean_object* v___x_3549_; uint8_t v___x_3550_; 
v___x_3535_ = l_Lean_maxRecDepth;
v___x_3536_ = l_Lean_Option_get___at___00main_spec__10(v___x_3285_, v___x_3535_);
lean_inc_ref(v___x_3285_);
v___x_3537_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_3537_, 0, v_fileName_3519_);
lean_ctor_set(v___x_3537_, 1, v_fileMap_3520_);
lean_ctor_set(v___x_3537_, 2, v___x_3285_);
lean_ctor_set(v___x_3537_, 3, v___x_3536_);
lean_ctor_set(v___x_3537_, 4, v_currNamespace_3521_);
lean_ctor_set(v___x_3537_, 5, v_openDecls_3522_);
lean_ctor_set(v___x_3537_, 6, v_initHeartbeats_3523_);
lean_ctor_set(v___x_3537_, 7, v_maxHeartbeats_3524_);
lean_ctor_set(v___x_3537_, 8, v_quotContext_3525_);
lean_ctor_set(v___x_3537_, 9, v_currMacroScope_3526_);
lean_ctor_set(v___x_3537_, 10, v_cancelTk_x3f_3527_);
lean_ctor_set(v___x_3537_, 11, v_inheritedTraceOptions_3528_);
v___x_3538_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_3538_, 0, v___x_3537_);
lean_ctor_set(v___x_3538_, 1, v_currRecDepth_3529_);
lean_ctor_set(v___x_3538_, 2, v_ref_3530_);
lean_ctor_set_uint16(v___x_3538_, sizeof(void*)*3, v___y_3517_);
lean_ctor_set_uint8(v___x_3538_, sizeof(void*)*3 + 2, v_suppressElabErrors_3531_);
lean_ctor_set_uint8(v___x_3538_, sizeof(void*)*3 + 3, v_checkDeprecated_3532_);
lean_ctor_set_uint8(v___x_3538_, sizeof(void*)*3 + 4, v_isRecordingDeps_3533_);
v___x_3539_ = lean_st_ref_take(v___y_3534_);
v_env_3540_ = lean_ctor_get(v___x_3539_, 0);
lean_inc_ref(v_env_3540_);
v_nextMacroScope_3541_ = lean_ctor_get(v___x_3539_, 1);
lean_inc(v_nextMacroScope_3541_);
v_ngen_3542_ = lean_ctor_get(v___x_3539_, 2);
lean_inc_ref(v_ngen_3542_);
v_auxDeclNGen_3543_ = lean_ctor_get(v___x_3539_, 3);
lean_inc_ref(v_auxDeclNGen_3543_);
v_traceState_3544_ = lean_ctor_get(v___x_3539_, 4);
lean_inc_ref(v_traceState_3544_);
v_recordedDeps_3545_ = lean_ctor_get(v___x_3539_, 6);
lean_inc_ref(v_recordedDeps_3545_);
v_messages_3546_ = lean_ctor_get(v___x_3539_, 7);
lean_inc_ref(v_messages_3546_);
v_infoState_3547_ = lean_ctor_get(v___x_3539_, 8);
lean_inc_ref(v_infoState_3547_);
v_snapshotTasks_3548_ = lean_ctor_get(v___x_3539_, 9);
lean_inc_ref(v_snapshotTasks_3548_);
lean_dec(v___x_3539_);
v___x_3549_ = lean_array_get_size(v___y_3513_);
v___x_3550_ = lean_nat_dec_lt(v___x_3284_, v___x_3549_);
if (v___x_3550_ == 0)
{
lean_object* v___x_3551_; 
lean_inc_ref(v___y_3504_);
v___x_3551_ = l_Lean_SimplePersistentEnvExtension_setState___redArg(v___y_3504_, v_env_3540_, v___x_3259_);
v___y_3447_ = v___y_3494_;
v___y_3448_ = v___y_3495_;
v___y_3449_ = v___y_3496_;
v___y_3450_ = v___y_3497_;
v___y_3451_ = v___y_3498_;
v___y_3452_ = v___y_3499_;
v___y_3453_ = v___y_3500_;
v___y_3454_ = v___y_3501_;
v___y_3455_ = v___y_3503_;
v___y_3456_ = v___y_3502_;
v___y_3457_ = v___y_3534_;
v___y_3458_ = v___y_3505_;
v___y_3459_ = v___y_3506_;
v___y_3460_ = v___y_3507_;
v___y_3461_ = v___y_3508_;
v___y_3462_ = v___x_3538_;
v___y_3463_ = v___y_3509_;
v___y_3464_ = v___y_3510_;
v___y_3465_ = v___y_3511_;
v___y_3466_ = v___y_3512_;
v___y_3467_ = v___y_3513_;
v___y_3468_ = v___y_3514_;
v___y_3469_ = v___y_3515_;
v___y_3470_ = v___y_3516_;
v_nextMacroScope_3471_ = v_nextMacroScope_3541_;
v_ngen_3472_ = v_ngen_3542_;
v_auxDeclNGen_3473_ = v_auxDeclNGen_3543_;
v_traceState_3474_ = v_traceState_3544_;
v_recordedDeps_3475_ = v_recordedDeps_3545_;
v_messages_3476_ = v_messages_3546_;
v_infoState_3477_ = v_infoState_3547_;
v_snapshotTasks_3478_ = v_snapshotTasks_3548_;
v___y_3479_ = v___y_3518_;
v___y_3480_ = v___x_3551_;
goto v___jp_3446_;
}
else
{
size_t v___x_3552_; size_t v___x_3553_; lean_object* v___x_3554_; lean_object* v___x_3555_; 
v___x_3552_ = ((size_t)0ULL);
v___x_3553_ = lean_usize_of_nat(v___x_3549_);
v___x_3554_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__16(v___y_3513_, v___x_3552_, v___x_3553_, v___x_3259_);
lean_inc_ref(v___y_3504_);
v___x_3555_ = l_Lean_SimplePersistentEnvExtension_setState___redArg(v___y_3504_, v_env_3540_, v___x_3554_);
v___y_3447_ = v___y_3494_;
v___y_3448_ = v___y_3495_;
v___y_3449_ = v___y_3496_;
v___y_3450_ = v___y_3497_;
v___y_3451_ = v___y_3498_;
v___y_3452_ = v___y_3499_;
v___y_3453_ = v___y_3500_;
v___y_3454_ = v___y_3501_;
v___y_3455_ = v___y_3503_;
v___y_3456_ = v___y_3502_;
v___y_3457_ = v___y_3534_;
v___y_3458_ = v___y_3505_;
v___y_3459_ = v___y_3506_;
v___y_3460_ = v___y_3507_;
v___y_3461_ = v___y_3508_;
v___y_3462_ = v___x_3538_;
v___y_3463_ = v___y_3509_;
v___y_3464_ = v___y_3510_;
v___y_3465_ = v___y_3511_;
v___y_3466_ = v___y_3512_;
v___y_3467_ = v___y_3513_;
v___y_3468_ = v___y_3514_;
v___y_3469_ = v___y_3515_;
v___y_3470_ = v___y_3516_;
v_nextMacroScope_3471_ = v_nextMacroScope_3541_;
v_ngen_3472_ = v_ngen_3542_;
v_auxDeclNGen_3473_ = v_auxDeclNGen_3543_;
v_traceState_3474_ = v_traceState_3544_;
v_recordedDeps_3475_ = v_recordedDeps_3545_;
v_messages_3476_ = v_messages_3546_;
v_infoState_3477_ = v_infoState_3547_;
v_snapshotTasks_3478_ = v_snapshotTasks_3548_;
v___y_3479_ = v___y_3518_;
v___y_3480_ = v___x_3555_;
goto v___jp_3446_;
}
}
v___jp_3556_:
{
lean_object* v___x_3584_; lean_object* v_env_3585_; lean_object* v_nextMacroScope_3586_; lean_object* v_ngen_3587_; lean_object* v_auxDeclNGen_3588_; lean_object* v_traceState_3589_; lean_object* v_recordedDeps_3590_; lean_object* v_messages_3591_; lean_object* v_infoState_3592_; lean_object* v_snapshotTasks_3593_; lean_object* v___x_3595_; uint8_t v_isShared_3596_; uint8_t v_isSharedCheck_3618_; 
v___x_3584_ = lean_st_ref_take(v___y_3577_);
v_env_3585_ = lean_ctor_get(v___x_3584_, 0);
v_nextMacroScope_3586_ = lean_ctor_get(v___x_3584_, 1);
v_ngen_3587_ = lean_ctor_get(v___x_3584_, 2);
v_auxDeclNGen_3588_ = lean_ctor_get(v___x_3584_, 3);
v_traceState_3589_ = lean_ctor_get(v___x_3584_, 4);
v_recordedDeps_3590_ = lean_ctor_get(v___x_3584_, 6);
v_messages_3591_ = lean_ctor_get(v___x_3584_, 7);
v_infoState_3592_ = lean_ctor_get(v___x_3584_, 8);
v_snapshotTasks_3593_ = lean_ctor_get(v___x_3584_, 9);
v_isSharedCheck_3618_ = !lean_is_exclusive(v___x_3584_);
if (v_isSharedCheck_3618_ == 0)
{
lean_object* v_unused_3619_; 
v_unused_3619_ = lean_ctor_get(v___x_3584_, 5);
lean_dec(v_unused_3619_);
v___x_3595_ = v___x_3584_;
v_isShared_3596_ = v_isSharedCheck_3618_;
goto v_resetjp_3594_;
}
else
{
lean_inc(v_snapshotTasks_3593_);
lean_inc(v_infoState_3592_);
lean_inc(v_messages_3591_);
lean_inc(v_recordedDeps_3590_);
lean_inc(v_traceState_3589_);
lean_inc(v_auxDeclNGen_3588_);
lean_inc(v_ngen_3587_);
lean_inc(v_nextMacroScope_3586_);
lean_inc(v_env_3585_);
lean_dec(v___x_3584_);
v___x_3595_ = lean_box(0);
v_isShared_3596_ = v_isSharedCheck_3618_;
goto v_resetjp_3594_;
}
v_resetjp_3594_:
{
lean_object* v___x_3597_; lean_object* v___x_3599_; 
v___x_3597_ = l_Lean_Kernel_enableDiag(v_env_3585_, v___y_3571_);
lean_inc_ref(v___y_3573_);
if (v_isShared_3596_ == 0)
{
lean_ctor_set(v___x_3595_, 5, v___y_3573_);
lean_ctor_set(v___x_3595_, 0, v___x_3597_);
v___x_3599_ = v___x_3595_;
goto v_reusejp_3598_;
}
else
{
lean_object* v_reuseFailAlloc_3617_; 
v_reuseFailAlloc_3617_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3617_, 0, v___x_3597_);
lean_ctor_set(v_reuseFailAlloc_3617_, 1, v_nextMacroScope_3586_);
lean_ctor_set(v_reuseFailAlloc_3617_, 2, v_ngen_3587_);
lean_ctor_set(v_reuseFailAlloc_3617_, 3, v_auxDeclNGen_3588_);
lean_ctor_set(v_reuseFailAlloc_3617_, 4, v_traceState_3589_);
lean_ctor_set(v_reuseFailAlloc_3617_, 5, v___y_3573_);
lean_ctor_set(v_reuseFailAlloc_3617_, 6, v_recordedDeps_3590_);
lean_ctor_set(v_reuseFailAlloc_3617_, 7, v_messages_3591_);
lean_ctor_set(v_reuseFailAlloc_3617_, 8, v_infoState_3592_);
lean_ctor_set(v_reuseFailAlloc_3617_, 9, v_snapshotTasks_3593_);
v___x_3599_ = v_reuseFailAlloc_3617_;
goto v_reusejp_3598_;
}
v_reusejp_3598_:
{
lean_object* v___x_3600_; lean_object* v_toCold_3601_; lean_object* v_currRecDepth_3602_; lean_object* v_ref_3603_; uint8_t v_suppressElabErrors_3604_; uint8_t v_checkDeprecated_3605_; uint8_t v_isRecordingDeps_3606_; lean_object* v_fileName_3607_; lean_object* v_fileMap_3608_; lean_object* v_currNamespace_3609_; lean_object* v_openDecls_3610_; lean_object* v_initHeartbeats_3611_; lean_object* v_maxHeartbeats_3612_; lean_object* v_quotContext_3613_; lean_object* v_currMacroScope_3614_; lean_object* v_cancelTk_x3f_3615_; lean_object* v_inheritedTraceOptions_3616_; 
v___x_3600_ = lean_st_ref_put(v___y_3577_, v___x_3599_);
v_toCold_3601_ = lean_ctor_get(v___y_3569_, 0);
lean_inc_ref(v_toCold_3601_);
v_currRecDepth_3602_ = lean_ctor_get(v___y_3569_, 1);
lean_inc(v_currRecDepth_3602_);
v_ref_3603_ = lean_ctor_get(v___y_3569_, 2);
lean_inc(v_ref_3603_);
v_suppressElabErrors_3604_ = lean_ctor_get_uint8(v___y_3569_, sizeof(void*)*3 + 2);
v_checkDeprecated_3605_ = lean_ctor_get_uint8(v___y_3569_, sizeof(void*)*3 + 3);
v_isRecordingDeps_3606_ = lean_ctor_get_uint8(v___y_3569_, sizeof(void*)*3 + 4);
lean_dec_ref(v___y_3569_);
v_fileName_3607_ = lean_ctor_get(v_toCold_3601_, 0);
lean_inc_ref(v_fileName_3607_);
v_fileMap_3608_ = lean_ctor_get(v_toCold_3601_, 1);
lean_inc_ref(v_fileMap_3608_);
v_currNamespace_3609_ = lean_ctor_get(v_toCold_3601_, 4);
lean_inc(v_currNamespace_3609_);
v_openDecls_3610_ = lean_ctor_get(v_toCold_3601_, 5);
lean_inc(v_openDecls_3610_);
v_initHeartbeats_3611_ = lean_ctor_get(v_toCold_3601_, 6);
lean_inc(v_initHeartbeats_3611_);
v_maxHeartbeats_3612_ = lean_ctor_get(v_toCold_3601_, 7);
lean_inc(v_maxHeartbeats_3612_);
v_quotContext_3613_ = lean_ctor_get(v_toCold_3601_, 8);
lean_inc(v_quotContext_3613_);
v_currMacroScope_3614_ = lean_ctor_get(v_toCold_3601_, 9);
lean_inc(v_currMacroScope_3614_);
v_cancelTk_x3f_3615_ = lean_ctor_get(v_toCold_3601_, 10);
lean_inc(v_cancelTk_x3f_3615_);
v_inheritedTraceOptions_3616_ = lean_ctor_get(v_toCold_3601_, 11);
lean_inc_ref(v_inheritedTraceOptions_3616_);
lean_dec_ref(v_toCold_3601_);
lean_inc(v___y_3577_);
v___y_3494_ = v___y_3557_;
v___y_3495_ = v___y_3558_;
v___y_3496_ = v___y_3559_;
v___y_3497_ = v___y_3560_;
v___y_3498_ = v___y_3561_;
v___y_3499_ = v___y_3562_;
v___y_3500_ = v___y_3563_;
v___y_3501_ = v___y_3564_;
v___y_3502_ = v___y_3566_;
v___y_3503_ = v___y_3565_;
v___y_3504_ = v___y_3567_;
v___y_3505_ = v___y_3568_;
v___y_3506_ = v___y_3570_;
v___y_3507_ = v___y_3572_;
v___y_3508_ = v___y_3573_;
v___y_3509_ = v___y_3574_;
v___y_3510_ = v___y_3575_;
v___y_3511_ = v___y_3576_;
v___y_3512_ = v___y_3577_;
v___y_3513_ = v___y_3578_;
v___y_3514_ = v___y_3579_;
v___y_3515_ = v___y_3581_;
v___y_3516_ = v___y_3580_;
v___y_3517_ = v___y_3582_;
v___y_3518_ = v___y_3583_;
v_fileName_3519_ = v_fileName_3607_;
v_fileMap_3520_ = v_fileMap_3608_;
v_currNamespace_3521_ = v_currNamespace_3609_;
v_openDecls_3522_ = v_openDecls_3610_;
v_initHeartbeats_3523_ = v_initHeartbeats_3611_;
v_maxHeartbeats_3524_ = v_maxHeartbeats_3612_;
v_quotContext_3525_ = v_quotContext_3613_;
v_currMacroScope_3526_ = v_currMacroScope_3614_;
v_cancelTk_x3f_3527_ = v_cancelTk_x3f_3615_;
v_inheritedTraceOptions_3528_ = v_inheritedTraceOptions_3616_;
v_currRecDepth_3529_ = v_currRecDepth_3602_;
v_ref_3530_ = v_ref_3603_;
v_suppressElabErrors_3531_ = v_suppressElabErrors_3604_;
v_checkDeprecated_3532_ = v_checkDeprecated_3605_;
v_isRecordingDeps_3533_ = v_isRecordingDeps_3606_;
v___y_3534_ = v___y_3577_;
goto v___jp_3493_;
}
}
}
}
}
else
{
lean_object* v_a_3908_; lean_object* v___x_3910_; uint8_t v_isShared_3911_; uint8_t v_isSharedCheck_3915_; 
lean_dec_ref(v___f_3267_);
lean_dec(v_importArts_3265_);
lean_dec(v_name_3263_);
lean_dec(v_head_3247_);
lean_del_object(v___x_3245_);
lean_dec(v_head_3243_);
lean_del_object(v___x_3241_);
v_a_3908_ = lean_ctor_get(v___x_3273_, 0);
v_isSharedCheck_3915_ = !lean_is_exclusive(v___x_3273_);
if (v_isSharedCheck_3915_ == 0)
{
v___x_3910_ = v___x_3273_;
v_isShared_3911_ = v_isSharedCheck_3915_;
goto v_resetjp_3909_;
}
else
{
lean_inc(v_a_3908_);
lean_dec(v___x_3273_);
v___x_3910_ = lean_box(0);
v_isShared_3911_ = v_isSharedCheck_3915_;
goto v_resetjp_3909_;
}
v_resetjp_3909_:
{
lean_object* v___x_3913_; 
if (v_isShared_3911_ == 0)
{
v___x_3913_ = v___x_3910_;
goto v_reusejp_3912_;
}
else
{
lean_object* v_reuseFailAlloc_3914_; 
v_reuseFailAlloc_3914_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3914_, 0, v_a_3908_);
v___x_3913_ = v_reuseFailAlloc_3914_;
goto v_reusejp_3912_;
}
v_reusejp_3912_:
{
return v___x_3913_;
}
}
}
}
}
else
{
lean_object* v_a_3917_; lean_object* v___x_3919_; uint8_t v_isShared_3920_; uint8_t v_isSharedCheck_3924_; 
lean_del_object(v___x_3250_);
lean_dec(v_tail_3248_);
lean_dec(v_head_3247_);
lean_del_object(v___x_3245_);
lean_dec(v_head_3243_);
lean_del_object(v___x_3241_);
v_a_3917_ = lean_ctor_get(v___x_3261_, 0);
v_isSharedCheck_3924_ = !lean_is_exclusive(v___x_3261_);
if (v_isSharedCheck_3924_ == 0)
{
v___x_3919_ = v___x_3261_;
v_isShared_3920_ = v_isSharedCheck_3924_;
goto v_resetjp_3918_;
}
else
{
lean_inc(v_a_3917_);
lean_dec(v___x_3261_);
v___x_3919_ = lean_box(0);
v_isShared_3920_ = v_isSharedCheck_3924_;
goto v_resetjp_3918_;
}
v_resetjp_3918_:
{
lean_object* v___x_3922_; 
if (v_isShared_3920_ == 0)
{
v___x_3922_ = v___x_3919_;
goto v_reusejp_3921_;
}
else
{
lean_object* v_reuseFailAlloc_3923_; 
v_reuseFailAlloc_3923_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3923_, 0, v_a_3917_);
v___x_3922_ = v_reuseFailAlloc_3923_;
goto v_reusejp_3921_;
}
v_reusejp_3921_:
{
return v___x_3922_;
}
}
}
}
}
}
}
else
{
lean_dec(v_tail_3238_);
lean_dec_ref_known(v_tail_3237_, 2);
lean_dec_ref_known(v_args_3212_, 2);
goto v___jp_3214_;
}
}
else
{
lean_dec_ref_known(v_args_3212_, 2);
lean_dec(v_tail_3237_);
goto v___jp_3214_;
}
}
else
{
lean_dec(v_args_3212_);
goto v___jp_3214_;
}
v___jp_3214_:
{
lean_object* v___x_3215_; lean_object* v___x_3216_; 
v___x_3215_ = ((lean_object*)(l_main___closed__0));
v___x_3216_ = l_IO_println___at___00main_spec__1(v___x_3215_);
if (lean_ptr_tag(v___x_3216_) == 0)
{
lean_object* v___x_3218_; uint8_t v_isShared_3219_; uint8_t v_isSharedCheck_3224_; 
v_isSharedCheck_3224_ = !lean_is_exclusive(v___x_3216_);
if (v_isSharedCheck_3224_ == 0)
{
lean_object* v_unused_3225_; 
v_unused_3225_ = lean_ctor_get(v___x_3216_, 0);
lean_dec(v_unused_3225_);
v___x_3218_ = v___x_3216_;
v_isShared_3219_ = v_isSharedCheck_3224_;
goto v_resetjp_3217_;
}
else
{
lean_dec(v___x_3216_);
v___x_3218_ = lean_box(0);
v_isShared_3219_ = v_isSharedCheck_3224_;
goto v_resetjp_3217_;
}
v_resetjp_3217_:
{
lean_object* v___x_3220_; lean_object* v___x_3222_; 
v___x_3220_ = l_main___boxed__const__1;
if (v_isShared_3219_ == 0)
{
lean_ctor_set(v___x_3218_, 0, v___x_3220_);
v___x_3222_ = v___x_3218_;
goto v_reusejp_3221_;
}
else
{
lean_object* v_reuseFailAlloc_3223_; 
v_reuseFailAlloc_3223_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3223_, 0, v___x_3220_);
v___x_3222_ = v_reuseFailAlloc_3223_;
goto v_reusejp_3221_;
}
v_reusejp_3221_:
{
return v___x_3222_;
}
}
}
else
{
lean_object* v_a_3226_; lean_object* v___x_3228_; uint8_t v_isShared_3229_; uint8_t v_isSharedCheck_3233_; 
v_a_3226_ = lean_ctor_get(v___x_3216_, 0);
v_isSharedCheck_3233_ = !lean_is_exclusive(v___x_3216_);
if (v_isSharedCheck_3233_ == 0)
{
v___x_3228_ = v___x_3216_;
v_isShared_3229_ = v_isSharedCheck_3233_;
goto v_resetjp_3227_;
}
else
{
lean_inc(v_a_3226_);
lean_dec(v___x_3216_);
v___x_3228_ = lean_box(0);
v_isShared_3229_ = v_isSharedCheck_3233_;
goto v_resetjp_3227_;
}
v_resetjp_3227_:
{
lean_object* v___x_3231_; 
if (v_isShared_3229_ == 0)
{
v___x_3231_ = v___x_3228_;
goto v_reusejp_3230_;
}
else
{
lean_object* v_reuseFailAlloc_3232_; 
v_reuseFailAlloc_3232_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3232_, 0, v_a_3226_);
v___x_3231_ = v_reuseFailAlloc_3232_;
goto v_reusejp_3230_;
}
v_reusejp_3230_:
{
return v___x_3231_;
}
}
}
}
v___jp_3234_:
{
lean_object* v___x_3235_; lean_object* v___x_3236_; 
v___x_3235_ = l_main___boxed__const__2;
v___x_3236_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3236_, 0, v___x_3235_);
return v___x_3236_;
}
}
}
LEAN_EXPORT lean_object* l_main___boxed(lean_object* v_args_3930_, lean_object* v_a_3931_){
_start:
{
lean_object* v_res_3932_; 
v_res_3932_ = _lean_main(v_args_3930_);
return v_res_3932_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__2(lean_object* v_as_3933_, lean_object* v_as_x27_3934_, lean_object* v_b_3935_, lean_object* v_a_3936_){
_start:
{
lean_object* v___x_3938_; 
v___x_3938_ = l_List_forIn_x27_loop___at___00main_spec__2___redArg(v_as_x27_3934_, v_b_3935_);
return v___x_3938_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__2___boxed(lean_object* v_as_3939_, lean_object* v_as_x27_3940_, lean_object* v_b_3941_, lean_object* v_a_3942_, lean_object* v___y_3943_){
_start:
{
lean_object* v_res_3944_; 
v_res_3944_ = l_List_forIn_x27_loop___at___00main_spec__2(v_as_3939_, v_as_x27_3940_, v_b_3941_, v_a_3942_);
lean_dec(v_as_x27_3940_);
lean_dec(v_as_3939_);
return v_res_3944_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21(lean_object* v___y_3945_, lean_object* v___y_3946_){
_start:
{
lean_object* v___x_3948_; 
v___x_3948_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg(v___y_3946_);
return v___x_3948_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___boxed(lean_object* v___y_3949_, lean_object* v___y_3950_, lean_object* v___y_3951_){
_start:
{
lean_object* v_res_3952_; 
v_res_3952_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21(v___y_3949_, v___y_3950_);
lean_dec(v___y_3950_);
lean_dec_ref(v___y_3949_);
return v_res_3952_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00main_spec__17(lean_object* v_00_u03b2_3953_, lean_object* v_x_3954_, lean_object* v_x_3955_, lean_object* v_x_3956_){
_start:
{
lean_object* v___x_3957_; 
v___x_3957_ = l_Lean_PersistentHashMap_insert___at___00main_spec__17___redArg(v_x_3954_, v_x_3955_, v_x_3956_);
return v___x_3957_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00main_spec__6_spec__9(lean_object* v_00_u03b2_3958_, lean_object* v_a_3959_, lean_object* v_x_3960_){
_start:
{
uint8_t v___x_3961_; 
v___x_3961_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00main_spec__6_spec__9___redArg(v_a_3959_, v_x_3960_);
return v___x_3961_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00main_spec__6_spec__9___boxed(lean_object* v_00_u03b2_3962_, lean_object* v_a_3963_, lean_object* v_x_3964_){
_start:
{
uint8_t v_res_3965_; lean_object* v_r_3966_; 
v_res_3965_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00main_spec__6_spec__9(v_00_u03b2_3962_, v_a_3963_, v_x_3964_);
lean_dec(v_x_3964_);
lean_dec(v_a_3963_);
v_r_3966_ = lean_box(v_res_3965_);
return v_r_3966_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22(lean_object* v_00_u03b2_3967_, lean_object* v_m_3968_, lean_object* v_a_3969_, lean_object* v_fallback_3970_){
_start:
{
lean_object* v___x_3971_; 
v___x_3971_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22___redArg(v_m_3968_, v_a_3969_, v_fallback_3970_);
return v___x_3971_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22___boxed(lean_object* v_00_u03b2_3972_, lean_object* v_m_3973_, lean_object* v_a_3974_, lean_object* v_fallback_3975_){
_start:
{
lean_object* v_res_3976_; 
v_res_3976_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22(v_00_u03b2_3972_, v_m_3973_, v_a_3974_, v_fallback_3975_);
lean_dec(v_fallback_3975_);
lean_dec_ref(v_a_3974_);
lean_dec_ref(v_m_3973_);
return v_res_3976_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23(lean_object* v_00_u03b2_3977_, lean_object* v_m_3978_, lean_object* v_a_3979_, lean_object* v_b_3980_){
_start:
{
lean_object* v___x_3981_; 
v___x_3981_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23___redArg(v_m_3978_, v_a_3979_, v_b_3980_);
return v___x_3981_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26(lean_object* v_n_3982_, lean_object* v_as_3983_, size_t v_lo_3984_, size_t v_hi_3985_, size_t v_i_3986_, size_t v_k_3987_, lean_object* v_hli_3988_, lean_object* v_hik_3989_, lean_object* v_hkh_3990_, lean_object* v_hhn_3991_){
_start:
{
lean_object* v___x_3992_; 
v___x_3992_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26___redArg(v_as_3983_, v_lo_3984_, v_hi_3985_, v_i_3986_, v_k_3987_);
return v___x_3992_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26___boxed(lean_object* v_n_3993_, lean_object* v_as_3994_, lean_object* v_lo_3995_, lean_object* v_hi_3996_, lean_object* v_i_3997_, lean_object* v_k_3998_, lean_object* v_hli_3999_, lean_object* v_hik_4000_, lean_object* v_hkh_4001_, lean_object* v_hhn_4002_){
_start:
{
size_t v_lo_boxed_4003_; size_t v_hi_boxed_4004_; size_t v_i_boxed_4005_; size_t v_k_boxed_4006_; lean_object* v_res_4007_; 
v_lo_boxed_4003_ = lean_unbox_usize(v_lo_3995_);
lean_dec(v_lo_3995_);
v_hi_boxed_4004_ = lean_unbox_usize(v_hi_3996_);
lean_dec(v_hi_3996_);
v_i_boxed_4005_ = lean_unbox_usize(v_i_3997_);
lean_dec(v_i_3997_);
v_k_boxed_4006_ = lean_unbox_usize(v_k_3998_);
lean_dec(v_k_3998_);
v_res_4007_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26(v_n_3993_, v_as_3994_, v_lo_boxed_4003_, v_hi_boxed_4004_, v_i_boxed_4005_, v_k_boxed_4006_, v_hli_3999_, v_hik_4000_, v_hkh_4001_, v_hhn_4002_);
lean_dec(v_n_3993_);
return v_res_4007_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38(lean_object* v_00_u03b2_4008_, lean_object* v_x_4009_, size_t v_x_4010_, size_t v_x_4011_, lean_object* v_x_4012_, lean_object* v_x_4013_){
_start:
{
lean_object* v___x_4014_; 
v___x_4014_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38___redArg(v_x_4009_, v_x_4010_, v_x_4011_, v_x_4012_, v_x_4013_);
return v___x_4014_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38___boxed(lean_object* v_00_u03b2_4015_, lean_object* v_x_4016_, lean_object* v_x_4017_, lean_object* v_x_4018_, lean_object* v_x_4019_, lean_object* v_x_4020_){
_start:
{
size_t v_x_39990__boxed_4021_; size_t v_x_39991__boxed_4022_; lean_object* v_res_4023_; 
v_x_39990__boxed_4021_ = lean_unbox_usize(v_x_4017_);
lean_dec(v_x_4017_);
v_x_39991__boxed_4022_ = lean_unbox_usize(v_x_4018_);
lean_dec(v_x_4018_);
v_res_4023_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38(v_00_u03b2_4015_, v_x_4016_, v_x_39990__boxed_4021_, v_x_39991__boxed_4022_, v_x_4019_, v_x_4020_);
return v_res_4023_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22_spec__26(lean_object* v_00_u03b2_4024_, lean_object* v_a_4025_, lean_object* v_fallback_4026_, lean_object* v_x_4027_){
_start:
{
lean_object* v___x_4028_; 
v___x_4028_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22_spec__26___redArg(v_a_4025_, v_fallback_4026_, v_x_4027_);
return v___x_4028_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22_spec__26___boxed(lean_object* v_00_u03b2_4029_, lean_object* v_a_4030_, lean_object* v_fallback_4031_, lean_object* v_x_4032_){
_start:
{
lean_object* v_res_4033_; 
v_res_4033_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22_spec__26(v_00_u03b2_4029_, v_a_4030_, v_fallback_4031_, v_x_4032_);
lean_dec(v_x_4032_);
lean_dec(v_fallback_4031_);
lean_dec_ref(v_a_4030_);
return v_res_4033_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__28(lean_object* v_00_u03b2_4034_, lean_object* v_a_4035_, lean_object* v_x_4036_){
_start:
{
uint8_t v___x_4037_; 
v___x_4037_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__28___redArg(v_a_4035_, v_x_4036_);
return v___x_4037_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__28___boxed(lean_object* v_00_u03b2_4038_, lean_object* v_a_4039_, lean_object* v_x_4040_){
_start:
{
uint8_t v_res_4041_; lean_object* v_r_4042_; 
v_res_4041_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__28(v_00_u03b2_4038_, v_a_4039_, v_x_4040_);
lean_dec(v_x_4040_);
lean_dec_ref(v_a_4039_);
v_r_4042_ = lean_box(v_res_4041_);
return v_r_4042_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29(lean_object* v_00_u03b2_4043_, lean_object* v_data_4044_){
_start:
{
lean_object* v___x_4045_; 
v___x_4045_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29___redArg(v_data_4044_);
return v___x_4045_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__30(lean_object* v_00_u03b2_4046_, lean_object* v_a_4047_, lean_object* v_b_4048_, lean_object* v_x_4049_){
_start:
{
lean_object* v___x_4050_; 
v___x_4050_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__30___redArg(v_a_4047_, v_b_4048_, v_x_4049_);
return v___x_4050_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32_spec__44(lean_object* v_as_4051_, size_t v_sz_4052_, size_t v_i_4053_, lean_object* v_b_4054_, lean_object* v___y_4055_, lean_object* v___y_4056_){
_start:
{
lean_object* v___x_4058_; 
v___x_4058_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32_spec__44___redArg(v_as_4051_, v_sz_4052_, v_i_4053_, v_b_4054_, v___y_4055_);
return v___x_4058_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32_spec__44___boxed(lean_object* v_as_4059_, lean_object* v_sz_4060_, lean_object* v_i_4061_, lean_object* v_b_4062_, lean_object* v___y_4063_, lean_object* v___y_4064_, lean_object* v___y_4065_){
_start:
{
size_t v_sz_boxed_4066_; size_t v_i_boxed_4067_; lean_object* v_res_4068_; 
v_sz_boxed_4066_ = lean_unbox_usize(v_sz_4060_);
lean_dec(v_sz_4060_);
v_i_boxed_4067_ = lean_unbox_usize(v_i_4061_);
lean_dec(v_i_4061_);
v_res_4068_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32_spec__44(v_as_4059_, v_sz_boxed_4066_, v_i_boxed_4067_, v_b_4062_, v___y_4063_, v___y_4064_);
lean_dec(v___y_4064_);
lean_dec_ref(v___y_4063_);
lean_dec_ref(v_as_4059_);
return v_res_4068_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__52(lean_object* v_00_u03b2_4069_, lean_object* v_n_4070_, lean_object* v_k_4071_, lean_object* v_v_4072_){
_start:
{
lean_object* v___x_4073_; 
v___x_4073_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__52___redArg(v_n_4070_, v_k_4071_, v_v_4072_);
return v___x_4073_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__53(lean_object* v_00_u03b2_4074_, size_t v_depth_4075_, lean_object* v_keys_4076_, lean_object* v_vals_4077_, lean_object* v_heq_4078_, lean_object* v_i_4079_, lean_object* v_entries_4080_){
_start:
{
lean_object* v___x_4081_; 
v___x_4081_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__53___redArg(v_depth_4075_, v_keys_4076_, v_vals_4077_, v_i_4079_, v_entries_4080_);
return v___x_4081_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__53___boxed(lean_object* v_00_u03b2_4082_, lean_object* v_depth_4083_, lean_object* v_keys_4084_, lean_object* v_vals_4085_, lean_object* v_heq_4086_, lean_object* v_i_4087_, lean_object* v_entries_4088_){
_start:
{
size_t v_depth_boxed_4089_; lean_object* v_res_4090_; 
v_depth_boxed_4089_ = lean_unbox_usize(v_depth_4083_);
lean_dec(v_depth_4083_);
v_res_4090_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__53(v_00_u03b2_4082_, v_depth_boxed_4089_, v_keys_4084_, v_vals_4085_, v_heq_4086_, v_i_4087_, v_entries_4088_);
lean_dec_ref(v_vals_4085_);
lean_dec_ref(v_keys_4084_);
return v_res_4090_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29_spec__41(lean_object* v_00_u03b2_4091_, lean_object* v_i_4092_, lean_object* v_source_4093_, lean_object* v_target_4094_){
_start:
{
lean_object* v___x_4095_; 
v___x_4095_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29_spec__41___redArg(v_i_4092_, v_source_4093_, v_target_4094_);
return v___x_4095_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33_spec__48(uint8_t v___x_4096_, lean_object* v_as_4097_, size_t v_sz_4098_, size_t v_i_4099_, lean_object* v_b_4100_, lean_object* v___y_4101_, lean_object* v___y_4102_){
_start:
{
lean_object* v___x_4104_; 
v___x_4104_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33_spec__48___redArg(v___x_4096_, v_as_4097_, v_sz_4098_, v_i_4099_, v_b_4100_, v___y_4101_);
return v___x_4104_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33_spec__48___boxed(lean_object* v___x_4105_, lean_object* v_as_4106_, lean_object* v_sz_4107_, lean_object* v_i_4108_, lean_object* v_b_4109_, lean_object* v___y_4110_, lean_object* v___y_4111_, lean_object* v___y_4112_){
_start:
{
uint8_t v___x_40039__boxed_4113_; size_t v_sz_boxed_4114_; size_t v_i_boxed_4115_; lean_object* v_res_4116_; 
v___x_40039__boxed_4113_ = lean_unbox(v___x_4105_);
v_sz_boxed_4114_ = lean_unbox_usize(v_sz_4107_);
lean_dec(v_sz_4107_);
v_i_boxed_4115_ = lean_unbox_usize(v_i_4108_);
lean_dec(v_i_4108_);
v_res_4116_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33_spec__48(v___x_40039__boxed_4113_, v_as_4106_, v_sz_boxed_4114_, v_i_boxed_4115_, v_b_4109_, v___y_4110_, v___y_4111_);
lean_dec(v___y_4111_);
lean_dec_ref(v___y_4110_);
lean_dec_ref(v_as_4106_);
return v_res_4116_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__42_spec__56(lean_object* v_as_4117_, size_t v_sz_4118_, size_t v_i_4119_, lean_object* v_b_4120_, lean_object* v___y_4121_, lean_object* v___y_4122_){
_start:
{
lean_object* v___x_4124_; 
v___x_4124_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__42_spec__56___redArg(v_as_4117_, v_sz_4118_, v_i_4119_, v_b_4120_, v___y_4121_);
return v___x_4124_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__42_spec__56___boxed(lean_object* v_as_4125_, lean_object* v_sz_4126_, lean_object* v_i_4127_, lean_object* v_b_4128_, lean_object* v___y_4129_, lean_object* v___y_4130_, lean_object* v___y_4131_){
_start:
{
size_t v_sz_boxed_4132_; size_t v_i_boxed_4133_; lean_object* v_res_4134_; 
v_sz_boxed_4132_ = lean_unbox_usize(v_sz_4126_);
lean_dec(v_sz_4126_);
v_i_boxed_4133_ = lean_unbox_usize(v_i_4127_);
lean_dec(v_i_4127_);
v_res_4134_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__42_spec__56(v_as_4125_, v_sz_boxed_4132_, v_i_boxed_4133_, v_b_4128_, v___y_4129_, v___y_4130_);
lean_dec(v___y_4130_);
lean_dec_ref(v___y_4129_);
lean_dec_ref(v_as_4125_);
return v_res_4134_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__52_spec__64(lean_object* v_00_u03b2_4135_, lean_object* v_x_4136_, lean_object* v_x_4137_, lean_object* v_x_4138_, lean_object* v_x_4139_){
_start:
{
lean_object* v___x_4140_; 
v___x_4140_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__52_spec__64___redArg(v_x_4136_, v_x_4137_, v_x_4138_, v_x_4139_);
return v___x_4140_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29_spec__41_spec__51(lean_object* v_00_u03b2_4141_, lean_object* v_x_4142_, lean_object* v_x_4143_){
_start:
{
lean_object* v___x_4144_; 
v___x_4144_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29_spec__41_spec__51___redArg(v_x_4142_, v_x_4143_);
return v___x_4144_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56(uint8_t v___x_4145_, lean_object* v_as_4146_, size_t v_sz_4147_, size_t v_i_4148_, lean_object* v_b_4149_, lean_object* v___y_4150_, lean_object* v___y_4151_){
_start:
{
lean_object* v___x_4153_; 
v___x_4153_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56___redArg(v___x_4145_, v_as_4146_, v_sz_4147_, v_i_4148_, v_b_4149_, v___y_4150_);
return v___x_4153_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56___boxed(lean_object* v___x_4154_, lean_object* v_as_4155_, lean_object* v_sz_4156_, lean_object* v_i_4157_, lean_object* v_b_4158_, lean_object* v___y_4159_, lean_object* v___y_4160_, lean_object* v___y_4161_){
_start:
{
uint8_t v___x_40080__boxed_4162_; size_t v_sz_boxed_4163_; size_t v_i_boxed_4164_; lean_object* v_res_4165_; 
v___x_40080__boxed_4162_ = lean_unbox(v___x_4154_);
v_sz_boxed_4163_ = lean_unbox_usize(v_sz_4156_);
lean_dec(v_sz_4156_);
v_i_boxed_4164_ = lean_unbox_usize(v_i_4157_);
lean_dec(v_i_4157_);
v_res_4165_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56(v___x_40080__boxed_4162_, v_as_4155_, v_sz_boxed_4163_, v_i_boxed_4164_, v_b_4158_, v___y_4159_, v___y_4160_);
lean_dec(v___y_4160_);
lean_dec_ref(v___y_4159_);
lean_dec_ref(v_as_4155_);
return v_res_4165_;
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
