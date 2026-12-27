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
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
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
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fswap(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_Core_getAndEmptyMessageLog___redArg(lean_object*);
lean_object* l_Lean_Message_toString(lean_object*, uint8_t);
lean_object* lean_string_push(lean_object*, uint32_t);
lean_object* lean_get_stderr();
lean_object* lean_io_error_to_string(lean_object*);
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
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
size_t lean_usize_mul(size_t, size_t);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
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
lean_object* l_Lean_IR_Decl_name(lean_object*);
uint8_t l_Lean_isExtern(lean_object*, lean_object*);
lean_object* lean_thunk_get_own(lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__53_spec__65___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__53___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__54___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__54___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__0_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__1 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__1_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "unsolvedGoals"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__2 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__2_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "synthPlaceholder"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__3 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__3_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__4 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__4_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "inductionWithNoAlts"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__5 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__5_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "_namedError"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__6 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__6_value;
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__20(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__20___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__2;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__3;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__4;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__5;
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32_spec__45___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32_spec__45___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__43_spec__57___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__43_spec__57___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__43(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__43___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__42(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__42___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__27(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__27___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__28(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__28___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get_x3f___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__19(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get_x3f___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__19___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26_spec__36___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26_spec__36___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addTraceAsMessages___at___00main_spec__11___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addTraceAsMessages___at___00main_spec__11___closed__0;
static lean_once_cell_t l_Lean_addTraceAsMessages___at___00main_spec__11___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addTraceAsMessages___at___00main_spec__11___closed__1;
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22_spec__26(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22_spec__26___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__28(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__28___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__30(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26_spec__36(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26_spec__36___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32_spec__45(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32_spec__45___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__53(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__54(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__54___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29_spec__41(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33_spec__48(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33_spec__48___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__43_spec__57(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__43_spec__57___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__53_spec__65(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
uint8_t v___x_34060__boxed_343_; lean_object* v_res_344_; 
v___x_34060__boxed_343_ = lean_unbox(v___x_338_);
v_res_344_ = l_main___elam__0___redArg(v___x_337_, v___x_34060__boxed_343_, v_inst_339_, v_ext_340_, v_env_341_);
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
uint8_t v___x_34140__boxed_364_; lean_object* v_res_365_; 
v___x_34140__boxed_364_ = lean_unbox(v___x_356_);
v_res_365_ = l_main___elam__0(v___x_355_, v___x_34140__boxed_364_, v_00_u03b1_357_, v_00_u03b2_358_, v_00_u03c3_359_, v_inst_360_, v_ext_361_, v_env_362_);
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
lean_object* v___x_370_; lean_object* v___x_19654__overap_371_; lean_object* v___x_372_; 
v___x_370_ = lean_obj_once(&l_panic___at___00main_spec__7___closed__0, &l_panic___at___00main_spec__7___closed__0_once, _init_l_panic___at___00main_spec__7___closed__0);
v___x_19654__overap_371_ = lean_panic_fn_borrowed(v___x_370_, v_msg_368_);
v___x_372_ = lean_apply_1(v___x_19654__overap_371_, lean_box(0));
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
uint8_t v___x_34322__boxed_525_; uint8_t v___y_34323__boxed_526_; uint8_t v___x_34324__boxed_527_; uint8_t v___x_34325__boxed_528_; lean_object* v_res_529_; 
v___x_34322__boxed_525_ = lean_unbox(v___x_517_);
v___y_34323__boxed_526_ = lean_unbox(v___y_519_);
v___x_34324__boxed_527_ = lean_unbox(v___x_520_);
v___x_34325__boxed_528_ = lean_unbox(v___x_521_);
v_res_529_ = l_main___lam__1(v___x_515_, v___x_516_, v___x_34322__boxed_525_, v_importArts_518_, v___y_34323__boxed_526_, v___x_34324__boxed_527_, v___x_34325__boxed_528_, v_name_522_, v___x_523_);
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
uint16_t v___x_34395__boxed_657_; uint8_t v___x_34397__boxed_658_; uint8_t v___x_34408__boxed_659_; uint8_t v___x_34409__boxed_660_; uint8_t v___x_34410__boxed_661_; lean_object* v_res_662_; 
v___x_34395__boxed_657_ = lean_unbox(v___x_639_);
v___x_34397__boxed_658_ = lean_unbox(v___x_642_);
v___x_34408__boxed_659_ = lean_unbox(v___x_653_);
v___x_34409__boxed_660_ = lean_unbox(v___x_654_);
v___x_34410__boxed_661_ = lean_unbox(v___x_655_);
v_res_662_ = l_main___lam__2(v___x_637_, v___x_638_, v___x_34395__boxed_657_, v_name_640_, v_a_641_, v___x_34397__boxed_658_, v___x_643_, v_head_644_, v___x_645_, v___x_646_, v___x_647_, v___x_648_, v___x_649_, v___x_650_, v___x_651_, v___x_652_, v___x_34408__boxed_659_, v___x_34409__boxed_660_, v___x_34410__boxed_661_);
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__53_spec__65___redArg(lean_object* v_x_810_, lean_object* v_x_811_, lean_object* v_x_812_, lean_object* v_x_813_){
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__53___redArg(lean_object* v_n_840_, lean_object* v_k_841_, lean_object* v_v_842_){
_start:
{
lean_object* v___x_843_; lean_object* v___x_844_; 
v___x_843_ = lean_unsigned_to_nat(0u);
v___x_844_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__53_spec__65___redArg(v_n_840_, v___x_843_, v_k_841_, v_v_842_);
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
default: 
{
lean_object* v___x_895_; 
v___x_895_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_895_, 0, v_x_849_);
lean_ctor_set(v___x_895_, 1, v_x_850_);
v___y_865_ = v___x_895_;
goto v___jp_864_;
}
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
v_newNode_905_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__53___redArg(v___x_904_, v_x_849_, v_x_850_);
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
v___x_915_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__54___redArg(v_x_848_, v_ks_911_, v_vs_912_, v___x_913_, v___x_914_);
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
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__54___redArg(size_t v_depth_918_, lean_object* v_keys_919_, lean_object* v_vals_920_, lean_object* v_i_921_, lean_object* v_entries_922_){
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
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__54___redArg___boxed(lean_object* v_depth_941_, lean_object* v_keys_942_, lean_object* v_vals_943_, lean_object* v_i_944_, lean_object* v_entries_945_){
_start:
{
size_t v_depth_boxed_946_; lean_object* v_res_947_; 
v_depth_boxed_946_ = lean_unbox_usize(v_depth_941_);
lean_dec(v_depth_941_);
v_res_947_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__54___redArg(v_depth_boxed_946_, v_keys_942_, v_vals_943_, v_i_944_, v_entries_945_);
lean_dec_ref(v_vals_943_);
lean_dec_ref(v_keys_942_);
return v_res_947_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38___redArg___boxed(lean_object* v_x_948_, lean_object* v_x_949_, lean_object* v_x_950_, lean_object* v_x_951_, lean_object* v_x_952_){
_start:
{
size_t v_x_34822__boxed_953_; size_t v_x_34823__boxed_954_; lean_object* v_res_955_; 
v_x_34822__boxed_953_ = lean_unbox_usize(v_x_949_);
lean_dec(v_x_949_);
v_x_34823__boxed_954_ = lean_unbox_usize(v_x_950_);
lean_dec(v_x_950_);
v_res_955_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38___redArg(v_x_948_, v_x_34822__boxed_953_, v_x_34823__boxed_954_, v_x_951_, v_x_952_);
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
lean_object* v_fst_978_; lean_object* v_snd_979_; lean_object* v___x_980_; lean_object* v___x_981_; lean_object* v___y_983_; 
v_fst_978_ = lean_ctor_get(v_b_971_, 0);
v_snd_979_ = lean_ctor_get(v_b_971_, 1);
v___x_980_ = lean_array_uget_borrowed(v_as_968_, v_i_969_);
v___x_981_ = l_Lean_IR_Decl_name(v___x_980_);
if (lean_obj_tag(v___x_981_) == 1)
{
lean_object* v_pre_998_; lean_object* v_str_999_; lean_object* v___x_1000_; uint8_t v___x_1001_; 
v_pre_998_ = lean_ctor_get(v___x_981_, 0);
v_str_999_ = lean_ctor_get(v___x_981_, 1);
v___x_1000_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__18___closed__0));
v___x_1001_ = lean_string_dec_eq(v_str_999_, v___x_1000_);
if (v___x_1001_ == 0)
{
lean_inc_ref(v___x_981_);
v___y_983_ = v___x_981_;
goto v___jp_982_;
}
else
{
lean_inc(v_pre_998_);
v___y_983_ = v_pre_998_;
goto v___jp_982_;
}
}
else
{
lean_inc(v___x_981_);
v___y_983_ = v___x_981_;
goto v___jp_982_;
}
v___jp_982_:
{
uint8_t v___x_984_; 
v___x_984_ = l_Lean_isExtern(v___y_967_, v___y_983_);
if (v___x_984_ == 0)
{
lean_dec(v___x_981_);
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
v___x_990_ = l_Lean_PersistentHashMap_insert___at___00main_spec__17___redArg(v___x_989_, v___x_981_, v___x_980_);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__18___boxed(lean_object* v___y_1002_, lean_object* v_as_1003_, lean_object* v_i_1004_, lean_object* v_stop_1005_, lean_object* v_b_1006_){
_start:
{
size_t v_i_boxed_1007_; size_t v_stop_boxed_1008_; lean_object* v_res_1009_; 
v_i_boxed_1007_ = lean_unbox_usize(v_i_1004_);
lean_dec(v_i_1004_);
v_stop_boxed_1008_ = lean_unbox_usize(v_stop_1005_);
lean_dec(v_stop_1005_);
v_res_1009_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__18(v___y_1002_, v_as_1003_, v_i_boxed_1007_, v_stop_boxed_1008_, v_b_1006_);
lean_dec_ref(v_as_1003_);
lean_dec_ref(v___y_1002_);
return v_res_1009_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__5_spec__7(lean_object* v_o_1010_, lean_object* v_k_1011_, lean_object* v_v_1012_){
_start:
{
lean_object* v_map_1013_; uint8_t v_hasTrace_1014_; lean_object* v___x_1016_; uint8_t v_isShared_1017_; uint8_t v_isSharedCheck_1028_; 
v_map_1013_ = lean_ctor_get(v_o_1010_, 0);
v_hasTrace_1014_ = lean_ctor_get_uint8(v_o_1010_, sizeof(void*)*1);
v_isSharedCheck_1028_ = !lean_is_exclusive(v_o_1010_);
if (v_isSharedCheck_1028_ == 0)
{
v___x_1016_ = v_o_1010_;
v_isShared_1017_ = v_isSharedCheck_1028_;
goto v_resetjp_1015_;
}
else
{
lean_inc(v_map_1013_);
lean_dec(v_o_1010_);
v___x_1016_ = lean_box(0);
v_isShared_1017_ = v_isSharedCheck_1028_;
goto v_resetjp_1015_;
}
v_resetjp_1015_:
{
lean_object* v___x_1018_; lean_object* v___x_1019_; 
v___x_1018_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1018_, 0, v_v_1012_);
lean_inc(v_k_1011_);
v___x_1019_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_1011_, v___x_1018_, v_map_1013_);
if (v_hasTrace_1014_ == 0)
{
lean_object* v___x_1020_; uint8_t v___x_1021_; lean_object* v___x_1023_; 
v___x_1020_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__3_spec__4___closed__1));
v___x_1021_ = l_Lean_Name_isPrefixOf(v___x_1020_, v_k_1011_);
lean_dec(v_k_1011_);
if (v_isShared_1017_ == 0)
{
lean_ctor_set(v___x_1016_, 0, v___x_1019_);
v___x_1023_ = v___x_1016_;
goto v_reusejp_1022_;
}
else
{
lean_object* v_reuseFailAlloc_1024_; 
v_reuseFailAlloc_1024_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1024_, 0, v___x_1019_);
v___x_1023_ = v_reuseFailAlloc_1024_;
goto v_reusejp_1022_;
}
v_reusejp_1022_:
{
lean_ctor_set_uint8(v___x_1023_, sizeof(void*)*1, v___x_1021_);
return v___x_1023_;
}
}
else
{
lean_object* v___x_1026_; 
lean_dec(v_k_1011_);
if (v_isShared_1017_ == 0)
{
lean_ctor_set(v___x_1016_, 0, v___x_1019_);
v___x_1026_ = v___x_1016_;
goto v_reusejp_1025_;
}
else
{
lean_object* v_reuseFailAlloc_1027_; 
v_reuseFailAlloc_1027_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1027_, 0, v___x_1019_);
lean_ctor_set_uint8(v_reuseFailAlloc_1027_, sizeof(void*)*1, v_hasTrace_1014_);
v___x_1026_ = v_reuseFailAlloc_1027_;
goto v_reusejp_1025_;
}
v_reusejp_1025_:
{
return v___x_1026_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00main_spec__5(lean_object* v_opts_1029_, lean_object* v_opt_1030_, lean_object* v_val_1031_){
_start:
{
lean_object* v_name_1032_; lean_object* v___x_1033_; 
v_name_1032_ = lean_ctor_get(v_opt_1030_, 0);
lean_inc(v_name_1032_);
lean_dec_ref(v_opt_1030_);
v___x_1033_ = l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__5_spec__7(v_opts_1029_, v_name_1032_, v_val_1031_);
return v___x_1033_;
}
}
LEAN_EXPORT lean_object* l_IO_eprint___at___00IO_eprintln___at___00main_spec__8_spec__13(lean_object* v_s_1034_){
_start:
{
lean_object* v___x_1036_; lean_object* v_putStr_1037_; lean_object* v___x_1038_; 
v___x_1036_ = lean_get_stderr();
v_putStr_1037_ = lean_ctor_get(v___x_1036_, 4);
lean_inc_ref(v_putStr_1037_);
lean_dec_ref(v___x_1036_);
v___x_1038_ = lean_apply_2(v_putStr_1037_, v_s_1034_, lean_box(0));
return v___x_1038_;
}
}
LEAN_EXPORT lean_object* l_IO_eprint___at___00IO_eprintln___at___00main_spec__8_spec__13___boxed(lean_object* v_s_1039_, lean_object* v_a_1040_){
_start:
{
lean_object* v_res_1041_; 
v_res_1041_ = l_IO_eprint___at___00IO_eprintln___at___00main_spec__8_spec__13(v_s_1039_);
return v_res_1041_;
}
}
LEAN_EXPORT lean_object* l_IO_eprintln___at___00main_spec__8(lean_object* v_s_1042_){
_start:
{
uint32_t v___x_1044_; lean_object* v___x_1045_; lean_object* v___x_1046_; 
v___x_1044_ = 10;
v___x_1045_ = lean_string_push(v_s_1042_, v___x_1044_);
v___x_1046_ = l_IO_eprint___at___00IO_eprintln___at___00main_spec__8_spec__13(v___x_1045_);
return v___x_1046_;
}
}
LEAN_EXPORT lean_object* l_IO_eprintln___at___00main_spec__8___boxed(lean_object* v_s_1047_, lean_object* v_a_1048_){
_start:
{
lean_object* v_res_1049_; 
v_res_1049_ = l_IO_eprintln___at___00main_spec__8(v_s_1047_);
return v_res_1049_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__19(lean_object* v_as_1050_, size_t v_i_1051_, size_t v_stop_1052_, lean_object* v_b_1053_){
_start:
{
uint8_t v___x_1054_; 
v___x_1054_ = lean_usize_dec_eq(v_i_1051_, v_stop_1052_);
if (v___x_1054_ == 0)
{
lean_object* v___x_1055_; lean_object* v_name_1056_; lean_object* v___x_1057_; size_t v___x_1058_; size_t v___x_1059_; 
v___x_1055_ = lean_array_uget_borrowed(v_as_1050_, v_i_1051_);
v_name_1056_ = lean_ctor_get(v___x_1055_, 0);
lean_inc(v_name_1056_);
v___x_1057_ = l_Lean_Compiler_LCNF_setDeclPublic(v_b_1053_, v_name_1056_);
v___x_1058_ = ((size_t)1ULL);
v___x_1059_ = lean_usize_add(v_i_1051_, v___x_1058_);
v_i_1051_ = v___x_1059_;
v_b_1053_ = v___x_1057_;
goto _start;
}
else
{
return v_b_1053_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__19___boxed(lean_object* v_as_1061_, lean_object* v_i_1062_, lean_object* v_stop_1063_, lean_object* v_b_1064_){
_start:
{
size_t v_i_boxed_1065_; size_t v_stop_boxed_1066_; lean_object* v_res_1067_; 
v_i_boxed_1065_ = lean_unbox_usize(v_i_1062_);
lean_dec(v_i_1062_);
v_stop_boxed_1066_ = lean_unbox_usize(v_stop_1063_);
lean_dec(v_stop_1063_);
v_res_1067_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__19(v_as_1061_, v_i_boxed_1065_, v_stop_boxed_1066_, v_b_1064_);
lean_dec_ref(v_as_1061_);
return v_res_1067_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0(uint8_t v_suppressElabErrors_1075_, lean_object* v_x_1076_){
_start:
{
if (lean_obj_tag(v_x_1076_) == 1)
{
lean_object* v_pre_1077_; 
v_pre_1077_ = lean_ctor_get(v_x_1076_, 0);
switch(lean_obj_tag(v_pre_1077_))
{
case 1:
{
lean_object* v_pre_1078_; 
v_pre_1078_ = lean_ctor_get(v_pre_1077_, 0);
switch(lean_obj_tag(v_pre_1078_))
{
case 0:
{
lean_object* v_str_1079_; lean_object* v_str_1080_; lean_object* v___x_1081_; uint8_t v___x_1082_; 
v_str_1079_ = lean_ctor_get(v_x_1076_, 1);
v_str_1080_ = lean_ctor_get(v_pre_1077_, 1);
v___x_1081_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__0));
v___x_1082_ = lean_string_dec_eq(v_str_1080_, v___x_1081_);
if (v___x_1082_ == 0)
{
lean_object* v___x_1083_; uint8_t v___x_1084_; 
v___x_1083_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__1));
v___x_1084_ = lean_string_dec_eq(v_str_1080_, v___x_1083_);
if (v___x_1084_ == 0)
{
return v___x_1084_;
}
else
{
lean_object* v___x_1085_; uint8_t v___x_1086_; 
v___x_1085_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__2));
v___x_1086_ = lean_string_dec_eq(v_str_1079_, v___x_1085_);
if (v___x_1086_ == 0)
{
return v___x_1086_;
}
else
{
return v_suppressElabErrors_1075_;
}
}
}
else
{
lean_object* v___x_1087_; uint8_t v___x_1088_; 
v___x_1087_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__3));
v___x_1088_ = lean_string_dec_eq(v_str_1079_, v___x_1087_);
if (v___x_1088_ == 0)
{
return v___x_1088_;
}
else
{
return v_suppressElabErrors_1075_;
}
}
}
case 1:
{
lean_object* v_pre_1089_; 
v_pre_1089_ = lean_ctor_get(v_pre_1078_, 0);
if (lean_obj_tag(v_pre_1089_) == 0)
{
lean_object* v_str_1090_; lean_object* v_str_1091_; lean_object* v_str_1092_; lean_object* v___x_1093_; uint8_t v___x_1094_; 
v_str_1090_ = lean_ctor_get(v_x_1076_, 1);
v_str_1091_ = lean_ctor_get(v_pre_1077_, 1);
v_str_1092_ = lean_ctor_get(v_pre_1078_, 1);
v___x_1093_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__4));
v___x_1094_ = lean_string_dec_eq(v_str_1092_, v___x_1093_);
if (v___x_1094_ == 0)
{
return v___x_1094_;
}
else
{
lean_object* v___x_1095_; uint8_t v___x_1096_; 
v___x_1095_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__5));
v___x_1096_ = lean_string_dec_eq(v_str_1091_, v___x_1095_);
if (v___x_1096_ == 0)
{
return v___x_1096_;
}
else
{
lean_object* v___x_1097_; uint8_t v___x_1098_; 
v___x_1097_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__6));
v___x_1098_ = lean_string_dec_eq(v_str_1090_, v___x_1097_);
if (v___x_1098_ == 0)
{
return v___x_1098_;
}
else
{
return v_suppressElabErrors_1075_;
}
}
}
}
else
{
uint8_t v___x_1099_; 
v___x_1099_ = 0;
return v___x_1099_;
}
}
default: 
{
uint8_t v___x_1100_; 
v___x_1100_ = 0;
return v___x_1100_;
}
}
}
case 0:
{
lean_object* v_str_1101_; lean_object* v___x_1102_; uint8_t v___x_1103_; 
v_str_1101_ = lean_ctor_get(v_x_1076_, 1);
v___x_1102_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__3_spec__4___closed__0));
v___x_1103_ = lean_string_dec_eq(v_str_1101_, v___x_1102_);
if (v___x_1103_ == 0)
{
return v___x_1103_;
}
else
{
return v_suppressElabErrors_1075_;
}
}
default: 
{
uint8_t v___x_1104_; 
v___x_1104_ = 0;
return v___x_1104_;
}
}
}
else
{
uint8_t v___x_1105_; 
v___x_1105_ = 0;
return v___x_1105_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___boxed(lean_object* v_suppressElabErrors_1106_, lean_object* v_x_1107_){
_start:
{
uint8_t v_suppressElabErrors_boxed_1108_; uint8_t v_res_1109_; lean_object* v_r_1110_; 
v_suppressElabErrors_boxed_1108_ = lean_unbox(v_suppressElabErrors_1106_);
v_res_1109_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0(v_suppressElabErrors_boxed_1108_, v_x_1107_);
lean_dec(v_x_1107_);
v_r_1110_ = lean_box(v_res_1109_);
return v_r_1110_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__20(lean_object* v_opts_1111_, lean_object* v_opt_1112_){
_start:
{
lean_object* v_name_1113_; lean_object* v_defValue_1114_; lean_object* v_map_1115_; lean_object* v___x_1116_; 
v_name_1113_ = lean_ctor_get(v_opt_1112_, 0);
v_defValue_1114_ = lean_ctor_get(v_opt_1112_, 1);
v_map_1115_ = lean_ctor_get(v_opts_1111_, 0);
v___x_1116_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1115_, v_name_1113_);
if (!lean_is_scalar(v___x_1116_))
{
lean_object* v_val_1118_; 
v_val_1118_ = lean_ctor_get(v___x_1116_, 0);
lean_inc(v_val_1118_);
lean_dec_ref_known(v___x_1116_, 1);
if (lean_obj_tag(v_val_1118_) == 1)
{
uint8_t v_v_1119_; 
v_v_1119_ = lean_ctor_get_uint8(v_val_1118_, 0);
lean_dec_ref_known(v_val_1118_, 0);
return v_v_1119_;
}
else
{
uint8_t v___x_1120_; 
lean_dec(v_val_1118_);
v___x_1120_ = lean_unbox(v_defValue_1114_);
return v___x_1120_;
}
}
else
{
uint8_t v___x_1117_; 
v___x_1117_ = lean_unbox(v_defValue_1114_);
return v___x_1117_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__20___boxed(lean_object* v_opts_1121_, lean_object* v_opt_1122_){
_start:
{
uint8_t v_res_1123_; lean_object* v_r_1124_; 
v_res_1123_ = l_Lean_Option_get___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__20(v_opts_1121_, v_opt_1122_);
lean_dec_ref(v_opt_1122_);
lean_dec_ref(v_opts_1121_);
v_r_1124_ = lean_box(v_res_1123_);
return v_r_1124_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__0(void){
_start:
{
lean_object* v___x_1125_; 
v___x_1125_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1125_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__1(void){
_start:
{
lean_object* v___x_1126_; lean_object* v___x_1127_; 
v___x_1126_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__0);
v___x_1127_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1127_, 0, v___x_1126_);
return v___x_1127_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__2(void){
_start:
{
lean_object* v___x_1128_; lean_object* v___x_1129_; lean_object* v___x_1130_; 
v___x_1128_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__1);
v___x_1129_ = lean_unsigned_to_nat(0u);
v___x_1130_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_1130_, 0, v___x_1129_);
lean_ctor_set(v___x_1130_, 1, v___x_1129_);
lean_ctor_set(v___x_1130_, 2, v___x_1129_);
lean_ctor_set(v___x_1130_, 3, v___x_1129_);
lean_ctor_set(v___x_1130_, 4, v___x_1128_);
lean_ctor_set(v___x_1130_, 5, v___x_1128_);
lean_ctor_set(v___x_1130_, 6, v___x_1128_);
lean_ctor_set(v___x_1130_, 7, v___x_1128_);
lean_ctor_set(v___x_1130_, 8, v___x_1128_);
lean_ctor_set(v___x_1130_, 9, v___x_1128_);
lean_ctor_set(v___x_1130_, 10, v___x_1128_);
return v___x_1130_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__3(void){
_start:
{
lean_object* v___x_1131_; lean_object* v___x_1132_; lean_object* v___x_1133_; 
v___x_1131_ = lean_unsigned_to_nat(32u);
v___x_1132_ = lean_mk_empty_array_with_capacity(v___x_1131_);
v___x_1133_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1133_, 0, v___x_1132_);
return v___x_1133_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__4(void){
_start:
{
size_t v___x_1134_; lean_object* v___x_1135_; lean_object* v___x_1136_; lean_object* v___x_1137_; lean_object* v___x_1138_; lean_object* v___x_1139_; 
v___x_1134_ = ((size_t)5ULL);
v___x_1135_ = lean_unsigned_to_nat(0u);
v___x_1136_ = lean_unsigned_to_nat(32u);
v___x_1137_ = lean_mk_empty_array_with_capacity(v___x_1136_);
v___x_1138_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__3);
v___x_1139_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1139_, 0, v___x_1138_);
lean_ctor_set(v___x_1139_, 1, v___x_1137_);
lean_ctor_set(v___x_1139_, 2, v___x_1135_);
lean_ctor_set(v___x_1139_, 3, v___x_1135_);
lean_ctor_set_usize(v___x_1139_, 4, v___x_1134_);
return v___x_1139_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__5(void){
_start:
{
lean_object* v___x_1140_; lean_object* v___x_1141_; lean_object* v___x_1142_; lean_object* v___x_1143_; 
v___x_1140_ = lean_box(1);
v___x_1141_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__4);
v___x_1142_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__1);
v___x_1143_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1143_, 0, v___x_1142_);
lean_ctor_set(v___x_1143_, 1, v___x_1141_);
lean_ctor_set(v___x_1143_, 2, v___x_1140_);
return v___x_1143_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62(lean_object* v_msgData_1144_, lean_object* v___y_1145_, lean_object* v___y_1146_){
_start:
{
lean_object* v___x_1148_; lean_object* v_toCold_1149_; lean_object* v_env_1150_; lean_object* v_options_1151_; uint8_t v___x_1152_; lean_object* v_env_1153_; lean_object* v___x_1154_; lean_object* v___x_1155_; lean_object* v___x_1156_; lean_object* v___x_1157_; lean_object* v___x_1158_; 
v___x_1148_ = lean_st_ref_get(v___y_1146_);
v_toCold_1149_ = lean_ctor_get(v___y_1145_, 0);
v_env_1150_ = lean_ctor_get(v___x_1148_, 0);
lean_inc_ref(v_env_1150_);
lean_dec(v___x_1148_);
v_options_1151_ = lean_ctor_get(v_toCold_1149_, 2);
v___x_1152_ = 0;
v_env_1153_ = l_Lean_Environment_setRecordingDeps(v_env_1150_, v___x_1152_);
v___x_1154_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__2);
v___x_1155_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__5, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__5);
lean_inc_ref(v_options_1151_);
v___x_1156_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1156_, 0, v_env_1153_);
lean_ctor_set(v___x_1156_, 1, v___x_1154_);
lean_ctor_set(v___x_1156_, 2, v___x_1155_);
lean_ctor_set(v___x_1156_, 3, v_options_1151_);
v___x_1157_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1157_, 0, v___x_1156_);
lean_ctor_set(v___x_1157_, 1, v_msgData_1144_);
v___x_1158_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1158_, 0, v___x_1157_);
return v___x_1158_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___boxed(lean_object* v_msgData_1159_, lean_object* v___y_1160_, lean_object* v___y_1161_, lean_object* v___y_1162_){
_start:
{
lean_object* v_res_1163_; 
v_res_1163_ = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62(v_msgData_1159_, v___y_1160_, v___y_1161_);
lean_dec(v___y_1161_);
lean_dec_ref(v___y_1160_);
return v_res_1163_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49(lean_object* v_ref_1165_, lean_object* v_msgData_1166_, uint8_t v_severity_1167_, uint8_t v_isSilent_1168_, lean_object* v___y_1169_, lean_object* v___y_1170_){
_start:
{
uint8_t v___y_1173_; lean_object* v___y_1174_; lean_object* v___y_1175_; lean_object* v___y_1176_; uint8_t v___y_1177_; lean_object* v___y_1178_; lean_object* v___y_1179_; lean_object* v_toCold_1180_; lean_object* v___y_1181_; lean_object* v___y_1210_; lean_object* v___y_1211_; uint8_t v___y_1212_; lean_object* v___y_1213_; lean_object* v___y_1214_; uint8_t v___y_1215_; uint8_t v___y_1216_; lean_object* v___y_1217_; lean_object* v___y_1237_; lean_object* v___y_1238_; uint8_t v___y_1239_; uint8_t v___y_1240_; lean_object* v___y_1241_; uint8_t v___y_1242_; lean_object* v___y_1243_; uint8_t v___y_1247_; uint8_t v___y_1248_; uint8_t v___x_1258_; uint8_t v___y_1260_; uint8_t v___x_1266_; 
v___x_1258_ = 2;
v___x_1266_ = l_Lean_instBEqMessageSeverity_beq(v_severity_1167_, v___x_1258_);
if (v___x_1266_ == 0)
{
v___y_1260_ = v___x_1266_;
goto v___jp_1259_;
}
else
{
uint8_t v___x_1267_; 
lean_inc_ref(v_msgData_1166_);
v___x_1267_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_1166_);
if (v___x_1267_ == 0)
{
v___y_1260_ = v___x_1267_;
goto v___jp_1259_;
}
else
{
lean_object* v___x_1268_; lean_object* v___x_1269_; 
lean_dec_ref(v_msgData_1166_);
v___x_1268_ = lean_box(0);
v___x_1269_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1269_, 0, v___x_1268_);
return v___x_1269_;
}
}
v___jp_1172_:
{
lean_object* v_currNamespace_1182_; lean_object* v_openDecls_1183_; lean_object* v___x_1184_; lean_object* v___x_1185_; lean_object* v___x_1186_; lean_object* v___x_1187_; lean_object* v_env_1188_; lean_object* v_nextMacroScope_1189_; lean_object* v_ngen_1190_; lean_object* v_auxDeclNGen_1191_; lean_object* v_traceState_1192_; lean_object* v_cache_1193_; lean_object* v_recordedDeps_1194_; lean_object* v_messages_1195_; lean_object* v_infoState_1196_; lean_object* v_snapshotTasks_1197_; lean_object* v___x_1199_; uint8_t v_isShared_1200_; uint8_t v_isSharedCheck_1208_; 
v_currNamespace_1182_ = lean_ctor_get(v_toCold_1180_, 4);
v_openDecls_1183_ = lean_ctor_get(v_toCold_1180_, 5);
lean_inc(v_openDecls_1183_);
lean_inc(v_currNamespace_1182_);
v___x_1184_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1184_, 0, v_currNamespace_1182_);
lean_ctor_set(v___x_1184_, 1, v_openDecls_1183_);
v___x_1185_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1185_, 0, v___x_1184_);
lean_ctor_set(v___x_1185_, 1, v___y_1174_);
lean_inc_ref(v___y_1175_);
lean_inc_ref(v___y_1176_);
v___x_1186_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_1186_, 0, v___y_1176_);
lean_ctor_set(v___x_1186_, 1, v___y_1179_);
lean_ctor_set(v___x_1186_, 2, v___y_1178_);
lean_ctor_set(v___x_1186_, 3, v___y_1175_);
lean_ctor_set(v___x_1186_, 4, v___x_1185_);
lean_ctor_set_uint8(v___x_1186_, sizeof(void*)*5, v___y_1173_);
lean_ctor_set_uint8(v___x_1186_, sizeof(void*)*5 + 1, v___y_1177_);
lean_ctor_set_uint8(v___x_1186_, sizeof(void*)*5 + 2, v_isSilent_1168_);
v___x_1187_ = lean_st_ref_take(v___y_1181_);
v_env_1188_ = lean_ctor_get(v___x_1187_, 0);
v_nextMacroScope_1189_ = lean_ctor_get(v___x_1187_, 1);
v_ngen_1190_ = lean_ctor_get(v___x_1187_, 2);
v_auxDeclNGen_1191_ = lean_ctor_get(v___x_1187_, 3);
v_traceState_1192_ = lean_ctor_get(v___x_1187_, 4);
v_cache_1193_ = lean_ctor_get(v___x_1187_, 5);
v_recordedDeps_1194_ = lean_ctor_get(v___x_1187_, 6);
v_messages_1195_ = lean_ctor_get(v___x_1187_, 7);
v_infoState_1196_ = lean_ctor_get(v___x_1187_, 8);
v_snapshotTasks_1197_ = lean_ctor_get(v___x_1187_, 9);
v_isSharedCheck_1208_ = !lean_is_exclusive(v___x_1187_);
if (v_isSharedCheck_1208_ == 0)
{
v___x_1199_ = v___x_1187_;
v_isShared_1200_ = v_isSharedCheck_1208_;
goto v_resetjp_1198_;
}
else
{
lean_inc(v_snapshotTasks_1197_);
lean_inc(v_infoState_1196_);
lean_inc(v_messages_1195_);
lean_inc(v_recordedDeps_1194_);
lean_inc(v_cache_1193_);
lean_inc(v_traceState_1192_);
lean_inc(v_auxDeclNGen_1191_);
lean_inc(v_ngen_1190_);
lean_inc(v_nextMacroScope_1189_);
lean_inc(v_env_1188_);
lean_dec(v___x_1187_);
v___x_1199_ = lean_box(0);
v_isShared_1200_ = v_isSharedCheck_1208_;
goto v_resetjp_1198_;
}
v_resetjp_1198_:
{
lean_object* v___x_1201_; lean_object* v___x_1202_; lean_object* v___x_1204_; 
v___x_1201_ = lean_box(0);
v___x_1202_ = l_Lean_MessageLog_add(v___x_1186_, v_messages_1195_);
if (v_isShared_1200_ == 0)
{
lean_ctor_set(v___x_1199_, 7, v___x_1202_);
v___x_1204_ = v___x_1199_;
goto v_reusejp_1203_;
}
else
{
lean_object* v_reuseFailAlloc_1207_; 
v_reuseFailAlloc_1207_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1207_, 0, v_env_1188_);
lean_ctor_set(v_reuseFailAlloc_1207_, 1, v_nextMacroScope_1189_);
lean_ctor_set(v_reuseFailAlloc_1207_, 2, v_ngen_1190_);
lean_ctor_set(v_reuseFailAlloc_1207_, 3, v_auxDeclNGen_1191_);
lean_ctor_set(v_reuseFailAlloc_1207_, 4, v_traceState_1192_);
lean_ctor_set(v_reuseFailAlloc_1207_, 5, v_cache_1193_);
lean_ctor_set(v_reuseFailAlloc_1207_, 6, v_recordedDeps_1194_);
lean_ctor_set(v_reuseFailAlloc_1207_, 7, v___x_1202_);
lean_ctor_set(v_reuseFailAlloc_1207_, 8, v_infoState_1196_);
lean_ctor_set(v_reuseFailAlloc_1207_, 9, v_snapshotTasks_1197_);
v___x_1204_ = v_reuseFailAlloc_1207_;
goto v_reusejp_1203_;
}
v_reusejp_1203_:
{
lean_object* v___x_1205_; lean_object* v___x_1206_; 
v___x_1205_ = lean_st_ref_put(v___y_1181_, v___x_1204_);
v___x_1206_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1206_, 0, v___x_1201_);
return v___x_1206_;
}
}
}
v___jp_1209_:
{
lean_object* v_fileName_1218_; lean_object* v_fileMap_1219_; lean_object* v___x_1220_; lean_object* v___x_1221_; lean_object* v_a_1222_; lean_object* v___x_1224_; uint8_t v_isShared_1225_; uint8_t v_isSharedCheck_1235_; 
v_fileName_1218_ = lean_ctor_get(v___y_1214_, 0);
v_fileMap_1219_ = lean_ctor_get(v___y_1214_, 1);
v___x_1220_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_1166_);
v___x_1221_ = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62(v___x_1220_, v___y_1169_, v___y_1170_);
v_a_1222_ = lean_ctor_get(v___x_1221_, 0);
v_isSharedCheck_1235_ = !lean_is_exclusive(v___x_1221_);
if (v_isSharedCheck_1235_ == 0)
{
v___x_1224_ = v___x_1221_;
v_isShared_1225_ = v_isSharedCheck_1235_;
goto v_resetjp_1223_;
}
else
{
lean_inc(v_a_1222_);
lean_dec(v___x_1221_);
v___x_1224_ = lean_box(0);
v_isShared_1225_ = v_isSharedCheck_1235_;
goto v_resetjp_1223_;
}
v_resetjp_1223_:
{
lean_object* v___x_1226_; lean_object* v___x_1227_; lean_object* v___x_1228_; lean_object* v___x_1229_; 
lean_inc_ref_n(v_fileMap_1219_, 2);
v___x_1226_ = l_Lean_FileMap_toPosition(v_fileMap_1219_, v___y_1213_);
lean_dec(v___y_1213_);
v___x_1227_ = l_Lean_FileMap_toPosition(v_fileMap_1219_, v___y_1217_);
lean_dec(v___y_1217_);
v___x_1228_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1228_, 0, v___x_1227_);
v___x_1229_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___closed__0));
if (v___y_1216_ == 0)
{
lean_del_object(v___x_1224_);
lean_dec_ref(v___y_1211_);
v___y_1173_ = v___y_1212_;
v___y_1174_ = v_a_1222_;
v___y_1175_ = v___x_1229_;
v___y_1176_ = v_fileName_1218_;
v___y_1177_ = v___y_1215_;
v___y_1178_ = v___x_1228_;
v___y_1179_ = v___x_1226_;
v_toCold_1180_ = v___y_1210_;
v___y_1181_ = v___y_1170_;
goto v___jp_1172_;
}
else
{
uint8_t v___x_1230_; 
lean_inc(v_a_1222_);
v___x_1230_ = l_Lean_MessageData_hasTag(v___y_1211_, v_a_1222_);
if (v___x_1230_ == 0)
{
lean_object* v___x_1231_; lean_object* v___x_1233_; 
lean_dec_ref_known(v___x_1228_, 1);
lean_dec_ref(v___x_1226_);
lean_dec(v_a_1222_);
v___x_1231_ = lean_box(0);
if (v_isShared_1225_ == 0)
{
lean_ctor_set(v___x_1224_, 0, v___x_1231_);
v___x_1233_ = v___x_1224_;
goto v_reusejp_1232_;
}
else
{
lean_object* v_reuseFailAlloc_1234_; 
v_reuseFailAlloc_1234_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1234_, 0, v___x_1231_);
v___x_1233_ = v_reuseFailAlloc_1234_;
goto v_reusejp_1232_;
}
v_reusejp_1232_:
{
return v___x_1233_;
}
}
else
{
lean_del_object(v___x_1224_);
v___y_1173_ = v___y_1212_;
v___y_1174_ = v_a_1222_;
v___y_1175_ = v___x_1229_;
v___y_1176_ = v_fileName_1218_;
v___y_1177_ = v___y_1215_;
v___y_1178_ = v___x_1228_;
v___y_1179_ = v___x_1226_;
v_toCold_1180_ = v___y_1210_;
v___y_1181_ = v___y_1170_;
goto v___jp_1172_;
}
}
}
}
v___jp_1236_:
{
lean_object* v___x_1244_; 
v___x_1244_ = l_Lean_Syntax_getTailPos_x3f(v___y_1241_, v___y_1240_);
lean_dec(v___y_1241_);
if (!lean_is_scalar(v___x_1244_))
{
lean_object* v_val_1245_; 
v_val_1245_ = lean_ctor_get(v___x_1244_, 0);
lean_inc(v_val_1245_);
lean_dec_ref_known(v___x_1244_, 1);
v___y_1210_ = v___y_1237_;
v___y_1211_ = v___y_1238_;
v___y_1212_ = v___y_1240_;
v___y_1213_ = v___y_1243_;
v___y_1214_ = v___y_1237_;
v___y_1215_ = v___y_1242_;
v___y_1216_ = v___y_1239_;
v___y_1217_ = v_val_1245_;
goto v___jp_1209_;
}
else
{
lean_inc(v___y_1243_);
v___y_1210_ = v___y_1237_;
v___y_1211_ = v___y_1238_;
v___y_1212_ = v___y_1240_;
v___y_1213_ = v___y_1243_;
v___y_1214_ = v___y_1237_;
v___y_1215_ = v___y_1242_;
v___y_1216_ = v___y_1239_;
v___y_1217_ = v___y_1243_;
goto v___jp_1209_;
}
}
v___jp_1246_:
{
lean_object* v_toCold_1249_; lean_object* v_ref_1250_; uint8_t v_suppressElabErrors_1251_; lean_object* v___x_1252_; lean_object* v___f_1253_; lean_object* v_ref_1254_; lean_object* v___x_1255_; 
v_toCold_1249_ = lean_ctor_get(v___y_1169_, 0);
v_ref_1250_ = lean_ctor_get(v___y_1169_, 2);
v_suppressElabErrors_1251_ = lean_ctor_get_uint8(v___y_1169_, sizeof(void*)*3 + 2);
v___x_1252_ = lean_box(v_suppressElabErrors_1251_);
v___f_1253_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1253_, 0, v___x_1252_);
v_ref_1254_ = l_Lean_replaceRef(v_ref_1165_, v_ref_1250_);
v___x_1255_ = l_Lean_Syntax_getPos_x3f(v_ref_1254_, v___y_1247_);
if (!lean_is_scalar(v___x_1255_))
{
lean_object* v_val_1257_; 
v_val_1257_ = lean_ctor_get(v___x_1255_, 0);
lean_inc(v_val_1257_);
lean_dec_ref_known(v___x_1255_, 1);
v___y_1237_ = v_toCold_1249_;
v___y_1238_ = v___f_1253_;
v___y_1239_ = v_suppressElabErrors_1251_;
v___y_1240_ = v___y_1247_;
v___y_1241_ = v_ref_1254_;
v___y_1242_ = v___y_1248_;
v___y_1243_ = v_val_1257_;
goto v___jp_1236_;
}
else
{
lean_object* v___x_1256_; 
v___x_1256_ = lean_unsigned_to_nat(0u);
v___y_1237_ = v_toCold_1249_;
v___y_1238_ = v___f_1253_;
v___y_1239_ = v_suppressElabErrors_1251_;
v___y_1240_ = v___y_1247_;
v___y_1241_ = v_ref_1254_;
v___y_1242_ = v___y_1248_;
v___y_1243_ = v___x_1256_;
goto v___jp_1236_;
}
}
v___jp_1259_:
{
uint8_t v___x_1261_; uint8_t v___x_1262_; 
v___x_1261_ = 1;
v___x_1262_ = l_Lean_instBEqMessageSeverity_beq(v_severity_1167_, v___x_1261_);
if (v___x_1262_ == 0)
{
v___y_1247_ = v___y_1260_;
v___y_1248_ = v_severity_1167_;
goto v___jp_1246_;
}
else
{
lean_object* v___x_1263_; lean_object* v___x_1264_; uint8_t v___x_1265_; 
v___x_1263_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1169_);
v___x_1264_ = l_Lean_warningAsError;
v___x_1265_ = l_Lean_Option_get___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__20(v___x_1263_, v___x_1264_);
lean_dec_ref(v___x_1263_);
if (v___x_1265_ == 0)
{
v___y_1247_ = v___y_1260_;
v___y_1248_ = v_severity_1167_;
goto v___jp_1246_;
}
else
{
v___y_1247_ = v___y_1260_;
v___y_1248_ = v___x_1258_;
goto v___jp_1246_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___boxed(lean_object* v_ref_1270_, lean_object* v_msgData_1271_, lean_object* v_severity_1272_, lean_object* v_isSilent_1273_, lean_object* v___y_1274_, lean_object* v___y_1275_, lean_object* v___y_1276_){
_start:
{
uint8_t v_severity_boxed_1277_; uint8_t v_isSilent_boxed_1278_; lean_object* v_res_1279_; 
v_severity_boxed_1277_ = lean_unbox(v_severity_1272_);
v_isSilent_boxed_1278_ = lean_unbox(v_isSilent_1273_);
v_res_1279_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49(v_ref_1270_, v_msgData_1271_, v_severity_boxed_1277_, v_isSilent_boxed_1278_, v___y_1274_, v___y_1275_);
lean_dec(v___y_1275_);
lean_dec_ref(v___y_1274_);
lean_dec(v_ref_1270_);
return v_res_1279_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35(lean_object* v_msgData_1280_, uint8_t v_severity_1281_, uint8_t v_isSilent_1282_, lean_object* v___y_1283_, lean_object* v___y_1284_){
_start:
{
lean_object* v_ref_1286_; lean_object* v___x_1287_; 
v_ref_1286_ = lean_ctor_get(v___y_1283_, 2);
v___x_1287_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49(v_ref_1286_, v_msgData_1280_, v_severity_1281_, v_isSilent_1282_, v___y_1283_, v___y_1284_);
return v___x_1287_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35___boxed(lean_object* v_msgData_1288_, lean_object* v_severity_1289_, lean_object* v_isSilent_1290_, lean_object* v___y_1291_, lean_object* v___y_1292_, lean_object* v___y_1293_){
_start:
{
uint8_t v_severity_boxed_1294_; uint8_t v_isSilent_boxed_1295_; lean_object* v_res_1296_; 
v_severity_boxed_1294_ = lean_unbox(v_severity_1289_);
v_isSilent_boxed_1295_ = lean_unbox(v_isSilent_1290_);
v_res_1296_ = l_Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35(v_msgData_1288_, v_severity_boxed_1294_, v_isSilent_boxed_1295_, v___y_1291_, v___y_1292_);
lean_dec(v___y_1292_);
lean_dec_ref(v___y_1291_);
return v_res_1296_;
}
}
LEAN_EXPORT lean_object* l_Lean_logError___at___00main_spec__15(lean_object* v_msgData_1297_, lean_object* v___y_1298_, lean_object* v___y_1299_){
_start:
{
uint8_t v___x_1301_; uint8_t v___x_1302_; lean_object* v___x_1303_; 
v___x_1301_ = 2;
v___x_1302_ = 0;
v___x_1303_ = l_Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35(v_msgData_1297_, v___x_1301_, v___x_1302_, v___y_1298_, v___y_1299_);
return v___x_1303_;
}
}
LEAN_EXPORT lean_object* l_Lean_logError___at___00main_spec__15___boxed(lean_object* v_msgData_1304_, lean_object* v___y_1305_, lean_object* v___y_1306_, lean_object* v___y_1307_){
_start:
{
lean_object* v_res_1308_; 
v_res_1308_ = l_Lean_logError___at___00main_spec__15(v_msgData_1304_, v___y_1305_, v___y_1306_);
lean_dec(v___y_1306_);
lean_dec_ref(v___y_1305_);
return v_res_1308_;
}
}
LEAN_EXPORT lean_object* l_IO_print___at___00IO_println___at___00main_spec__1_spec__1(lean_object* v_s_1309_){
_start:
{
lean_object* v___x_1311_; lean_object* v_putStr_1312_; lean_object* v___x_1313_; 
v___x_1311_ = lean_get_stdout();
v_putStr_1312_ = lean_ctor_get(v___x_1311_, 4);
lean_inc_ref(v_putStr_1312_);
lean_dec_ref(v___x_1311_);
v___x_1313_ = lean_apply_2(v_putStr_1312_, v_s_1309_, lean_box(0));
return v___x_1313_;
}
}
LEAN_EXPORT lean_object* l_IO_print___at___00IO_println___at___00main_spec__1_spec__1___boxed(lean_object* v_s_1314_, lean_object* v_a_1315_){
_start:
{
lean_object* v_res_1316_; 
v_res_1316_ = l_IO_print___at___00IO_println___at___00main_spec__1_spec__1(v_s_1314_);
return v_res_1316_;
}
}
LEAN_EXPORT lean_object* l_IO_println___at___00main_spec__1(lean_object* v_s_1317_){
_start:
{
uint32_t v___x_1319_; lean_object* v___x_1320_; lean_object* v___x_1321_; 
v___x_1319_ = 10;
v___x_1320_ = lean_string_push(v_s_1317_, v___x_1319_);
v___x_1321_ = l_IO_print___at___00IO_println___at___00main_spec__1_spec__1(v___x_1320_);
return v___x_1321_;
}
}
LEAN_EXPORT lean_object* l_IO_println___at___00main_spec__1___boxed(lean_object* v_s_1322_, lean_object* v_a_1323_){
_start:
{
lean_object* v_res_1324_; 
v_res_1324_ = l_IO_println___at___00main_spec__1(v_s_1322_);
return v_res_1324_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18_spec__33(lean_object* v_as_1328_, size_t v_sz_1329_, size_t v_i_1330_, lean_object* v_b_1331_){
_start:
{
uint8_t v___x_1333_; 
v___x_1333_ = lean_usize_dec_lt(v_i_1330_, v_sz_1329_);
if (v___x_1333_ == 0)
{
lean_object* v___x_1334_; 
v___x_1334_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1334_, 0, v_b_1331_);
return v___x_1334_;
}
else
{
uint8_t v___x_1335_; lean_object* v_a_1336_; lean_object* v___x_1337_; lean_object* v___x_1338_; 
lean_dec_ref(v_b_1331_);
v___x_1335_ = 0;
v_a_1336_ = lean_array_uget_borrowed(v_as_1328_, v_i_1330_);
lean_inc(v_a_1336_);
v___x_1337_ = l_Lean_Message_toString(v_a_1336_, v___x_1335_);
v___x_1338_ = l_IO_eprintln___at___00main_spec__8(v___x_1337_);
if (lean_ptr_tag(v___x_1338_) == 0)
{
lean_object* v___x_1339_; size_t v___x_1340_; size_t v___x_1341_; 
lean_dec_ref_known(v___x_1338_, 1);
v___x_1339_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18_spec__33___closed__0));
v___x_1340_ = ((size_t)1ULL);
v___x_1341_ = lean_usize_add(v_i_1330_, v___x_1340_);
v_i_1330_ = v___x_1341_;
v_b_1331_ = v___x_1339_;
goto _start;
}
else
{
lean_object* v_a_1343_; lean_object* v___x_1345_; uint8_t v_isShared_1346_; uint8_t v_isSharedCheck_1350_; 
v_a_1343_ = lean_ctor_get(v___x_1338_, 0);
v_isSharedCheck_1350_ = !lean_is_exclusive(v___x_1338_);
if (v_isSharedCheck_1350_ == 0)
{
v___x_1345_ = v___x_1338_;
v_isShared_1346_ = v_isSharedCheck_1350_;
goto v_resetjp_1344_;
}
else
{
lean_inc(v_a_1343_);
lean_dec(v___x_1338_);
v___x_1345_ = lean_box(0);
v_isShared_1346_ = v_isSharedCheck_1350_;
goto v_resetjp_1344_;
}
v_resetjp_1344_:
{
lean_object* v___x_1348_; 
if (v_isShared_1346_ == 0)
{
v___x_1348_ = v___x_1345_;
goto v_reusejp_1347_;
}
else
{
lean_object* v_reuseFailAlloc_1349_; 
v_reuseFailAlloc_1349_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1349_, 0, v_a_1343_);
v___x_1348_ = v_reuseFailAlloc_1349_;
goto v_reusejp_1347_;
}
v_reusejp_1347_:
{
return v___x_1348_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18_spec__33___boxed(lean_object* v_as_1351_, lean_object* v_sz_1352_, lean_object* v_i_1353_, lean_object* v_b_1354_, lean_object* v___y_1355_){
_start:
{
size_t v_sz_boxed_1356_; size_t v_i_boxed_1357_; lean_object* v_res_1358_; 
v_sz_boxed_1356_ = lean_unbox_usize(v_sz_1352_);
lean_dec(v_sz_1352_);
v_i_boxed_1357_ = lean_unbox_usize(v_i_1353_);
lean_dec(v_i_1353_);
v_res_1358_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18_spec__33(v_as_1351_, v_sz_boxed_1356_, v_i_boxed_1357_, v_b_1354_);
lean_dec_ref(v_as_1351_);
return v_res_1358_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18(lean_object* v_as_1359_, size_t v_sz_1360_, size_t v_i_1361_, lean_object* v_b_1362_){
_start:
{
uint8_t v___x_1364_; 
v___x_1364_ = lean_usize_dec_lt(v_i_1361_, v_sz_1360_);
if (v___x_1364_ == 0)
{
lean_object* v___x_1365_; 
v___x_1365_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1365_, 0, v_b_1362_);
return v___x_1365_;
}
else
{
uint8_t v___x_1366_; lean_object* v_a_1367_; lean_object* v___x_1368_; lean_object* v___x_1369_; 
lean_dec_ref(v_b_1362_);
v___x_1366_ = 0;
v_a_1367_ = lean_array_uget_borrowed(v_as_1359_, v_i_1361_);
lean_inc(v_a_1367_);
v___x_1368_ = l_Lean_Message_toString(v_a_1367_, v___x_1366_);
v___x_1369_ = l_IO_eprintln___at___00main_spec__8(v___x_1368_);
if (lean_ptr_tag(v___x_1369_) == 0)
{
lean_object* v___x_1370_; size_t v___x_1371_; size_t v___x_1372_; lean_object* v___x_1373_; 
lean_dec_ref_known(v___x_1369_, 1);
v___x_1370_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18_spec__33___closed__0));
v___x_1371_ = ((size_t)1ULL);
v___x_1372_ = lean_usize_add(v_i_1361_, v___x_1371_);
v___x_1373_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18_spec__33(v_as_1359_, v_sz_1360_, v___x_1372_, v___x_1370_);
return v___x_1373_;
}
else
{
lean_object* v_a_1374_; lean_object* v___x_1376_; uint8_t v_isShared_1377_; uint8_t v_isSharedCheck_1381_; 
v_a_1374_ = lean_ctor_get(v___x_1369_, 0);
v_isSharedCheck_1381_ = !lean_is_exclusive(v___x_1369_);
if (v_isSharedCheck_1381_ == 0)
{
v___x_1376_ = v___x_1369_;
v_isShared_1377_ = v_isSharedCheck_1381_;
goto v_resetjp_1375_;
}
else
{
lean_inc(v_a_1374_);
lean_dec(v___x_1369_);
v___x_1376_ = lean_box(0);
v_isShared_1377_ = v_isSharedCheck_1381_;
goto v_resetjp_1375_;
}
v_resetjp_1375_:
{
lean_object* v___x_1379_; 
if (v_isShared_1377_ == 0)
{
v___x_1379_ = v___x_1376_;
goto v_reusejp_1378_;
}
else
{
lean_object* v_reuseFailAlloc_1380_; 
v_reuseFailAlloc_1380_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1380_, 0, v_a_1374_);
v___x_1379_ = v_reuseFailAlloc_1380_;
goto v_reusejp_1378_;
}
v_reusejp_1378_:
{
return v___x_1379_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18___boxed(lean_object* v_as_1382_, lean_object* v_sz_1383_, lean_object* v_i_1384_, lean_object* v_b_1385_, lean_object* v___y_1386_){
_start:
{
size_t v_sz_boxed_1387_; size_t v_i_boxed_1388_; lean_object* v_res_1389_; 
v_sz_boxed_1387_ = lean_unbox_usize(v_sz_1383_);
lean_dec(v_sz_1383_);
v_i_boxed_1388_ = lean_unbox_usize(v_i_1384_);
lean_dec(v_i_1384_);
v_res_1389_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18(v_as_1382_, v_sz_boxed_1387_, v_i_boxed_1388_, v_b_1385_);
lean_dec_ref(v_as_1382_);
return v_res_1389_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15(lean_object* v_init_1390_, lean_object* v_n_1391_, lean_object* v_b_1392_){
_start:
{
if (lean_ptr_tag(v_n_1391_) == 0)
{
lean_object* v_cs_1394_; lean_object* v___x_1395_; lean_object* v___x_1396_; size_t v_sz_1397_; size_t v___x_1398_; lean_object* v___x_1399_; 
v_cs_1394_ = lean_ctor_get(v_n_1391_, 0);
v___x_1395_ = lean_box(0);
v___x_1396_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1396_, 0, v___x_1395_);
lean_ctor_set(v___x_1396_, 1, v_b_1392_);
v_sz_1397_ = lean_array_size(v_cs_1394_);
v___x_1398_ = ((size_t)0ULL);
v___x_1399_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__17(v_init_1390_, v_cs_1394_, v_sz_1397_, v___x_1398_, v___x_1396_);
if (lean_ptr_tag(v___x_1399_) == 0)
{
lean_object* v_a_1400_; lean_object* v___x_1402_; uint8_t v_isShared_1403_; uint8_t v_isSharedCheck_1414_; 
v_a_1400_ = lean_ctor_get(v___x_1399_, 0);
v_isSharedCheck_1414_ = !lean_is_exclusive(v___x_1399_);
if (v_isSharedCheck_1414_ == 0)
{
v___x_1402_ = v___x_1399_;
v_isShared_1403_ = v_isSharedCheck_1414_;
goto v_resetjp_1401_;
}
else
{
lean_inc(v_a_1400_);
lean_dec(v___x_1399_);
v___x_1402_ = lean_box(0);
v_isShared_1403_ = v_isSharedCheck_1414_;
goto v_resetjp_1401_;
}
v_resetjp_1401_:
{
lean_object* v_fst_1404_; 
v_fst_1404_ = lean_ctor_get(v_a_1400_, 0);
if (!lean_is_scalar(v_fst_1404_))
{
lean_object* v_val_1410_; lean_object* v___x_1412_; 
lean_inc_ref(v_fst_1404_);
lean_dec(v_a_1400_);
v_val_1410_ = lean_ctor_get(v_fst_1404_, 0);
lean_inc(v_val_1410_);
lean_dec_ref_known(v_fst_1404_, 1);
if (v_isShared_1403_ == 0)
{
lean_ctor_set(v___x_1402_, 0, v_val_1410_);
v___x_1412_ = v___x_1402_;
goto v_reusejp_1411_;
}
else
{
lean_object* v_reuseFailAlloc_1413_; 
v_reuseFailAlloc_1413_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1413_, 0, v_val_1410_);
v___x_1412_ = v_reuseFailAlloc_1413_;
goto v_reusejp_1411_;
}
v_reusejp_1411_:
{
return v___x_1412_;
}
}
else
{
lean_object* v_snd_1405_; lean_object* v___x_1406_; lean_object* v___x_1408_; 
v_snd_1405_ = lean_ctor_get(v_a_1400_, 1);
lean_inc(v_snd_1405_);
lean_dec(v_a_1400_);
v___x_1406_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1406_, 0, v_snd_1405_);
if (v_isShared_1403_ == 0)
{
lean_ctor_set(v___x_1402_, 0, v___x_1406_);
v___x_1408_ = v___x_1402_;
goto v_reusejp_1407_;
}
else
{
lean_object* v_reuseFailAlloc_1409_; 
v_reuseFailAlloc_1409_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1409_, 0, v___x_1406_);
v___x_1408_ = v_reuseFailAlloc_1409_;
goto v_reusejp_1407_;
}
v_reusejp_1407_:
{
return v___x_1408_;
}
}
}
}
else
{
lean_object* v_a_1415_; lean_object* v___x_1417_; uint8_t v_isShared_1418_; uint8_t v_isSharedCheck_1422_; 
v_a_1415_ = lean_ctor_get(v___x_1399_, 0);
v_isSharedCheck_1422_ = !lean_is_exclusive(v___x_1399_);
if (v_isSharedCheck_1422_ == 0)
{
v___x_1417_ = v___x_1399_;
v_isShared_1418_ = v_isSharedCheck_1422_;
goto v_resetjp_1416_;
}
else
{
lean_inc(v_a_1415_);
lean_dec(v___x_1399_);
v___x_1417_ = lean_box(0);
v_isShared_1418_ = v_isSharedCheck_1422_;
goto v_resetjp_1416_;
}
v_resetjp_1416_:
{
lean_object* v___x_1420_; 
if (v_isShared_1418_ == 0)
{
v___x_1420_ = v___x_1417_;
goto v_reusejp_1419_;
}
else
{
lean_object* v_reuseFailAlloc_1421_; 
v_reuseFailAlloc_1421_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1421_, 0, v_a_1415_);
v___x_1420_ = v_reuseFailAlloc_1421_;
goto v_reusejp_1419_;
}
v_reusejp_1419_:
{
return v___x_1420_;
}
}
}
}
else
{
lean_object* v_vs_1423_; lean_object* v___x_1424_; lean_object* v___x_1425_; size_t v_sz_1426_; size_t v___x_1427_; lean_object* v___x_1428_; 
v_vs_1423_ = lean_ctor_get(v_n_1391_, 0);
v___x_1424_ = lean_box(0);
v___x_1425_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1425_, 0, v___x_1424_);
lean_ctor_set(v___x_1425_, 1, v_b_1392_);
v_sz_1426_ = lean_array_size(v_vs_1423_);
v___x_1427_ = ((size_t)0ULL);
v___x_1428_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18(v_vs_1423_, v_sz_1426_, v___x_1427_, v___x_1425_);
if (lean_ptr_tag(v___x_1428_) == 0)
{
lean_object* v_a_1429_; lean_object* v___x_1431_; uint8_t v_isShared_1432_; uint8_t v_isSharedCheck_1443_; 
v_a_1429_ = lean_ctor_get(v___x_1428_, 0);
v_isSharedCheck_1443_ = !lean_is_exclusive(v___x_1428_);
if (v_isSharedCheck_1443_ == 0)
{
v___x_1431_ = v___x_1428_;
v_isShared_1432_ = v_isSharedCheck_1443_;
goto v_resetjp_1430_;
}
else
{
lean_inc(v_a_1429_);
lean_dec(v___x_1428_);
v___x_1431_ = lean_box(0);
v_isShared_1432_ = v_isSharedCheck_1443_;
goto v_resetjp_1430_;
}
v_resetjp_1430_:
{
lean_object* v_fst_1433_; 
v_fst_1433_ = lean_ctor_get(v_a_1429_, 0);
if (!lean_is_scalar(v_fst_1433_))
{
lean_object* v_val_1439_; lean_object* v___x_1441_; 
lean_inc_ref(v_fst_1433_);
lean_dec(v_a_1429_);
v_val_1439_ = lean_ctor_get(v_fst_1433_, 0);
lean_inc(v_val_1439_);
lean_dec_ref_known(v_fst_1433_, 1);
if (v_isShared_1432_ == 0)
{
lean_ctor_set(v___x_1431_, 0, v_val_1439_);
v___x_1441_ = v___x_1431_;
goto v_reusejp_1440_;
}
else
{
lean_object* v_reuseFailAlloc_1442_; 
v_reuseFailAlloc_1442_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1442_, 0, v_val_1439_);
v___x_1441_ = v_reuseFailAlloc_1442_;
goto v_reusejp_1440_;
}
v_reusejp_1440_:
{
return v___x_1441_;
}
}
else
{
lean_object* v_snd_1434_; lean_object* v___x_1435_; lean_object* v___x_1437_; 
v_snd_1434_ = lean_ctor_get(v_a_1429_, 1);
lean_inc(v_snd_1434_);
lean_dec(v_a_1429_);
v___x_1435_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1435_, 0, v_snd_1434_);
if (v_isShared_1432_ == 0)
{
lean_ctor_set(v___x_1431_, 0, v___x_1435_);
v___x_1437_ = v___x_1431_;
goto v_reusejp_1436_;
}
else
{
lean_object* v_reuseFailAlloc_1438_; 
v_reuseFailAlloc_1438_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1438_, 0, v___x_1435_);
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
else
{
lean_object* v_a_1444_; lean_object* v___x_1446_; uint8_t v_isShared_1447_; uint8_t v_isSharedCheck_1451_; 
v_a_1444_ = lean_ctor_get(v___x_1428_, 0);
v_isSharedCheck_1451_ = !lean_is_exclusive(v___x_1428_);
if (v_isSharedCheck_1451_ == 0)
{
v___x_1446_ = v___x_1428_;
v_isShared_1447_ = v_isSharedCheck_1451_;
goto v_resetjp_1445_;
}
else
{
lean_inc(v_a_1444_);
lean_dec(v___x_1428_);
v___x_1446_ = lean_box(0);
v_isShared_1447_ = v_isSharedCheck_1451_;
goto v_resetjp_1445_;
}
v_resetjp_1445_:
{
lean_object* v___x_1449_; 
if (v_isShared_1447_ == 0)
{
v___x_1449_ = v___x_1446_;
goto v_reusejp_1448_;
}
else
{
lean_object* v_reuseFailAlloc_1450_; 
v_reuseFailAlloc_1450_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1450_, 0, v_a_1444_);
v___x_1449_ = v_reuseFailAlloc_1450_;
goto v_reusejp_1448_;
}
v_reusejp_1448_:
{
return v___x_1449_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__17(lean_object* v_init_1452_, lean_object* v_as_1453_, size_t v_sz_1454_, size_t v_i_1455_, lean_object* v_b_1456_){
_start:
{
uint8_t v___x_1458_; 
v___x_1458_ = lean_usize_dec_lt(v_i_1455_, v_sz_1454_);
if (v___x_1458_ == 0)
{
lean_object* v___x_1459_; 
v___x_1459_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1459_, 0, v_b_1456_);
return v___x_1459_;
}
else
{
lean_object* v_snd_1460_; lean_object* v___x_1462_; uint8_t v_isShared_1463_; uint8_t v_isSharedCheck_1494_; 
v_snd_1460_ = lean_ctor_get(v_b_1456_, 1);
v_isSharedCheck_1494_ = !lean_is_exclusive(v_b_1456_);
if (v_isSharedCheck_1494_ == 0)
{
lean_object* v_unused_1495_; 
v_unused_1495_ = lean_ctor_get(v_b_1456_, 0);
lean_dec(v_unused_1495_);
v___x_1462_ = v_b_1456_;
v_isShared_1463_ = v_isSharedCheck_1494_;
goto v_resetjp_1461_;
}
else
{
lean_inc(v_snd_1460_);
lean_dec(v_b_1456_);
v___x_1462_ = lean_box(0);
v_isShared_1463_ = v_isSharedCheck_1494_;
goto v_resetjp_1461_;
}
v_resetjp_1461_:
{
lean_object* v___x_1464_; lean_object* v_a_1465_; lean_object* v___x_1466_; 
v___x_1464_ = lean_box(0);
v_a_1465_ = lean_array_uget_borrowed(v_as_1453_, v_i_1455_);
lean_inc(v_snd_1460_);
v___x_1466_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15(v_init_1452_, v_a_1465_, v_snd_1460_);
if (lean_ptr_tag(v___x_1466_) == 0)
{
lean_object* v_a_1467_; lean_object* v___x_1469_; uint8_t v_isShared_1470_; uint8_t v_isSharedCheck_1485_; 
v_a_1467_ = lean_ctor_get(v___x_1466_, 0);
v_isSharedCheck_1485_ = !lean_is_exclusive(v___x_1466_);
if (v_isSharedCheck_1485_ == 0)
{
v___x_1469_ = v___x_1466_;
v_isShared_1470_ = v_isSharedCheck_1485_;
goto v_resetjp_1468_;
}
else
{
lean_inc(v_a_1467_);
lean_dec(v___x_1466_);
v___x_1469_ = lean_box(0);
v_isShared_1470_ = v_isSharedCheck_1485_;
goto v_resetjp_1468_;
}
v_resetjp_1468_:
{
if (lean_obj_tag(v_a_1467_) == 0)
{
lean_object* v___x_1471_; lean_object* v___x_1473_; 
v___x_1471_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1471_, 0, v_a_1467_);
if (v_isShared_1463_ == 0)
{
lean_ctor_set(v___x_1462_, 0, v___x_1471_);
v___x_1473_ = v___x_1462_;
goto v_reusejp_1472_;
}
else
{
lean_object* v_reuseFailAlloc_1477_; 
v_reuseFailAlloc_1477_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1477_, 0, v___x_1471_);
lean_ctor_set(v_reuseFailAlloc_1477_, 1, v_snd_1460_);
v___x_1473_ = v_reuseFailAlloc_1477_;
goto v_reusejp_1472_;
}
v_reusejp_1472_:
{
lean_object* v___x_1475_; 
if (v_isShared_1470_ == 0)
{
lean_ctor_set(v___x_1469_, 0, v___x_1473_);
v___x_1475_ = v___x_1469_;
goto v_reusejp_1474_;
}
else
{
lean_object* v_reuseFailAlloc_1476_; 
v_reuseFailAlloc_1476_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1476_, 0, v___x_1473_);
v___x_1475_ = v_reuseFailAlloc_1476_;
goto v_reusejp_1474_;
}
v_reusejp_1474_:
{
return v___x_1475_;
}
}
}
else
{
lean_object* v_a_1478_; lean_object* v___x_1480_; 
lean_del_object(v___x_1469_);
lean_dec(v_snd_1460_);
v_a_1478_ = lean_ctor_get(v_a_1467_, 0);
lean_inc(v_a_1478_);
lean_dec_ref_known(v_a_1467_, 1);
if (v_isShared_1463_ == 0)
{
lean_ctor_set(v___x_1462_, 1, v_a_1478_);
lean_ctor_set(v___x_1462_, 0, v___x_1464_);
v___x_1480_ = v___x_1462_;
goto v_reusejp_1479_;
}
else
{
lean_object* v_reuseFailAlloc_1484_; 
v_reuseFailAlloc_1484_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1484_, 0, v___x_1464_);
lean_ctor_set(v_reuseFailAlloc_1484_, 1, v_a_1478_);
v___x_1480_ = v_reuseFailAlloc_1484_;
goto v_reusejp_1479_;
}
v_reusejp_1479_:
{
size_t v___x_1481_; size_t v___x_1482_; 
v___x_1481_ = ((size_t)1ULL);
v___x_1482_ = lean_usize_add(v_i_1455_, v___x_1481_);
v_i_1455_ = v___x_1482_;
v_b_1456_ = v___x_1480_;
goto _start;
}
}
}
}
else
{
lean_object* v_a_1486_; lean_object* v___x_1488_; uint8_t v_isShared_1489_; uint8_t v_isSharedCheck_1493_; 
lean_del_object(v___x_1462_);
lean_dec(v_snd_1460_);
v_a_1486_ = lean_ctor_get(v___x_1466_, 0);
v_isSharedCheck_1493_ = !lean_is_exclusive(v___x_1466_);
if (v_isSharedCheck_1493_ == 0)
{
v___x_1488_ = v___x_1466_;
v_isShared_1489_ = v_isSharedCheck_1493_;
goto v_resetjp_1487_;
}
else
{
lean_inc(v_a_1486_);
lean_dec(v___x_1466_);
v___x_1488_ = lean_box(0);
v_isShared_1489_ = v_isSharedCheck_1493_;
goto v_resetjp_1487_;
}
v_resetjp_1487_:
{
lean_object* v___x_1491_; 
if (v_isShared_1489_ == 0)
{
v___x_1491_ = v___x_1488_;
goto v_reusejp_1490_;
}
else
{
lean_object* v_reuseFailAlloc_1492_; 
v_reuseFailAlloc_1492_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1492_, 0, v_a_1486_);
v___x_1491_ = v_reuseFailAlloc_1492_;
goto v_reusejp_1490_;
}
v_reusejp_1490_:
{
return v___x_1491_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__17___boxed(lean_object* v_init_1496_, lean_object* v_as_1497_, lean_object* v_sz_1498_, lean_object* v_i_1499_, lean_object* v_b_1500_, lean_object* v___y_1501_){
_start:
{
size_t v_sz_boxed_1502_; size_t v_i_boxed_1503_; lean_object* v_res_1504_; 
v_sz_boxed_1502_ = lean_unbox_usize(v_sz_1498_);
lean_dec(v_sz_1498_);
v_i_boxed_1503_ = lean_unbox_usize(v_i_1499_);
lean_dec(v_i_1499_);
v_res_1504_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__17(v_init_1496_, v_as_1497_, v_sz_boxed_1502_, v_i_boxed_1503_, v_b_1500_);
lean_dec_ref(v_as_1497_);
return v_res_1504_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15___boxed(lean_object* v_init_1505_, lean_object* v_n_1506_, lean_object* v_b_1507_, lean_object* v___y_1508_){
_start:
{
lean_object* v_res_1509_; 
v_res_1509_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15(v_init_1505_, v_n_1506_, v_b_1507_);
lean_dec_ref(v_n_1506_);
return v_res_1509_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16_spec__20(lean_object* v_as_1513_, size_t v_sz_1514_, size_t v_i_1515_, lean_object* v_b_1516_){
_start:
{
uint8_t v___x_1518_; 
v___x_1518_ = lean_usize_dec_lt(v_i_1515_, v_sz_1514_);
if (v___x_1518_ == 0)
{
lean_object* v___x_1519_; 
v___x_1519_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1519_, 0, v_b_1516_);
return v___x_1519_;
}
else
{
uint8_t v___x_1520_; lean_object* v_a_1521_; lean_object* v___x_1522_; lean_object* v___x_1523_; 
lean_dec_ref(v_b_1516_);
v___x_1520_ = 0;
v_a_1521_ = lean_array_uget_borrowed(v_as_1513_, v_i_1515_);
lean_inc(v_a_1521_);
v___x_1522_ = l_Lean_Message_toString(v_a_1521_, v___x_1520_);
v___x_1523_ = l_IO_eprintln___at___00main_spec__8(v___x_1522_);
if (lean_ptr_tag(v___x_1523_) == 0)
{
lean_object* v___x_1524_; size_t v___x_1525_; size_t v___x_1526_; 
lean_dec_ref_known(v___x_1523_, 1);
v___x_1524_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16_spec__20___closed__0));
v___x_1525_ = ((size_t)1ULL);
v___x_1526_ = lean_usize_add(v_i_1515_, v___x_1525_);
v_i_1515_ = v___x_1526_;
v_b_1516_ = v___x_1524_;
goto _start;
}
else
{
lean_object* v_a_1528_; lean_object* v___x_1530_; uint8_t v_isShared_1531_; uint8_t v_isSharedCheck_1535_; 
v_a_1528_ = lean_ctor_get(v___x_1523_, 0);
v_isSharedCheck_1535_ = !lean_is_exclusive(v___x_1523_);
if (v_isSharedCheck_1535_ == 0)
{
v___x_1530_ = v___x_1523_;
v_isShared_1531_ = v_isSharedCheck_1535_;
goto v_resetjp_1529_;
}
else
{
lean_inc(v_a_1528_);
lean_dec(v___x_1523_);
v___x_1530_ = lean_box(0);
v_isShared_1531_ = v_isSharedCheck_1535_;
goto v_resetjp_1529_;
}
v_resetjp_1529_:
{
lean_object* v___x_1533_; 
if (v_isShared_1531_ == 0)
{
v___x_1533_ = v___x_1530_;
goto v_reusejp_1532_;
}
else
{
lean_object* v_reuseFailAlloc_1534_; 
v_reuseFailAlloc_1534_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1534_, 0, v_a_1528_);
v___x_1533_ = v_reuseFailAlloc_1534_;
goto v_reusejp_1532_;
}
v_reusejp_1532_:
{
return v___x_1533_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16_spec__20___boxed(lean_object* v_as_1536_, lean_object* v_sz_1537_, lean_object* v_i_1538_, lean_object* v_b_1539_, lean_object* v___y_1540_){
_start:
{
size_t v_sz_boxed_1541_; size_t v_i_boxed_1542_; lean_object* v_res_1543_; 
v_sz_boxed_1541_ = lean_unbox_usize(v_sz_1537_);
lean_dec(v_sz_1537_);
v_i_boxed_1542_ = lean_unbox_usize(v_i_1538_);
lean_dec(v_i_1538_);
v_res_1543_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16_spec__20(v_as_1536_, v_sz_boxed_1541_, v_i_boxed_1542_, v_b_1539_);
lean_dec_ref(v_as_1536_);
return v_res_1543_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16(lean_object* v_as_1544_, size_t v_sz_1545_, size_t v_i_1546_, lean_object* v_b_1547_){
_start:
{
uint8_t v___x_1549_; 
v___x_1549_ = lean_usize_dec_lt(v_i_1546_, v_sz_1545_);
if (v___x_1549_ == 0)
{
lean_object* v___x_1550_; 
v___x_1550_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1550_, 0, v_b_1547_);
return v___x_1550_;
}
else
{
uint8_t v___x_1551_; lean_object* v_a_1552_; lean_object* v___x_1553_; lean_object* v___x_1554_; 
lean_dec_ref(v_b_1547_);
v___x_1551_ = 0;
v_a_1552_ = lean_array_uget_borrowed(v_as_1544_, v_i_1546_);
lean_inc(v_a_1552_);
v___x_1553_ = l_Lean_Message_toString(v_a_1552_, v___x_1551_);
v___x_1554_ = l_IO_eprintln___at___00main_spec__8(v___x_1553_);
if (lean_ptr_tag(v___x_1554_) == 0)
{
lean_object* v___x_1555_; size_t v___x_1556_; size_t v___x_1557_; lean_object* v___x_1558_; 
lean_dec_ref_known(v___x_1554_, 1);
v___x_1555_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16_spec__20___closed__0));
v___x_1556_ = ((size_t)1ULL);
v___x_1557_ = lean_usize_add(v_i_1546_, v___x_1556_);
v___x_1558_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16_spec__20(v_as_1544_, v_sz_1545_, v___x_1557_, v___x_1555_);
return v___x_1558_;
}
else
{
lean_object* v_a_1559_; lean_object* v___x_1561_; uint8_t v_isShared_1562_; uint8_t v_isSharedCheck_1566_; 
v_a_1559_ = lean_ctor_get(v___x_1554_, 0);
v_isSharedCheck_1566_ = !lean_is_exclusive(v___x_1554_);
if (v_isSharedCheck_1566_ == 0)
{
v___x_1561_ = v___x_1554_;
v_isShared_1562_ = v_isSharedCheck_1566_;
goto v_resetjp_1560_;
}
else
{
lean_inc(v_a_1559_);
lean_dec(v___x_1554_);
v___x_1561_ = lean_box(0);
v_isShared_1562_ = v_isSharedCheck_1566_;
goto v_resetjp_1560_;
}
v_resetjp_1560_:
{
lean_object* v___x_1564_; 
if (v_isShared_1562_ == 0)
{
v___x_1564_ = v___x_1561_;
goto v_reusejp_1563_;
}
else
{
lean_object* v_reuseFailAlloc_1565_; 
v_reuseFailAlloc_1565_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1565_, 0, v_a_1559_);
v___x_1564_ = v_reuseFailAlloc_1565_;
goto v_reusejp_1563_;
}
v_reusejp_1563_:
{
return v___x_1564_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16___boxed(lean_object* v_as_1567_, lean_object* v_sz_1568_, lean_object* v_i_1569_, lean_object* v_b_1570_, lean_object* v___y_1571_){
_start:
{
size_t v_sz_boxed_1572_; size_t v_i_boxed_1573_; lean_object* v_res_1574_; 
v_sz_boxed_1572_ = lean_unbox_usize(v_sz_1568_);
lean_dec(v_sz_1568_);
v_i_boxed_1573_ = lean_unbox_usize(v_i_1569_);
lean_dec(v_i_1569_);
v_res_1574_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16(v_as_1567_, v_sz_boxed_1572_, v_i_boxed_1573_, v_b_1570_);
lean_dec_ref(v_as_1567_);
return v_res_1574_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00main_spec__9(lean_object* v_t_1575_, lean_object* v_init_1576_){
_start:
{
lean_object* v_root_1578_; lean_object* v_tail_1579_; lean_object* v___x_1580_; 
v_root_1578_ = lean_ctor_get(v_t_1575_, 0);
v_tail_1579_ = lean_ctor_get(v_t_1575_, 1);
v___x_1580_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15(v_init_1576_, v_root_1578_, v_init_1576_);
if (lean_ptr_tag(v___x_1580_) == 0)
{
lean_object* v_a_1581_; lean_object* v___x_1583_; uint8_t v_isShared_1584_; uint8_t v_isSharedCheck_1617_; 
v_a_1581_ = lean_ctor_get(v___x_1580_, 0);
v_isSharedCheck_1617_ = !lean_is_exclusive(v___x_1580_);
if (v_isSharedCheck_1617_ == 0)
{
v___x_1583_ = v___x_1580_;
v_isShared_1584_ = v_isSharedCheck_1617_;
goto v_resetjp_1582_;
}
else
{
lean_inc(v_a_1581_);
lean_dec(v___x_1580_);
v___x_1583_ = lean_box(0);
v_isShared_1584_ = v_isSharedCheck_1617_;
goto v_resetjp_1582_;
}
v_resetjp_1582_:
{
if (lean_obj_tag(v_a_1581_) == 0)
{
lean_object* v_a_1585_; lean_object* v___x_1587_; 
v_a_1585_ = lean_ctor_get(v_a_1581_, 0);
lean_inc(v_a_1585_);
lean_dec_ref_known(v_a_1581_, 1);
if (v_isShared_1584_ == 0)
{
lean_ctor_set(v___x_1583_, 0, v_a_1585_);
v___x_1587_ = v___x_1583_;
goto v_reusejp_1586_;
}
else
{
lean_object* v_reuseFailAlloc_1588_; 
v_reuseFailAlloc_1588_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1588_, 0, v_a_1585_);
v___x_1587_ = v_reuseFailAlloc_1588_;
goto v_reusejp_1586_;
}
v_reusejp_1586_:
{
return v___x_1587_;
}
}
else
{
lean_object* v_a_1589_; lean_object* v___x_1590_; lean_object* v___x_1591_; size_t v_sz_1592_; size_t v___x_1593_; lean_object* v___x_1594_; 
lean_del_object(v___x_1583_);
v_a_1589_ = lean_ctor_get(v_a_1581_, 0);
lean_inc(v_a_1589_);
lean_dec_ref_known(v_a_1581_, 1);
v___x_1590_ = lean_box(0);
v___x_1591_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1591_, 0, v___x_1590_);
lean_ctor_set(v___x_1591_, 1, v_a_1589_);
v_sz_1592_ = lean_array_size(v_tail_1579_);
v___x_1593_ = ((size_t)0ULL);
v___x_1594_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16(v_tail_1579_, v_sz_1592_, v___x_1593_, v___x_1591_);
if (lean_ptr_tag(v___x_1594_) == 0)
{
lean_object* v_a_1595_; lean_object* v___x_1597_; uint8_t v_isShared_1598_; uint8_t v_isSharedCheck_1608_; 
v_a_1595_ = lean_ctor_get(v___x_1594_, 0);
v_isSharedCheck_1608_ = !lean_is_exclusive(v___x_1594_);
if (v_isSharedCheck_1608_ == 0)
{
v___x_1597_ = v___x_1594_;
v_isShared_1598_ = v_isSharedCheck_1608_;
goto v_resetjp_1596_;
}
else
{
lean_inc(v_a_1595_);
lean_dec(v___x_1594_);
v___x_1597_ = lean_box(0);
v_isShared_1598_ = v_isSharedCheck_1608_;
goto v_resetjp_1596_;
}
v_resetjp_1596_:
{
lean_object* v_fst_1599_; 
v_fst_1599_ = lean_ctor_get(v_a_1595_, 0);
if (!lean_is_scalar(v_fst_1599_))
{
lean_object* v_val_1604_; lean_object* v___x_1606_; 
lean_inc_ref(v_fst_1599_);
lean_dec(v_a_1595_);
v_val_1604_ = lean_ctor_get(v_fst_1599_, 0);
lean_inc(v_val_1604_);
lean_dec_ref_known(v_fst_1599_, 1);
if (v_isShared_1598_ == 0)
{
lean_ctor_set(v___x_1597_, 0, v_val_1604_);
v___x_1606_ = v___x_1597_;
goto v_reusejp_1605_;
}
else
{
lean_object* v_reuseFailAlloc_1607_; 
v_reuseFailAlloc_1607_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1607_, 0, v_val_1604_);
v___x_1606_ = v_reuseFailAlloc_1607_;
goto v_reusejp_1605_;
}
v_reusejp_1605_:
{
return v___x_1606_;
}
}
else
{
lean_object* v_snd_1600_; lean_object* v___x_1602_; 
v_snd_1600_ = lean_ctor_get(v_a_1595_, 1);
lean_inc(v_snd_1600_);
lean_dec(v_a_1595_);
if (v_isShared_1598_ == 0)
{
lean_ctor_set(v___x_1597_, 0, v_snd_1600_);
v___x_1602_ = v___x_1597_;
goto v_reusejp_1601_;
}
else
{
lean_object* v_reuseFailAlloc_1603_; 
v_reuseFailAlloc_1603_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1603_, 0, v_snd_1600_);
v___x_1602_ = v_reuseFailAlloc_1603_;
goto v_reusejp_1601_;
}
v_reusejp_1601_:
{
return v___x_1602_;
}
}
}
}
else
{
lean_object* v_a_1609_; lean_object* v___x_1611_; uint8_t v_isShared_1612_; uint8_t v_isSharedCheck_1616_; 
v_a_1609_ = lean_ctor_get(v___x_1594_, 0);
v_isSharedCheck_1616_ = !lean_is_exclusive(v___x_1594_);
if (v_isSharedCheck_1616_ == 0)
{
v___x_1611_ = v___x_1594_;
v_isShared_1612_ = v_isSharedCheck_1616_;
goto v_resetjp_1610_;
}
else
{
lean_inc(v_a_1609_);
lean_dec(v___x_1594_);
v___x_1611_ = lean_box(0);
v_isShared_1612_ = v_isSharedCheck_1616_;
goto v_resetjp_1610_;
}
v_resetjp_1610_:
{
lean_object* v___x_1614_; 
if (v_isShared_1612_ == 0)
{
v___x_1614_ = v___x_1611_;
goto v_reusejp_1613_;
}
else
{
lean_object* v_reuseFailAlloc_1615_; 
v_reuseFailAlloc_1615_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1615_, 0, v_a_1609_);
v___x_1614_ = v_reuseFailAlloc_1615_;
goto v_reusejp_1613_;
}
v_reusejp_1613_:
{
return v___x_1614_;
}
}
}
}
}
}
else
{
lean_object* v_a_1618_; lean_object* v___x_1620_; uint8_t v_isShared_1621_; uint8_t v_isSharedCheck_1625_; 
v_a_1618_ = lean_ctor_get(v___x_1580_, 0);
v_isSharedCheck_1625_ = !lean_is_exclusive(v___x_1580_);
if (v_isSharedCheck_1625_ == 0)
{
v___x_1620_ = v___x_1580_;
v_isShared_1621_ = v_isSharedCheck_1625_;
goto v_resetjp_1619_;
}
else
{
lean_inc(v_a_1618_);
lean_dec(v___x_1580_);
v___x_1620_ = lean_box(0);
v_isShared_1621_ = v_isSharedCheck_1625_;
goto v_resetjp_1619_;
}
v_resetjp_1619_:
{
lean_object* v___x_1623_; 
if (v_isShared_1621_ == 0)
{
v___x_1623_ = v___x_1620_;
goto v_reusejp_1622_;
}
else
{
lean_object* v_reuseFailAlloc_1624_; 
v_reuseFailAlloc_1624_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1624_, 0, v_a_1618_);
v___x_1623_ = v_reuseFailAlloc_1624_;
goto v_reusejp_1622_;
}
v_reusejp_1622_:
{
return v___x_1623_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00main_spec__9___boxed(lean_object* v_t_1626_, lean_object* v_init_1627_, lean_object* v___y_1628_){
_start:
{
lean_object* v_res_1629_; 
v_res_1629_ = l_Lean_PersistentArray_forIn___at___00main_spec__9(v_t_1626_, v_init_1627_);
lean_dec_ref(v_t_1626_);
return v_res_1629_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32_spec__45___redArg(lean_object* v_as_1630_, size_t v_sz_1631_, size_t v_i_1632_, lean_object* v_b_1633_, lean_object* v___y_1634_){
_start:
{
uint8_t v___x_1636_; 
v___x_1636_ = lean_usize_dec_lt(v_i_1632_, v_sz_1631_);
if (v___x_1636_ == 0)
{
lean_object* v___x_1637_; 
v___x_1637_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1637_, 0, v_b_1633_);
return v___x_1637_;
}
else
{
uint8_t v___x_1638_; lean_object* v_a_1639_; lean_object* v___x_1640_; lean_object* v_ref_1641_; lean_object* v___x_1642_; 
lean_dec_ref(v_b_1633_);
v___x_1638_ = 0;
v_a_1639_ = lean_array_uget_borrowed(v_as_1630_, v_i_1632_);
lean_inc(v_a_1639_);
v___x_1640_ = l_Lean_Message_toString(v_a_1639_, v___x_1638_);
v_ref_1641_ = lean_ctor_get(v___y_1634_, 2);
v___x_1642_ = l_IO_eprintln___at___00main_spec__8(v___x_1640_);
if (lean_ptr_tag(v___x_1642_) == 0)
{
lean_object* v___x_1643_; size_t v___x_1644_; size_t v___x_1645_; 
lean_dec_ref_known(v___x_1642_, 1);
v___x_1643_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16_spec__20___closed__0));
v___x_1644_ = ((size_t)1ULL);
v___x_1645_ = lean_usize_add(v_i_1632_, v___x_1644_);
v_i_1632_ = v___x_1645_;
v_b_1633_ = v___x_1643_;
goto _start;
}
else
{
lean_object* v_a_1647_; lean_object* v___x_1649_; uint8_t v_isShared_1650_; uint8_t v_isSharedCheck_1658_; 
v_a_1647_ = lean_ctor_get(v___x_1642_, 0);
v_isSharedCheck_1658_ = !lean_is_exclusive(v___x_1642_);
if (v_isSharedCheck_1658_ == 0)
{
v___x_1649_ = v___x_1642_;
v_isShared_1650_ = v_isSharedCheck_1658_;
goto v_resetjp_1648_;
}
else
{
lean_inc(v_a_1647_);
lean_dec(v___x_1642_);
v___x_1649_ = lean_box(0);
v_isShared_1650_ = v_isSharedCheck_1658_;
goto v_resetjp_1648_;
}
v_resetjp_1648_:
{
lean_object* v___x_1651_; lean_object* v___x_1652_; lean_object* v___x_1653_; lean_object* v___x_1654_; lean_object* v___x_1656_; 
v___x_1651_ = lean_io_error_to_string(v_a_1647_);
v___x_1652_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1652_, 0, v___x_1651_);
v___x_1653_ = l_Lean_MessageData_ofFormat(v___x_1652_);
lean_inc(v_ref_1641_);
v___x_1654_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1654_, 0, v_ref_1641_);
lean_ctor_set(v___x_1654_, 1, v___x_1653_);
if (v_isShared_1650_ == 0)
{
lean_ctor_set(v___x_1649_, 0, v___x_1654_);
v___x_1656_ = v___x_1649_;
goto v_reusejp_1655_;
}
else
{
lean_object* v_reuseFailAlloc_1657_; 
v_reuseFailAlloc_1657_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1657_, 0, v___x_1654_);
v___x_1656_ = v_reuseFailAlloc_1657_;
goto v_reusejp_1655_;
}
v_reusejp_1655_:
{
return v___x_1656_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32_spec__45___redArg___boxed(lean_object* v_as_1659_, lean_object* v_sz_1660_, lean_object* v_i_1661_, lean_object* v_b_1662_, lean_object* v___y_1663_, lean_object* v___y_1664_){
_start:
{
size_t v_sz_boxed_1665_; size_t v_i_boxed_1666_; lean_object* v_res_1667_; 
v_sz_boxed_1665_ = lean_unbox_usize(v_sz_1660_);
lean_dec(v_sz_1660_);
v_i_boxed_1666_ = lean_unbox_usize(v_i_1661_);
lean_dec(v_i_1661_);
v_res_1667_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32_spec__45___redArg(v_as_1659_, v_sz_boxed_1665_, v_i_boxed_1666_, v_b_1662_, v___y_1663_);
lean_dec_ref(v___y_1663_);
lean_dec_ref(v_as_1659_);
return v_res_1667_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32(lean_object* v_as_1668_, size_t v_sz_1669_, size_t v_i_1670_, lean_object* v_b_1671_, lean_object* v___y_1672_, lean_object* v___y_1673_){
_start:
{
uint8_t v___x_1675_; 
v___x_1675_ = lean_usize_dec_lt(v_i_1670_, v_sz_1669_);
if (v___x_1675_ == 0)
{
lean_object* v___x_1676_; 
v___x_1676_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1676_, 0, v_b_1671_);
return v___x_1676_;
}
else
{
uint8_t v___x_1677_; lean_object* v_a_1678_; lean_object* v___x_1679_; lean_object* v_ref_1680_; lean_object* v___x_1681_; 
lean_dec_ref(v_b_1671_);
v___x_1677_ = 0;
v_a_1678_ = lean_array_uget_borrowed(v_as_1668_, v_i_1670_);
lean_inc(v_a_1678_);
v___x_1679_ = l_Lean_Message_toString(v_a_1678_, v___x_1677_);
v_ref_1680_ = lean_ctor_get(v___y_1672_, 2);
v___x_1681_ = l_IO_eprintln___at___00main_spec__8(v___x_1679_);
if (lean_ptr_tag(v___x_1681_) == 0)
{
lean_object* v___x_1682_; size_t v___x_1683_; size_t v___x_1684_; lean_object* v___x_1685_; 
lean_dec_ref_known(v___x_1681_, 1);
v___x_1682_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16_spec__20___closed__0));
v___x_1683_ = ((size_t)1ULL);
v___x_1684_ = lean_usize_add(v_i_1670_, v___x_1683_);
v___x_1685_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32_spec__45___redArg(v_as_1668_, v_sz_1669_, v___x_1684_, v___x_1682_, v___y_1672_);
return v___x_1685_;
}
else
{
lean_object* v_a_1686_; lean_object* v___x_1688_; uint8_t v_isShared_1689_; uint8_t v_isSharedCheck_1697_; 
v_a_1686_ = lean_ctor_get(v___x_1681_, 0);
v_isSharedCheck_1697_ = !lean_is_exclusive(v___x_1681_);
if (v_isSharedCheck_1697_ == 0)
{
v___x_1688_ = v___x_1681_;
v_isShared_1689_ = v_isSharedCheck_1697_;
goto v_resetjp_1687_;
}
else
{
lean_inc(v_a_1686_);
lean_dec(v___x_1681_);
v___x_1688_ = lean_box(0);
v_isShared_1689_ = v_isSharedCheck_1697_;
goto v_resetjp_1687_;
}
v_resetjp_1687_:
{
lean_object* v___x_1690_; lean_object* v___x_1691_; lean_object* v___x_1692_; lean_object* v___x_1693_; lean_object* v___x_1695_; 
v___x_1690_ = lean_io_error_to_string(v_a_1686_);
v___x_1691_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1691_, 0, v___x_1690_);
v___x_1692_ = l_Lean_MessageData_ofFormat(v___x_1691_);
lean_inc(v_ref_1680_);
v___x_1693_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1693_, 0, v_ref_1680_);
lean_ctor_set(v___x_1693_, 1, v___x_1692_);
if (v_isShared_1689_ == 0)
{
lean_ctor_set(v___x_1688_, 0, v___x_1693_);
v___x_1695_ = v___x_1688_;
goto v_reusejp_1694_;
}
else
{
lean_object* v_reuseFailAlloc_1696_; 
v_reuseFailAlloc_1696_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1696_, 0, v___x_1693_);
v___x_1695_ = v_reuseFailAlloc_1696_;
goto v_reusejp_1694_;
}
v_reusejp_1694_:
{
return v___x_1695_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32___boxed(lean_object* v_as_1698_, lean_object* v_sz_1699_, lean_object* v_i_1700_, lean_object* v_b_1701_, lean_object* v___y_1702_, lean_object* v___y_1703_, lean_object* v___y_1704_){
_start:
{
size_t v_sz_boxed_1705_; size_t v_i_boxed_1706_; lean_object* v_res_1707_; 
v_sz_boxed_1705_ = lean_unbox_usize(v_sz_1699_);
lean_dec(v_sz_1699_);
v_i_boxed_1706_ = lean_unbox_usize(v_i_1700_);
lean_dec(v_i_1700_);
v_res_1707_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32(v_as_1698_, v_sz_boxed_1705_, v_i_boxed_1706_, v_b_1701_, v___y_1702_, v___y_1703_);
lean_dec(v___y_1703_);
lean_dec_ref(v___y_1702_);
lean_dec_ref(v_as_1698_);
return v_res_1707_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__43_spec__57___redArg(lean_object* v_as_1708_, size_t v_sz_1709_, size_t v_i_1710_, lean_object* v_b_1711_, lean_object* v___y_1712_){
_start:
{
uint8_t v___x_1714_; 
v___x_1714_ = lean_usize_dec_lt(v_i_1710_, v_sz_1709_);
if (v___x_1714_ == 0)
{
lean_object* v___x_1715_; 
v___x_1715_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1715_, 0, v_b_1711_);
return v___x_1715_;
}
else
{
uint8_t v___x_1716_; lean_object* v_a_1717_; lean_object* v___x_1718_; lean_object* v_ref_1719_; lean_object* v___x_1720_; 
lean_dec_ref(v_b_1711_);
v___x_1716_ = 0;
v_a_1717_ = lean_array_uget_borrowed(v_as_1708_, v_i_1710_);
lean_inc(v_a_1717_);
v___x_1718_ = l_Lean_Message_toString(v_a_1717_, v___x_1716_);
v_ref_1719_ = lean_ctor_get(v___y_1712_, 2);
v___x_1720_ = l_IO_eprintln___at___00main_spec__8(v___x_1718_);
if (lean_ptr_tag(v___x_1720_) == 0)
{
lean_object* v___x_1721_; size_t v___x_1722_; size_t v___x_1723_; 
lean_dec_ref_known(v___x_1720_, 1);
v___x_1721_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18_spec__33___closed__0));
v___x_1722_ = ((size_t)1ULL);
v___x_1723_ = lean_usize_add(v_i_1710_, v___x_1722_);
v_i_1710_ = v___x_1723_;
v_b_1711_ = v___x_1721_;
goto _start;
}
else
{
lean_object* v_a_1725_; lean_object* v___x_1727_; uint8_t v_isShared_1728_; uint8_t v_isSharedCheck_1736_; 
v_a_1725_ = lean_ctor_get(v___x_1720_, 0);
v_isSharedCheck_1736_ = !lean_is_exclusive(v___x_1720_);
if (v_isSharedCheck_1736_ == 0)
{
v___x_1727_ = v___x_1720_;
v_isShared_1728_ = v_isSharedCheck_1736_;
goto v_resetjp_1726_;
}
else
{
lean_inc(v_a_1725_);
lean_dec(v___x_1720_);
v___x_1727_ = lean_box(0);
v_isShared_1728_ = v_isSharedCheck_1736_;
goto v_resetjp_1726_;
}
v_resetjp_1726_:
{
lean_object* v___x_1729_; lean_object* v___x_1730_; lean_object* v___x_1731_; lean_object* v___x_1732_; lean_object* v___x_1734_; 
v___x_1729_ = lean_io_error_to_string(v_a_1725_);
v___x_1730_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1730_, 0, v___x_1729_);
v___x_1731_ = l_Lean_MessageData_ofFormat(v___x_1730_);
lean_inc(v_ref_1719_);
v___x_1732_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1732_, 0, v_ref_1719_);
lean_ctor_set(v___x_1732_, 1, v___x_1731_);
if (v_isShared_1728_ == 0)
{
lean_ctor_set(v___x_1727_, 0, v___x_1732_);
v___x_1734_ = v___x_1727_;
goto v_reusejp_1733_;
}
else
{
lean_object* v_reuseFailAlloc_1735_; 
v_reuseFailAlloc_1735_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1735_, 0, v___x_1732_);
v___x_1734_ = v_reuseFailAlloc_1735_;
goto v_reusejp_1733_;
}
v_reusejp_1733_:
{
return v___x_1734_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__43_spec__57___redArg___boxed(lean_object* v_as_1737_, lean_object* v_sz_1738_, lean_object* v_i_1739_, lean_object* v_b_1740_, lean_object* v___y_1741_, lean_object* v___y_1742_){
_start:
{
size_t v_sz_boxed_1743_; size_t v_i_boxed_1744_; lean_object* v_res_1745_; 
v_sz_boxed_1743_ = lean_unbox_usize(v_sz_1738_);
lean_dec(v_sz_1738_);
v_i_boxed_1744_ = lean_unbox_usize(v_i_1739_);
lean_dec(v_i_1739_);
v_res_1745_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__43_spec__57___redArg(v_as_1737_, v_sz_boxed_1743_, v_i_boxed_1744_, v_b_1740_, v___y_1741_);
lean_dec_ref(v___y_1741_);
lean_dec_ref(v_as_1737_);
return v_res_1745_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__43(lean_object* v_as_1746_, size_t v_sz_1747_, size_t v_i_1748_, lean_object* v_b_1749_, lean_object* v___y_1750_, lean_object* v___y_1751_){
_start:
{
uint8_t v___x_1753_; 
v___x_1753_ = lean_usize_dec_lt(v_i_1748_, v_sz_1747_);
if (v___x_1753_ == 0)
{
lean_object* v___x_1754_; 
v___x_1754_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1754_, 0, v_b_1749_);
return v___x_1754_;
}
else
{
uint8_t v___x_1755_; lean_object* v_a_1756_; lean_object* v___x_1757_; lean_object* v_ref_1758_; lean_object* v___x_1759_; 
lean_dec_ref(v_b_1749_);
v___x_1755_ = 0;
v_a_1756_ = lean_array_uget_borrowed(v_as_1746_, v_i_1748_);
lean_inc(v_a_1756_);
v___x_1757_ = l_Lean_Message_toString(v_a_1756_, v___x_1755_);
v_ref_1758_ = lean_ctor_get(v___y_1750_, 2);
v___x_1759_ = l_IO_eprintln___at___00main_spec__8(v___x_1757_);
if (lean_ptr_tag(v___x_1759_) == 0)
{
lean_object* v___x_1760_; size_t v___x_1761_; size_t v___x_1762_; lean_object* v___x_1763_; 
lean_dec_ref_known(v___x_1759_, 1);
v___x_1760_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18_spec__33___closed__0));
v___x_1761_ = ((size_t)1ULL);
v___x_1762_ = lean_usize_add(v_i_1748_, v___x_1761_);
v___x_1763_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__43_spec__57___redArg(v_as_1746_, v_sz_1747_, v___x_1762_, v___x_1760_, v___y_1750_);
return v___x_1763_;
}
else
{
lean_object* v_a_1764_; lean_object* v___x_1766_; uint8_t v_isShared_1767_; uint8_t v_isSharedCheck_1775_; 
v_a_1764_ = lean_ctor_get(v___x_1759_, 0);
v_isSharedCheck_1775_ = !lean_is_exclusive(v___x_1759_);
if (v_isSharedCheck_1775_ == 0)
{
v___x_1766_ = v___x_1759_;
v_isShared_1767_ = v_isSharedCheck_1775_;
goto v_resetjp_1765_;
}
else
{
lean_inc(v_a_1764_);
lean_dec(v___x_1759_);
v___x_1766_ = lean_box(0);
v_isShared_1767_ = v_isSharedCheck_1775_;
goto v_resetjp_1765_;
}
v_resetjp_1765_:
{
lean_object* v___x_1768_; lean_object* v___x_1769_; lean_object* v___x_1770_; lean_object* v___x_1771_; lean_object* v___x_1773_; 
v___x_1768_ = lean_io_error_to_string(v_a_1764_);
v___x_1769_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1769_, 0, v___x_1768_);
v___x_1770_ = l_Lean_MessageData_ofFormat(v___x_1769_);
lean_inc(v_ref_1758_);
v___x_1771_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1771_, 0, v_ref_1758_);
lean_ctor_set(v___x_1771_, 1, v___x_1770_);
if (v_isShared_1767_ == 0)
{
lean_ctor_set(v___x_1766_, 0, v___x_1771_);
v___x_1773_ = v___x_1766_;
goto v_reusejp_1772_;
}
else
{
lean_object* v_reuseFailAlloc_1774_; 
v_reuseFailAlloc_1774_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1774_, 0, v___x_1771_);
v___x_1773_ = v_reuseFailAlloc_1774_;
goto v_reusejp_1772_;
}
v_reusejp_1772_:
{
return v___x_1773_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__43___boxed(lean_object* v_as_1776_, lean_object* v_sz_1777_, lean_object* v_i_1778_, lean_object* v_b_1779_, lean_object* v___y_1780_, lean_object* v___y_1781_, lean_object* v___y_1782_){
_start:
{
size_t v_sz_boxed_1783_; size_t v_i_boxed_1784_; lean_object* v_res_1785_; 
v_sz_boxed_1783_ = lean_unbox_usize(v_sz_1777_);
lean_dec(v_sz_1777_);
v_i_boxed_1784_ = lean_unbox_usize(v_i_1778_);
lean_dec(v_i_1778_);
v_res_1785_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__43(v_as_1776_, v_sz_boxed_1783_, v_i_boxed_1784_, v_b_1779_, v___y_1780_, v___y_1781_);
lean_dec(v___y_1781_);
lean_dec_ref(v___y_1780_);
lean_dec_ref(v_as_1776_);
return v_res_1785_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31(lean_object* v_init_1786_, lean_object* v_n_1787_, lean_object* v_b_1788_, lean_object* v___y_1789_, lean_object* v___y_1790_){
_start:
{
if (lean_ptr_tag(v_n_1787_) == 0)
{
lean_object* v_cs_1792_; lean_object* v___x_1793_; lean_object* v___x_1794_; size_t v_sz_1795_; size_t v___x_1796_; lean_object* v___x_1797_; 
v_cs_1792_ = lean_ctor_get(v_n_1787_, 0);
v___x_1793_ = lean_box(0);
v___x_1794_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1794_, 0, v___x_1793_);
lean_ctor_set(v___x_1794_, 1, v_b_1788_);
v_sz_1795_ = lean_array_size(v_cs_1792_);
v___x_1796_ = ((size_t)0ULL);
v___x_1797_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__42(v_init_1786_, v_cs_1792_, v_sz_1795_, v___x_1796_, v___x_1794_, v___y_1789_, v___y_1790_);
if (lean_ptr_tag(v___x_1797_) == 0)
{
lean_object* v_a_1798_; lean_object* v___x_1800_; uint8_t v_isShared_1801_; uint8_t v_isSharedCheck_1812_; 
v_a_1798_ = lean_ctor_get(v___x_1797_, 0);
v_isSharedCheck_1812_ = !lean_is_exclusive(v___x_1797_);
if (v_isSharedCheck_1812_ == 0)
{
v___x_1800_ = v___x_1797_;
v_isShared_1801_ = v_isSharedCheck_1812_;
goto v_resetjp_1799_;
}
else
{
lean_inc(v_a_1798_);
lean_dec(v___x_1797_);
v___x_1800_ = lean_box(0);
v_isShared_1801_ = v_isSharedCheck_1812_;
goto v_resetjp_1799_;
}
v_resetjp_1799_:
{
lean_object* v_fst_1802_; 
v_fst_1802_ = lean_ctor_get(v_a_1798_, 0);
if (!lean_is_scalar(v_fst_1802_))
{
lean_object* v_val_1808_; lean_object* v___x_1810_; 
lean_inc_ref(v_fst_1802_);
lean_dec(v_a_1798_);
v_val_1808_ = lean_ctor_get(v_fst_1802_, 0);
lean_inc(v_val_1808_);
lean_dec_ref_known(v_fst_1802_, 1);
if (v_isShared_1801_ == 0)
{
lean_ctor_set(v___x_1800_, 0, v_val_1808_);
v___x_1810_ = v___x_1800_;
goto v_reusejp_1809_;
}
else
{
lean_object* v_reuseFailAlloc_1811_; 
v_reuseFailAlloc_1811_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1811_, 0, v_val_1808_);
v___x_1810_ = v_reuseFailAlloc_1811_;
goto v_reusejp_1809_;
}
v_reusejp_1809_:
{
return v___x_1810_;
}
}
else
{
lean_object* v_snd_1803_; lean_object* v___x_1804_; lean_object* v___x_1806_; 
v_snd_1803_ = lean_ctor_get(v_a_1798_, 1);
lean_inc(v_snd_1803_);
lean_dec(v_a_1798_);
v___x_1804_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1804_, 0, v_snd_1803_);
if (v_isShared_1801_ == 0)
{
lean_ctor_set(v___x_1800_, 0, v___x_1804_);
v___x_1806_ = v___x_1800_;
goto v_reusejp_1805_;
}
else
{
lean_object* v_reuseFailAlloc_1807_; 
v_reuseFailAlloc_1807_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1807_, 0, v___x_1804_);
v___x_1806_ = v_reuseFailAlloc_1807_;
goto v_reusejp_1805_;
}
v_reusejp_1805_:
{
return v___x_1806_;
}
}
}
}
else
{
lean_object* v_a_1813_; lean_object* v___x_1815_; uint8_t v_isShared_1816_; uint8_t v_isSharedCheck_1820_; 
v_a_1813_ = lean_ctor_get(v___x_1797_, 0);
v_isSharedCheck_1820_ = !lean_is_exclusive(v___x_1797_);
if (v_isSharedCheck_1820_ == 0)
{
v___x_1815_ = v___x_1797_;
v_isShared_1816_ = v_isSharedCheck_1820_;
goto v_resetjp_1814_;
}
else
{
lean_inc(v_a_1813_);
lean_dec(v___x_1797_);
v___x_1815_ = lean_box(0);
v_isShared_1816_ = v_isSharedCheck_1820_;
goto v_resetjp_1814_;
}
v_resetjp_1814_:
{
lean_object* v___x_1818_; 
if (v_isShared_1816_ == 0)
{
v___x_1818_ = v___x_1815_;
goto v_reusejp_1817_;
}
else
{
lean_object* v_reuseFailAlloc_1819_; 
v_reuseFailAlloc_1819_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1819_, 0, v_a_1813_);
v___x_1818_ = v_reuseFailAlloc_1819_;
goto v_reusejp_1817_;
}
v_reusejp_1817_:
{
return v___x_1818_;
}
}
}
}
else
{
lean_object* v_vs_1821_; lean_object* v___x_1822_; lean_object* v___x_1823_; size_t v_sz_1824_; size_t v___x_1825_; lean_object* v___x_1826_; 
v_vs_1821_ = lean_ctor_get(v_n_1787_, 0);
v___x_1822_ = lean_box(0);
v___x_1823_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1823_, 0, v___x_1822_);
lean_ctor_set(v___x_1823_, 1, v_b_1788_);
v_sz_1824_ = lean_array_size(v_vs_1821_);
v___x_1825_ = ((size_t)0ULL);
v___x_1826_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__43(v_vs_1821_, v_sz_1824_, v___x_1825_, v___x_1823_, v___y_1789_, v___y_1790_);
if (lean_ptr_tag(v___x_1826_) == 0)
{
lean_object* v_a_1827_; lean_object* v___x_1829_; uint8_t v_isShared_1830_; uint8_t v_isSharedCheck_1841_; 
v_a_1827_ = lean_ctor_get(v___x_1826_, 0);
v_isSharedCheck_1841_ = !lean_is_exclusive(v___x_1826_);
if (v_isSharedCheck_1841_ == 0)
{
v___x_1829_ = v___x_1826_;
v_isShared_1830_ = v_isSharedCheck_1841_;
goto v_resetjp_1828_;
}
else
{
lean_inc(v_a_1827_);
lean_dec(v___x_1826_);
v___x_1829_ = lean_box(0);
v_isShared_1830_ = v_isSharedCheck_1841_;
goto v_resetjp_1828_;
}
v_resetjp_1828_:
{
lean_object* v_fst_1831_; 
v_fst_1831_ = lean_ctor_get(v_a_1827_, 0);
if (!lean_is_scalar(v_fst_1831_))
{
lean_object* v_val_1837_; lean_object* v___x_1839_; 
lean_inc_ref(v_fst_1831_);
lean_dec(v_a_1827_);
v_val_1837_ = lean_ctor_get(v_fst_1831_, 0);
lean_inc(v_val_1837_);
lean_dec_ref_known(v_fst_1831_, 1);
if (v_isShared_1830_ == 0)
{
lean_ctor_set(v___x_1829_, 0, v_val_1837_);
v___x_1839_ = v___x_1829_;
goto v_reusejp_1838_;
}
else
{
lean_object* v_reuseFailAlloc_1840_; 
v_reuseFailAlloc_1840_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1840_, 0, v_val_1837_);
v___x_1839_ = v_reuseFailAlloc_1840_;
goto v_reusejp_1838_;
}
v_reusejp_1838_:
{
return v___x_1839_;
}
}
else
{
lean_object* v_snd_1832_; lean_object* v___x_1833_; lean_object* v___x_1835_; 
v_snd_1832_ = lean_ctor_get(v_a_1827_, 1);
lean_inc(v_snd_1832_);
lean_dec(v_a_1827_);
v___x_1833_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1833_, 0, v_snd_1832_);
if (v_isShared_1830_ == 0)
{
lean_ctor_set(v___x_1829_, 0, v___x_1833_);
v___x_1835_ = v___x_1829_;
goto v_reusejp_1834_;
}
else
{
lean_object* v_reuseFailAlloc_1836_; 
v_reuseFailAlloc_1836_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1836_, 0, v___x_1833_);
v___x_1835_ = v_reuseFailAlloc_1836_;
goto v_reusejp_1834_;
}
v_reusejp_1834_:
{
return v___x_1835_;
}
}
}
}
else
{
lean_object* v_a_1842_; lean_object* v___x_1844_; uint8_t v_isShared_1845_; uint8_t v_isSharedCheck_1849_; 
v_a_1842_ = lean_ctor_get(v___x_1826_, 0);
v_isSharedCheck_1849_ = !lean_is_exclusive(v___x_1826_);
if (v_isSharedCheck_1849_ == 0)
{
v___x_1844_ = v___x_1826_;
v_isShared_1845_ = v_isSharedCheck_1849_;
goto v_resetjp_1843_;
}
else
{
lean_inc(v_a_1842_);
lean_dec(v___x_1826_);
v___x_1844_ = lean_box(0);
v_isShared_1845_ = v_isSharedCheck_1849_;
goto v_resetjp_1843_;
}
v_resetjp_1843_:
{
lean_object* v___x_1847_; 
if (v_isShared_1845_ == 0)
{
v___x_1847_ = v___x_1844_;
goto v_reusejp_1846_;
}
else
{
lean_object* v_reuseFailAlloc_1848_; 
v_reuseFailAlloc_1848_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1848_, 0, v_a_1842_);
v___x_1847_ = v_reuseFailAlloc_1848_;
goto v_reusejp_1846_;
}
v_reusejp_1846_:
{
return v___x_1847_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__42(lean_object* v_init_1850_, lean_object* v_as_1851_, size_t v_sz_1852_, size_t v_i_1853_, lean_object* v_b_1854_, lean_object* v___y_1855_, lean_object* v___y_1856_){
_start:
{
uint8_t v___x_1858_; 
v___x_1858_ = lean_usize_dec_lt(v_i_1853_, v_sz_1852_);
if (v___x_1858_ == 0)
{
lean_object* v___x_1859_; 
v___x_1859_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1859_, 0, v_b_1854_);
return v___x_1859_;
}
else
{
lean_object* v_snd_1860_; lean_object* v___x_1862_; uint8_t v_isShared_1863_; uint8_t v_isSharedCheck_1894_; 
v_snd_1860_ = lean_ctor_get(v_b_1854_, 1);
v_isSharedCheck_1894_ = !lean_is_exclusive(v_b_1854_);
if (v_isSharedCheck_1894_ == 0)
{
lean_object* v_unused_1895_; 
v_unused_1895_ = lean_ctor_get(v_b_1854_, 0);
lean_dec(v_unused_1895_);
v___x_1862_ = v_b_1854_;
v_isShared_1863_ = v_isSharedCheck_1894_;
goto v_resetjp_1861_;
}
else
{
lean_inc(v_snd_1860_);
lean_dec(v_b_1854_);
v___x_1862_ = lean_box(0);
v_isShared_1863_ = v_isSharedCheck_1894_;
goto v_resetjp_1861_;
}
v_resetjp_1861_:
{
lean_object* v___x_1864_; lean_object* v_a_1865_; lean_object* v___x_1866_; 
v___x_1864_ = lean_box(0);
v_a_1865_ = lean_array_uget_borrowed(v_as_1851_, v_i_1853_);
lean_inc(v_snd_1860_);
v___x_1866_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31(v_init_1850_, v_a_1865_, v_snd_1860_, v___y_1855_, v___y_1856_);
if (lean_ptr_tag(v___x_1866_) == 0)
{
lean_object* v_a_1867_; lean_object* v___x_1869_; uint8_t v_isShared_1870_; uint8_t v_isSharedCheck_1885_; 
v_a_1867_ = lean_ctor_get(v___x_1866_, 0);
v_isSharedCheck_1885_ = !lean_is_exclusive(v___x_1866_);
if (v_isSharedCheck_1885_ == 0)
{
v___x_1869_ = v___x_1866_;
v_isShared_1870_ = v_isSharedCheck_1885_;
goto v_resetjp_1868_;
}
else
{
lean_inc(v_a_1867_);
lean_dec(v___x_1866_);
v___x_1869_ = lean_box(0);
v_isShared_1870_ = v_isSharedCheck_1885_;
goto v_resetjp_1868_;
}
v_resetjp_1868_:
{
if (lean_obj_tag(v_a_1867_) == 0)
{
lean_object* v___x_1871_; lean_object* v___x_1873_; 
v___x_1871_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1871_, 0, v_a_1867_);
if (v_isShared_1863_ == 0)
{
lean_ctor_set(v___x_1862_, 0, v___x_1871_);
v___x_1873_ = v___x_1862_;
goto v_reusejp_1872_;
}
else
{
lean_object* v_reuseFailAlloc_1877_; 
v_reuseFailAlloc_1877_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1877_, 0, v___x_1871_);
lean_ctor_set(v_reuseFailAlloc_1877_, 1, v_snd_1860_);
v___x_1873_ = v_reuseFailAlloc_1877_;
goto v_reusejp_1872_;
}
v_reusejp_1872_:
{
lean_object* v___x_1875_; 
if (v_isShared_1870_ == 0)
{
lean_ctor_set(v___x_1869_, 0, v___x_1873_);
v___x_1875_ = v___x_1869_;
goto v_reusejp_1874_;
}
else
{
lean_object* v_reuseFailAlloc_1876_; 
v_reuseFailAlloc_1876_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1876_, 0, v___x_1873_);
v___x_1875_ = v_reuseFailAlloc_1876_;
goto v_reusejp_1874_;
}
v_reusejp_1874_:
{
return v___x_1875_;
}
}
}
else
{
lean_object* v_a_1878_; lean_object* v___x_1880_; 
lean_del_object(v___x_1869_);
lean_dec(v_snd_1860_);
v_a_1878_ = lean_ctor_get(v_a_1867_, 0);
lean_inc(v_a_1878_);
lean_dec_ref_known(v_a_1867_, 1);
if (v_isShared_1863_ == 0)
{
lean_ctor_set(v___x_1862_, 1, v_a_1878_);
lean_ctor_set(v___x_1862_, 0, v___x_1864_);
v___x_1880_ = v___x_1862_;
goto v_reusejp_1879_;
}
else
{
lean_object* v_reuseFailAlloc_1884_; 
v_reuseFailAlloc_1884_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1884_, 0, v___x_1864_);
lean_ctor_set(v_reuseFailAlloc_1884_, 1, v_a_1878_);
v___x_1880_ = v_reuseFailAlloc_1884_;
goto v_reusejp_1879_;
}
v_reusejp_1879_:
{
size_t v___x_1881_; size_t v___x_1882_; 
v___x_1881_ = ((size_t)1ULL);
v___x_1882_ = lean_usize_add(v_i_1853_, v___x_1881_);
v_i_1853_ = v___x_1882_;
v_b_1854_ = v___x_1880_;
goto _start;
}
}
}
}
else
{
lean_object* v_a_1886_; lean_object* v___x_1888_; uint8_t v_isShared_1889_; uint8_t v_isSharedCheck_1893_; 
lean_del_object(v___x_1862_);
lean_dec(v_snd_1860_);
v_a_1886_ = lean_ctor_get(v___x_1866_, 0);
v_isSharedCheck_1893_ = !lean_is_exclusive(v___x_1866_);
if (v_isSharedCheck_1893_ == 0)
{
v___x_1888_ = v___x_1866_;
v_isShared_1889_ = v_isSharedCheck_1893_;
goto v_resetjp_1887_;
}
else
{
lean_inc(v_a_1886_);
lean_dec(v___x_1866_);
v___x_1888_ = lean_box(0);
v_isShared_1889_ = v_isSharedCheck_1893_;
goto v_resetjp_1887_;
}
v_resetjp_1887_:
{
lean_object* v___x_1891_; 
if (v_isShared_1889_ == 0)
{
v___x_1891_ = v___x_1888_;
goto v_reusejp_1890_;
}
else
{
lean_object* v_reuseFailAlloc_1892_; 
v_reuseFailAlloc_1892_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1892_, 0, v_a_1886_);
v___x_1891_ = v_reuseFailAlloc_1892_;
goto v_reusejp_1890_;
}
v_reusejp_1890_:
{
return v___x_1891_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__42___boxed(lean_object* v_init_1896_, lean_object* v_as_1897_, lean_object* v_sz_1898_, lean_object* v_i_1899_, lean_object* v_b_1900_, lean_object* v___y_1901_, lean_object* v___y_1902_, lean_object* v___y_1903_){
_start:
{
size_t v_sz_boxed_1904_; size_t v_i_boxed_1905_; lean_object* v_res_1906_; 
v_sz_boxed_1904_ = lean_unbox_usize(v_sz_1898_);
lean_dec(v_sz_1898_);
v_i_boxed_1905_ = lean_unbox_usize(v_i_1899_);
lean_dec(v_i_1899_);
v_res_1906_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__42(v_init_1896_, v_as_1897_, v_sz_boxed_1904_, v_i_boxed_1905_, v_b_1900_, v___y_1901_, v___y_1902_);
lean_dec(v___y_1902_);
lean_dec_ref(v___y_1901_);
lean_dec_ref(v_as_1897_);
return v_res_1906_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31___boxed(lean_object* v_init_1907_, lean_object* v_n_1908_, lean_object* v_b_1909_, lean_object* v___y_1910_, lean_object* v___y_1911_, lean_object* v___y_1912_){
_start:
{
lean_object* v_res_1913_; 
v_res_1913_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31(v_init_1907_, v_n_1908_, v_b_1909_, v___y_1910_, v___y_1911_);
lean_dec(v___y_1911_);
lean_dec_ref(v___y_1910_);
lean_dec_ref(v_n_1908_);
return v_res_1913_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00main_spec__13(lean_object* v_t_1914_, lean_object* v_init_1915_, lean_object* v___y_1916_, lean_object* v___y_1917_){
_start:
{
lean_object* v_root_1919_; lean_object* v_tail_1920_; lean_object* v___x_1921_; 
v_root_1919_ = lean_ctor_get(v_t_1914_, 0);
v_tail_1920_ = lean_ctor_get(v_t_1914_, 1);
v___x_1921_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31(v_init_1915_, v_root_1919_, v_init_1915_, v___y_1916_, v___y_1917_);
if (lean_ptr_tag(v___x_1921_) == 0)
{
lean_object* v_a_1922_; lean_object* v___x_1924_; uint8_t v_isShared_1925_; uint8_t v_isSharedCheck_1958_; 
v_a_1922_ = lean_ctor_get(v___x_1921_, 0);
v_isSharedCheck_1958_ = !lean_is_exclusive(v___x_1921_);
if (v_isSharedCheck_1958_ == 0)
{
v___x_1924_ = v___x_1921_;
v_isShared_1925_ = v_isSharedCheck_1958_;
goto v_resetjp_1923_;
}
else
{
lean_inc(v_a_1922_);
lean_dec(v___x_1921_);
v___x_1924_ = lean_box(0);
v_isShared_1925_ = v_isSharedCheck_1958_;
goto v_resetjp_1923_;
}
v_resetjp_1923_:
{
if (lean_obj_tag(v_a_1922_) == 0)
{
lean_object* v_a_1926_; lean_object* v___x_1928_; 
v_a_1926_ = lean_ctor_get(v_a_1922_, 0);
lean_inc(v_a_1926_);
lean_dec_ref_known(v_a_1922_, 1);
if (v_isShared_1925_ == 0)
{
lean_ctor_set(v___x_1924_, 0, v_a_1926_);
v___x_1928_ = v___x_1924_;
goto v_reusejp_1927_;
}
else
{
lean_object* v_reuseFailAlloc_1929_; 
v_reuseFailAlloc_1929_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1929_, 0, v_a_1926_);
v___x_1928_ = v_reuseFailAlloc_1929_;
goto v_reusejp_1927_;
}
v_reusejp_1927_:
{
return v___x_1928_;
}
}
else
{
lean_object* v_a_1930_; lean_object* v___x_1931_; lean_object* v___x_1932_; size_t v_sz_1933_; size_t v___x_1934_; lean_object* v___x_1935_; 
lean_del_object(v___x_1924_);
v_a_1930_ = lean_ctor_get(v_a_1922_, 0);
lean_inc(v_a_1930_);
lean_dec_ref_known(v_a_1922_, 1);
v___x_1931_ = lean_box(0);
v___x_1932_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1932_, 0, v___x_1931_);
lean_ctor_set(v___x_1932_, 1, v_a_1930_);
v_sz_1933_ = lean_array_size(v_tail_1920_);
v___x_1934_ = ((size_t)0ULL);
v___x_1935_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32(v_tail_1920_, v_sz_1933_, v___x_1934_, v___x_1932_, v___y_1916_, v___y_1917_);
if (lean_ptr_tag(v___x_1935_) == 0)
{
lean_object* v_a_1936_; lean_object* v___x_1938_; uint8_t v_isShared_1939_; uint8_t v_isSharedCheck_1949_; 
v_a_1936_ = lean_ctor_get(v___x_1935_, 0);
v_isSharedCheck_1949_ = !lean_is_exclusive(v___x_1935_);
if (v_isSharedCheck_1949_ == 0)
{
v___x_1938_ = v___x_1935_;
v_isShared_1939_ = v_isSharedCheck_1949_;
goto v_resetjp_1937_;
}
else
{
lean_inc(v_a_1936_);
lean_dec(v___x_1935_);
v___x_1938_ = lean_box(0);
v_isShared_1939_ = v_isSharedCheck_1949_;
goto v_resetjp_1937_;
}
v_resetjp_1937_:
{
lean_object* v_fst_1940_; 
v_fst_1940_ = lean_ctor_get(v_a_1936_, 0);
if (!lean_is_scalar(v_fst_1940_))
{
lean_object* v_val_1945_; lean_object* v___x_1947_; 
lean_inc_ref(v_fst_1940_);
lean_dec(v_a_1936_);
v_val_1945_ = lean_ctor_get(v_fst_1940_, 0);
lean_inc(v_val_1945_);
lean_dec_ref_known(v_fst_1940_, 1);
if (v_isShared_1939_ == 0)
{
lean_ctor_set(v___x_1938_, 0, v_val_1945_);
v___x_1947_ = v___x_1938_;
goto v_reusejp_1946_;
}
else
{
lean_object* v_reuseFailAlloc_1948_; 
v_reuseFailAlloc_1948_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1948_, 0, v_val_1945_);
v___x_1947_ = v_reuseFailAlloc_1948_;
goto v_reusejp_1946_;
}
v_reusejp_1946_:
{
return v___x_1947_;
}
}
else
{
lean_object* v_snd_1941_; lean_object* v___x_1943_; 
v_snd_1941_ = lean_ctor_get(v_a_1936_, 1);
lean_inc(v_snd_1941_);
lean_dec(v_a_1936_);
if (v_isShared_1939_ == 0)
{
lean_ctor_set(v___x_1938_, 0, v_snd_1941_);
v___x_1943_ = v___x_1938_;
goto v_reusejp_1942_;
}
else
{
lean_object* v_reuseFailAlloc_1944_; 
v_reuseFailAlloc_1944_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1944_, 0, v_snd_1941_);
v___x_1943_ = v_reuseFailAlloc_1944_;
goto v_reusejp_1942_;
}
v_reusejp_1942_:
{
return v___x_1943_;
}
}
}
}
else
{
lean_object* v_a_1950_; lean_object* v___x_1952_; uint8_t v_isShared_1953_; uint8_t v_isSharedCheck_1957_; 
v_a_1950_ = lean_ctor_get(v___x_1935_, 0);
v_isSharedCheck_1957_ = !lean_is_exclusive(v___x_1935_);
if (v_isSharedCheck_1957_ == 0)
{
v___x_1952_ = v___x_1935_;
v_isShared_1953_ = v_isSharedCheck_1957_;
goto v_resetjp_1951_;
}
else
{
lean_inc(v_a_1950_);
lean_dec(v___x_1935_);
v___x_1952_ = lean_box(0);
v_isShared_1953_ = v_isSharedCheck_1957_;
goto v_resetjp_1951_;
}
v_resetjp_1951_:
{
lean_object* v___x_1955_; 
if (v_isShared_1953_ == 0)
{
v___x_1955_ = v___x_1952_;
goto v_reusejp_1954_;
}
else
{
lean_object* v_reuseFailAlloc_1956_; 
v_reuseFailAlloc_1956_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1956_, 0, v_a_1950_);
v___x_1955_ = v_reuseFailAlloc_1956_;
goto v_reusejp_1954_;
}
v_reusejp_1954_:
{
return v___x_1955_;
}
}
}
}
}
}
else
{
lean_object* v_a_1959_; lean_object* v___x_1961_; uint8_t v_isShared_1962_; uint8_t v_isSharedCheck_1966_; 
v_a_1959_ = lean_ctor_get(v___x_1921_, 0);
v_isSharedCheck_1966_ = !lean_is_exclusive(v___x_1921_);
if (v_isSharedCheck_1966_ == 0)
{
v___x_1961_ = v___x_1921_;
v_isShared_1962_ = v_isSharedCheck_1966_;
goto v_resetjp_1960_;
}
else
{
lean_inc(v_a_1959_);
lean_dec(v___x_1921_);
v___x_1961_ = lean_box(0);
v_isShared_1962_ = v_isSharedCheck_1966_;
goto v_resetjp_1960_;
}
v_resetjp_1960_:
{
lean_object* v___x_1964_; 
if (v_isShared_1962_ == 0)
{
v___x_1964_ = v___x_1961_;
goto v_reusejp_1963_;
}
else
{
lean_object* v_reuseFailAlloc_1965_; 
v_reuseFailAlloc_1965_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1965_, 0, v_a_1959_);
v___x_1964_ = v_reuseFailAlloc_1965_;
goto v_reusejp_1963_;
}
v_reusejp_1963_:
{
return v___x_1964_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00main_spec__13___boxed(lean_object* v_t_1967_, lean_object* v_init_1968_, lean_object* v___y_1969_, lean_object* v___y_1970_, lean_object* v___y_1971_){
_start:
{
lean_object* v_res_1972_; 
v_res_1972_ = l_Lean_PersistentArray_forIn___at___00main_spec__13(v_t_1967_, v_init_1968_, v___y_1969_, v___y_1970_);
lean_dec(v___y_1970_);
lean_dec_ref(v___y_1969_);
lean_dec_ref(v_t_1967_);
return v_res_1972_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__25___lam__0(uint8_t v_suppressElabErrors_1973_, uint8_t v___x_1974_, lean_object* v___x_1975_, lean_object* v_x_1976_){
_start:
{
if (lean_obj_tag(v_x_1976_) == 1)
{
lean_object* v_pre_1977_; 
v_pre_1977_ = lean_ctor_get(v_x_1976_, 0);
switch(lean_obj_tag(v_pre_1977_))
{
case 1:
{
lean_object* v_pre_1978_; 
v_pre_1978_ = lean_ctor_get(v_pre_1977_, 0);
switch(lean_obj_tag(v_pre_1978_))
{
case 0:
{
lean_object* v_str_1979_; lean_object* v_str_1980_; lean_object* v___x_1981_; uint8_t v___x_1982_; 
v_str_1979_ = lean_ctor_get(v_x_1976_, 1);
v_str_1980_ = lean_ctor_get(v_pre_1977_, 1);
v___x_1981_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__0));
v___x_1982_ = lean_string_dec_eq(v_str_1980_, v___x_1981_);
if (v___x_1982_ == 0)
{
lean_object* v___x_1983_; uint8_t v___x_1984_; 
v___x_1983_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__1));
v___x_1984_ = lean_string_dec_eq(v_str_1980_, v___x_1983_);
if (v___x_1984_ == 0)
{
return v___x_1984_;
}
else
{
lean_object* v___x_1985_; uint8_t v___x_1986_; 
v___x_1985_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__2));
v___x_1986_ = lean_string_dec_eq(v_str_1979_, v___x_1985_);
if (v___x_1986_ == 0)
{
return v___x_1986_;
}
else
{
return v_suppressElabErrors_1973_;
}
}
}
else
{
lean_object* v___x_1987_; uint8_t v___x_1988_; 
v___x_1987_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__3));
v___x_1988_ = lean_string_dec_eq(v_str_1979_, v___x_1987_);
if (v___x_1988_ == 0)
{
return v___x_1988_;
}
else
{
return v_suppressElabErrors_1973_;
}
}
}
case 1:
{
lean_object* v_pre_1989_; 
v_pre_1989_ = lean_ctor_get(v_pre_1978_, 0);
if (lean_obj_tag(v_pre_1989_) == 0)
{
lean_object* v_str_1990_; lean_object* v_str_1991_; lean_object* v_str_1992_; lean_object* v___x_1993_; uint8_t v___x_1994_; 
v_str_1990_ = lean_ctor_get(v_x_1976_, 1);
v_str_1991_ = lean_ctor_get(v_pre_1977_, 1);
v_str_1992_ = lean_ctor_get(v_pre_1978_, 1);
v___x_1993_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__4));
v___x_1994_ = lean_string_dec_eq(v_str_1992_, v___x_1993_);
if (v___x_1994_ == 0)
{
return v___x_1994_;
}
else
{
lean_object* v___x_1995_; uint8_t v___x_1996_; 
v___x_1995_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__5));
v___x_1996_ = lean_string_dec_eq(v_str_1991_, v___x_1995_);
if (v___x_1996_ == 0)
{
return v___x_1996_;
}
else
{
lean_object* v___x_1997_; uint8_t v___x_1998_; 
v___x_1997_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__6));
v___x_1998_ = lean_string_dec_eq(v_str_1990_, v___x_1997_);
if (v___x_1998_ == 0)
{
return v___x_1998_;
}
else
{
return v_suppressElabErrors_1973_;
}
}
}
}
else
{
return v___x_1974_;
}
}
default: 
{
return v___x_1974_;
}
}
}
case 0:
{
lean_object* v_str_1999_; uint8_t v___x_2000_; 
v_str_1999_ = lean_ctor_get(v_x_1976_, 1);
v___x_2000_ = lean_string_dec_eq(v_str_1999_, v___x_1975_);
if (v___x_2000_ == 0)
{
return v___x_2000_;
}
else
{
return v_suppressElabErrors_1973_;
}
}
default: 
{
return v___x_1974_;
}
}
}
else
{
return v___x_1974_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__25___lam__0___boxed(lean_object* v_suppressElabErrors_2001_, lean_object* v___x_2002_, lean_object* v___x_2003_, lean_object* v_x_2004_){
_start:
{
uint8_t v_suppressElabErrors_boxed_2005_; uint8_t v___x_36505__boxed_2006_; uint8_t v_res_2007_; lean_object* v_r_2008_; 
v_suppressElabErrors_boxed_2005_ = lean_unbox(v_suppressElabErrors_2001_);
v___x_36505__boxed_2006_ = lean_unbox(v___x_2002_);
v_res_2007_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__25___lam__0(v_suppressElabErrors_boxed_2005_, v___x_36505__boxed_2006_, v___x_2003_, v_x_2004_);
lean_dec(v_x_2004_);
lean_dec_ref(v___x_2003_);
v_r_2008_ = lean_box(v_res_2007_);
return v_r_2008_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__25(uint8_t v___x_2009_, lean_object* v_as_2010_, size_t v_sz_2011_, size_t v_i_2012_, lean_object* v_b_2013_, lean_object* v___y_2014_, lean_object* v___y_2015_){
_start:
{
lean_object* v_a_2018_; uint8_t v___x_2022_; 
v___x_2022_ = lean_usize_dec_lt(v_i_2012_, v_sz_2011_);
if (v___x_2022_ == 0)
{
lean_object* v___x_2023_; 
v___x_2023_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2023_, 0, v_b_2013_);
return v___x_2023_;
}
else
{
lean_object* v_a_2024_; lean_object* v_fst_2025_; lean_object* v_snd_2026_; lean_object* v___x_2028_; uint8_t v_isShared_2029_; uint8_t v_isSharedCheck_2105_; 
v_a_2024_ = lean_array_uget(v_as_2010_, v_i_2012_);
v_fst_2025_ = lean_ctor_get(v_a_2024_, 0);
v_snd_2026_ = lean_ctor_get(v_a_2024_, 1);
v_isSharedCheck_2105_ = !lean_is_exclusive(v_a_2024_);
if (v_isSharedCheck_2105_ == 0)
{
v___x_2028_ = v_a_2024_;
v_isShared_2029_ = v_isSharedCheck_2105_;
goto v_resetjp_2027_;
}
else
{
lean_inc(v_snd_2026_);
lean_inc(v_fst_2025_);
lean_dec(v_a_2024_);
v___x_2028_ = lean_box(0);
v_isShared_2029_ = v_isSharedCheck_2105_;
goto v_resetjp_2027_;
}
v_resetjp_2027_:
{
lean_object* v_fst_2030_; lean_object* v_snd_2031_; lean_object* v___x_2033_; uint8_t v_isShared_2034_; uint8_t v_isSharedCheck_2104_; 
v_fst_2030_ = lean_ctor_get(v_fst_2025_, 0);
v_snd_2031_ = lean_ctor_get(v_fst_2025_, 1);
v_isSharedCheck_2104_ = !lean_is_exclusive(v_fst_2025_);
if (v_isSharedCheck_2104_ == 0)
{
v___x_2033_ = v_fst_2025_;
v_isShared_2034_ = v_isSharedCheck_2104_;
goto v_resetjp_2032_;
}
else
{
lean_inc(v_snd_2031_);
lean_inc(v_fst_2030_);
lean_dec(v_fst_2025_);
v___x_2033_ = lean_box(0);
v_isShared_2034_ = v_isSharedCheck_2104_;
goto v_resetjp_2032_;
}
v_resetjp_2032_:
{
lean_object* v___x_2035_; lean_object* v___x_2036_; double v___x_2037_; lean_object* v___x_2038_; lean_object* v___x_2039_; lean_object* v_toCold_2040_; uint8_t v_suppressElabErrors_2041_; lean_object* v_fileName_2042_; lean_object* v_fileMap_2043_; lean_object* v___x_2044_; lean_object* v___x_2045_; lean_object* v___x_2046_; lean_object* v___x_2047_; lean_object* v___x_2048_; lean_object* v___x_2050_; 
v___x_2035_ = lean_box(0);
v___x_2036_ = lean_box(0);
v___x_2037_ = lean_float_of_bits(0ULL);
v___x_2038_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___closed__0));
v___x_2039_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_2039_, 0, v___x_2035_);
lean_ctor_set(v___x_2039_, 1, v___x_2036_);
lean_ctor_set(v___x_2039_, 2, v___x_2038_);
lean_ctor_set_float(v___x_2039_, sizeof(void*)*3, v___x_2037_);
lean_ctor_set_float(v___x_2039_, sizeof(void*)*3 + 8, v___x_2037_);
lean_ctor_set_uint8(v___x_2039_, sizeof(void*)*3 + 16, v___x_2022_);
v_toCold_2040_ = lean_ctor_get(v___y_2014_, 0);
v_suppressElabErrors_2041_ = lean_ctor_get_uint8(v___y_2014_, sizeof(void*)*3 + 2);
v_fileName_2042_ = lean_ctor_get(v_toCold_2040_, 0);
v_fileMap_2043_ = lean_ctor_get(v_toCold_2040_, 1);
v___x_2044_ = lean_box(0);
v___x_2045_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__3_spec__4___closed__0));
v___x_2046_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__3_spec__4___closed__1));
v___x_2047_ = l_Lean_MessageData_nil;
v___x_2048_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_2048_, 0, v___x_2039_);
lean_ctor_set(v___x_2048_, 1, v___x_2047_);
lean_ctor_set(v___x_2048_, 2, v_snd_2026_);
if (v_isShared_2034_ == 0)
{
lean_ctor_set_tag(v___x_2033_, 8);
lean_ctor_set(v___x_2033_, 1, v___x_2048_);
lean_ctor_set(v___x_2033_, 0, v___x_2046_);
v___x_2050_ = v___x_2033_;
goto v_reusejp_2049_;
}
else
{
lean_object* v_reuseFailAlloc_2103_; 
v_reuseFailAlloc_2103_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2103_, 0, v___x_2046_);
lean_ctor_set(v_reuseFailAlloc_2103_, 1, v___x_2048_);
v___x_2050_ = v_reuseFailAlloc_2103_;
goto v_reusejp_2049_;
}
v_reusejp_2049_:
{
uint8_t v___x_2051_; lean_object* v___x_2052_; lean_object* v___y_2054_; lean_object* v___y_2055_; 
v___x_2051_ = 0;
lean_inc_ref(v_fileMap_2043_);
lean_inc_ref(v_fileName_2042_);
v___x_2052_ = l_Lean_Elab_mkMessageCore(v_fileName_2042_, v_fileMap_2043_, v___x_2050_, v___x_2051_, v_fst_2030_, v_snd_2031_);
lean_dec(v_snd_2031_);
lean_dec(v_fst_2030_);
if (v_suppressElabErrors_2041_ == 0)
{
v___y_2054_ = v___y_2014_;
v___y_2055_ = v___y_2015_;
goto v___jp_2053_;
}
else
{
lean_object* v_data_2098_; lean_object* v___x_2099_; lean_object* v___x_2100_; lean_object* v___f_2101_; uint8_t v___x_2102_; 
v_data_2098_ = lean_ctor_get(v___x_2052_, 4);
v___x_2099_ = lean_box(v_suppressElabErrors_2041_);
v___x_2100_ = lean_box(v___x_2009_);
v___f_2101_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__25___lam__0___boxed), 4, 3);
lean_closure_set(v___f_2101_, 0, v___x_2099_);
lean_closure_set(v___f_2101_, 1, v___x_2100_);
lean_closure_set(v___f_2101_, 2, v___x_2045_);
lean_inc(v_data_2098_);
v___x_2102_ = l_Lean_MessageData_hasTag(v___f_2101_, v_data_2098_);
if (v___x_2102_ == 0)
{
lean_dec_ref(v___x_2052_);
lean_del_object(v___x_2028_);
v_a_2018_ = v___x_2044_;
goto v___jp_2017_;
}
else
{
v___y_2054_ = v___y_2014_;
v___y_2055_ = v___y_2015_;
goto v___jp_2053_;
}
}
v___jp_2053_:
{
lean_object* v_toCold_2056_; lean_object* v_fileName_2057_; lean_object* v_pos_2058_; lean_object* v_endPos_2059_; uint8_t v_keepFullRange_2060_; uint8_t v_severity_2061_; uint8_t v_isSilent_2062_; lean_object* v_caption_2063_; lean_object* v_data_2064_; lean_object* v___x_2066_; uint8_t v_isShared_2067_; uint8_t v_isSharedCheck_2097_; 
v_toCold_2056_ = lean_ctor_get(v___y_2054_, 0);
v_fileName_2057_ = lean_ctor_get(v___x_2052_, 0);
v_pos_2058_ = lean_ctor_get(v___x_2052_, 1);
v_endPos_2059_ = lean_ctor_get(v___x_2052_, 2);
v_keepFullRange_2060_ = lean_ctor_get_uint8(v___x_2052_, sizeof(void*)*5);
v_severity_2061_ = lean_ctor_get_uint8(v___x_2052_, sizeof(void*)*5 + 1);
v_isSilent_2062_ = lean_ctor_get_uint8(v___x_2052_, sizeof(void*)*5 + 2);
v_caption_2063_ = lean_ctor_get(v___x_2052_, 3);
v_data_2064_ = lean_ctor_get(v___x_2052_, 4);
v_isSharedCheck_2097_ = !lean_is_exclusive(v___x_2052_);
if (v_isSharedCheck_2097_ == 0)
{
v___x_2066_ = v___x_2052_;
v_isShared_2067_ = v_isSharedCheck_2097_;
goto v_resetjp_2065_;
}
else
{
lean_inc(v_data_2064_);
lean_inc(v_caption_2063_);
lean_inc(v_endPos_2059_);
lean_inc(v_pos_2058_);
lean_inc(v_fileName_2057_);
lean_dec(v___x_2052_);
v___x_2066_ = lean_box(0);
v_isShared_2067_ = v_isSharedCheck_2097_;
goto v_resetjp_2065_;
}
v_resetjp_2065_:
{
lean_object* v_currNamespace_2068_; lean_object* v_openDecls_2069_; lean_object* v___x_2071_; 
v_currNamespace_2068_ = lean_ctor_get(v_toCold_2056_, 4);
v_openDecls_2069_ = lean_ctor_get(v_toCold_2056_, 5);
lean_inc(v_openDecls_2069_);
lean_inc(v_currNamespace_2068_);
if (v_isShared_2029_ == 0)
{
lean_ctor_set(v___x_2028_, 1, v_openDecls_2069_);
lean_ctor_set(v___x_2028_, 0, v_currNamespace_2068_);
v___x_2071_ = v___x_2028_;
goto v_reusejp_2070_;
}
else
{
lean_object* v_reuseFailAlloc_2096_; 
v_reuseFailAlloc_2096_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2096_, 0, v_currNamespace_2068_);
lean_ctor_set(v_reuseFailAlloc_2096_, 1, v_openDecls_2069_);
v___x_2071_ = v_reuseFailAlloc_2096_;
goto v_reusejp_2070_;
}
v_reusejp_2070_:
{
lean_object* v___x_2072_; lean_object* v___x_2074_; 
v___x_2072_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2072_, 0, v___x_2071_);
lean_ctor_set(v___x_2072_, 1, v_data_2064_);
if (v_isShared_2067_ == 0)
{
lean_ctor_set(v___x_2066_, 4, v___x_2072_);
v___x_2074_ = v___x_2066_;
goto v_reusejp_2073_;
}
else
{
lean_object* v_reuseFailAlloc_2095_; 
v_reuseFailAlloc_2095_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v_reuseFailAlloc_2095_, 0, v_fileName_2057_);
lean_ctor_set(v_reuseFailAlloc_2095_, 1, v_pos_2058_);
lean_ctor_set(v_reuseFailAlloc_2095_, 2, v_endPos_2059_);
lean_ctor_set(v_reuseFailAlloc_2095_, 3, v_caption_2063_);
lean_ctor_set(v_reuseFailAlloc_2095_, 4, v___x_2072_);
lean_ctor_set_uint8(v_reuseFailAlloc_2095_, sizeof(void*)*5, v_keepFullRange_2060_);
lean_ctor_set_uint8(v_reuseFailAlloc_2095_, sizeof(void*)*5 + 1, v_severity_2061_);
lean_ctor_set_uint8(v_reuseFailAlloc_2095_, sizeof(void*)*5 + 2, v_isSilent_2062_);
v___x_2074_ = v_reuseFailAlloc_2095_;
goto v_reusejp_2073_;
}
v_reusejp_2073_:
{
lean_object* v___x_2075_; lean_object* v_env_2076_; lean_object* v_nextMacroScope_2077_; lean_object* v_ngen_2078_; lean_object* v_auxDeclNGen_2079_; lean_object* v_traceState_2080_; lean_object* v_cache_2081_; lean_object* v_recordedDeps_2082_; lean_object* v_messages_2083_; lean_object* v_infoState_2084_; lean_object* v_snapshotTasks_2085_; lean_object* v___x_2087_; uint8_t v_isShared_2088_; uint8_t v_isSharedCheck_2094_; 
v___x_2075_ = lean_st_ref_take(v___y_2055_);
v_env_2076_ = lean_ctor_get(v___x_2075_, 0);
v_nextMacroScope_2077_ = lean_ctor_get(v___x_2075_, 1);
v_ngen_2078_ = lean_ctor_get(v___x_2075_, 2);
v_auxDeclNGen_2079_ = lean_ctor_get(v___x_2075_, 3);
v_traceState_2080_ = lean_ctor_get(v___x_2075_, 4);
v_cache_2081_ = lean_ctor_get(v___x_2075_, 5);
v_recordedDeps_2082_ = lean_ctor_get(v___x_2075_, 6);
v_messages_2083_ = lean_ctor_get(v___x_2075_, 7);
v_infoState_2084_ = lean_ctor_get(v___x_2075_, 8);
v_snapshotTasks_2085_ = lean_ctor_get(v___x_2075_, 9);
v_isSharedCheck_2094_ = !lean_is_exclusive(v___x_2075_);
if (v_isSharedCheck_2094_ == 0)
{
v___x_2087_ = v___x_2075_;
v_isShared_2088_ = v_isSharedCheck_2094_;
goto v_resetjp_2086_;
}
else
{
lean_inc(v_snapshotTasks_2085_);
lean_inc(v_infoState_2084_);
lean_inc(v_messages_2083_);
lean_inc(v_recordedDeps_2082_);
lean_inc(v_cache_2081_);
lean_inc(v_traceState_2080_);
lean_inc(v_auxDeclNGen_2079_);
lean_inc(v_ngen_2078_);
lean_inc(v_nextMacroScope_2077_);
lean_inc(v_env_2076_);
lean_dec(v___x_2075_);
v___x_2087_ = lean_box(0);
v_isShared_2088_ = v_isSharedCheck_2094_;
goto v_resetjp_2086_;
}
v_resetjp_2086_:
{
lean_object* v___x_2089_; lean_object* v___x_2091_; 
v___x_2089_ = l_Lean_MessageLog_add(v___x_2074_, v_messages_2083_);
if (v_isShared_2088_ == 0)
{
lean_ctor_set(v___x_2087_, 7, v___x_2089_);
v___x_2091_ = v___x_2087_;
goto v_reusejp_2090_;
}
else
{
lean_object* v_reuseFailAlloc_2093_; 
v_reuseFailAlloc_2093_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2093_, 0, v_env_2076_);
lean_ctor_set(v_reuseFailAlloc_2093_, 1, v_nextMacroScope_2077_);
lean_ctor_set(v_reuseFailAlloc_2093_, 2, v_ngen_2078_);
lean_ctor_set(v_reuseFailAlloc_2093_, 3, v_auxDeclNGen_2079_);
lean_ctor_set(v_reuseFailAlloc_2093_, 4, v_traceState_2080_);
lean_ctor_set(v_reuseFailAlloc_2093_, 5, v_cache_2081_);
lean_ctor_set(v_reuseFailAlloc_2093_, 6, v_recordedDeps_2082_);
lean_ctor_set(v_reuseFailAlloc_2093_, 7, v___x_2089_);
lean_ctor_set(v_reuseFailAlloc_2093_, 8, v_infoState_2084_);
lean_ctor_set(v_reuseFailAlloc_2093_, 9, v_snapshotTasks_2085_);
v___x_2091_ = v_reuseFailAlloc_2093_;
goto v_reusejp_2090_;
}
v_reusejp_2090_:
{
lean_object* v___x_2092_; 
v___x_2092_ = lean_st_ref_put(v___y_2055_, v___x_2091_);
v_a_2018_ = v___x_2044_;
goto v___jp_2017_;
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
v___jp_2017_:
{
size_t v___x_2019_; size_t v___x_2020_; 
v___x_2019_ = ((size_t)1ULL);
v___x_2020_ = lean_usize_add(v_i_2012_, v___x_2019_);
v_i_2012_ = v___x_2020_;
v_b_2013_ = v_a_2018_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__25___boxed(lean_object* v___x_2106_, lean_object* v_as_2107_, lean_object* v_sz_2108_, lean_object* v_i_2109_, lean_object* v_b_2110_, lean_object* v___y_2111_, lean_object* v___y_2112_, lean_object* v___y_2113_){
_start:
{
uint8_t v___x_36566__boxed_2114_; size_t v_sz_boxed_2115_; size_t v_i_boxed_2116_; lean_object* v_res_2117_; 
v___x_36566__boxed_2114_ = lean_unbox(v___x_2106_);
v_sz_boxed_2115_ = lean_unbox_usize(v_sz_2108_);
lean_dec(v_sz_2108_);
v_i_boxed_2116_ = lean_unbox_usize(v_i_2109_);
lean_dec(v_i_2109_);
v_res_2117_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__25(v___x_36566__boxed_2114_, v_as_2107_, v_sz_boxed_2115_, v_i_boxed_2116_, v_b_2110_, v___y_2111_, v___y_2112_);
lean_dec(v___y_2112_);
lean_dec_ref(v___y_2111_);
lean_dec_ref(v_as_2107_);
return v_res_2117_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22_spec__26___redArg(lean_object* v_a_2118_, lean_object* v_fallback_2119_, lean_object* v_x_2120_){
_start:
{
if (!lean_is_scalar(v_x_2120_))
{
lean_object* v_key_2121_; lean_object* v_value_2122_; lean_object* v_tail_2123_; lean_object* v_fst_2124_; lean_object* v_snd_2125_; lean_object* v_fst_2126_; lean_object* v_snd_2127_; uint8_t v_decide_2128_; 
v_key_2121_ = lean_ctor_get(v_x_2120_, 0);
v_value_2122_ = lean_ctor_get(v_x_2120_, 1);
v_tail_2123_ = lean_ctor_get(v_x_2120_, 2);
v_fst_2124_ = lean_ctor_get(v_key_2121_, 0);
v_snd_2125_ = lean_ctor_get(v_key_2121_, 1);
v_fst_2126_ = lean_ctor_get(v_a_2118_, 0);
v_snd_2127_ = lean_ctor_get(v_a_2118_, 1);
v_decide_2128_ = lean_nat_dec_eq(v_fst_2124_, v_fst_2126_);
if (v_decide_2128_ == 0)
{
v_x_2120_ = v_tail_2123_;
goto _start;
}
else
{
uint8_t v_decide_2130_; 
v_decide_2130_ = lean_nat_dec_eq(v_snd_2125_, v_snd_2127_);
if (v_decide_2130_ == 0)
{
v_x_2120_ = v_tail_2123_;
goto _start;
}
else
{
lean_inc(v_value_2122_);
return v_value_2122_;
}
}
}
else
{
lean_inc(v_fallback_2119_);
return v_fallback_2119_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22_spec__26___redArg___boxed(lean_object* v_a_2132_, lean_object* v_fallback_2133_, lean_object* v_x_2134_){
_start:
{
lean_object* v_res_2135_; 
v_res_2135_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22_spec__26___redArg(v_a_2132_, v_fallback_2133_, v_x_2134_);
lean_dec(v_x_2134_);
lean_dec(v_fallback_2133_);
lean_dec_ref(v_a_2132_);
return v_res_2135_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22___redArg(lean_object* v_m_2136_, lean_object* v_a_2137_, lean_object* v_fallback_2138_){
_start:
{
lean_object* v_buckets_2139_; lean_object* v_fst_2140_; lean_object* v_snd_2141_; lean_object* v___x_2142_; uint64_t v___x_2143_; uint64_t v___x_2144_; uint64_t v___x_2145_; uint64_t v___x_2146_; uint64_t v___x_2147_; uint64_t v_fold_2148_; uint64_t v___x_2149_; uint64_t v___x_2150_; uint64_t v___x_2151_; size_t v___x_2152_; size_t v___x_2153_; size_t v___x_2154_; size_t v___x_2155_; size_t v___x_2156_; lean_object* v___x_2157_; lean_object* v___x_2158_; 
v_buckets_2139_ = lean_ctor_get(v_m_2136_, 1);
v_fst_2140_ = lean_ctor_get(v_a_2137_, 0);
v_snd_2141_ = lean_ctor_get(v_a_2137_, 1);
v___x_2142_ = lean_array_get_size(v_buckets_2139_);
v___x_2143_ = l_String_instHashableRaw_hash(v_fst_2140_);
v___x_2144_ = l_String_instHashableRaw_hash(v_snd_2141_);
v___x_2145_ = lean_uint64_mix_hash(v___x_2143_, v___x_2144_);
v___x_2146_ = 32ULL;
v___x_2147_ = lean_uint64_shift_right(v___x_2145_, v___x_2146_);
v_fold_2148_ = lean_uint64_xor(v___x_2145_, v___x_2147_);
v___x_2149_ = 16ULL;
v___x_2150_ = lean_uint64_shift_right(v_fold_2148_, v___x_2149_);
v___x_2151_ = lean_uint64_xor(v_fold_2148_, v___x_2150_);
v___x_2152_ = lean_uint64_to_usize(v___x_2151_);
v___x_2153_ = lean_usize_of_nat(v___x_2142_);
v___x_2154_ = ((size_t)1ULL);
v___x_2155_ = lean_usize_sub(v___x_2153_, v___x_2154_);
v___x_2156_ = lean_usize_land(v___x_2152_, v___x_2155_);
v___x_2157_ = lean_array_uget_borrowed(v_buckets_2139_, v___x_2156_);
v___x_2158_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22_spec__26___redArg(v_a_2137_, v_fallback_2138_, v___x_2157_);
return v___x_2158_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22___redArg___boxed(lean_object* v_m_2159_, lean_object* v_a_2160_, lean_object* v_fallback_2161_){
_start:
{
lean_object* v_res_2162_; 
v_res_2162_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22___redArg(v_m_2159_, v_a_2160_, v_fallback_2161_);
lean_dec(v_fallback_2161_);
lean_dec_ref(v_a_2160_);
lean_dec_ref(v_m_2159_);
return v_res_2162_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__28___redArg(lean_object* v_a_2163_, lean_object* v_x_2164_){
_start:
{
if (!lean_is_scalar(v_x_2164_))
{
lean_object* v_key_2166_; lean_object* v_tail_2167_; lean_object* v_fst_2168_; lean_object* v_snd_2169_; lean_object* v_fst_2170_; lean_object* v_snd_2171_; uint8_t v_decide_2172_; 
v_key_2166_ = lean_ctor_get(v_x_2164_, 0);
v_tail_2167_ = lean_ctor_get(v_x_2164_, 2);
v_fst_2168_ = lean_ctor_get(v_key_2166_, 0);
v_snd_2169_ = lean_ctor_get(v_key_2166_, 1);
v_fst_2170_ = lean_ctor_get(v_a_2163_, 0);
v_snd_2171_ = lean_ctor_get(v_a_2163_, 1);
v_decide_2172_ = lean_nat_dec_eq(v_fst_2168_, v_fst_2170_);
if (v_decide_2172_ == 0)
{
v_x_2164_ = v_tail_2167_;
goto _start;
}
else
{
uint8_t v_decide_2174_; 
v_decide_2174_ = lean_nat_dec_eq(v_snd_2169_, v_snd_2171_);
if (v_decide_2174_ == 0)
{
v_x_2164_ = v_tail_2167_;
goto _start;
}
else
{
return v_decide_2174_;
}
}
}
else
{
uint8_t v___x_2165_; 
v___x_2165_ = 0;
return v___x_2165_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__28___redArg___boxed(lean_object* v_a_2176_, lean_object* v_x_2177_){
_start:
{
uint8_t v_res_2178_; lean_object* v_r_2179_; 
v_res_2178_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__28___redArg(v_a_2176_, v_x_2177_);
lean_dec(v_x_2177_);
lean_dec_ref(v_a_2176_);
v_r_2179_ = lean_box(v_res_2178_);
return v_r_2179_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29_spec__41_spec__51___redArg(lean_object* v_x_2180_, lean_object* v_x_2181_){
_start:
{
if (!lean_is_scalar(v_x_2181_))
{
lean_object* v_key_2182_; lean_object* v_value_2183_; lean_object* v_tail_2184_; lean_object* v___x_2186_; uint8_t v_isShared_2187_; uint8_t v_isSharedCheck_2211_; 
v_key_2182_ = lean_ctor_get(v_x_2181_, 0);
v_value_2183_ = lean_ctor_get(v_x_2181_, 1);
v_tail_2184_ = lean_ctor_get(v_x_2181_, 2);
v_isSharedCheck_2211_ = !lean_is_exclusive(v_x_2181_);
if (v_isSharedCheck_2211_ == 0)
{
v___x_2186_ = v_x_2181_;
v_isShared_2187_ = v_isSharedCheck_2211_;
goto v_resetjp_2185_;
}
else
{
lean_inc(v_tail_2184_);
lean_inc(v_value_2183_);
lean_inc(v_key_2182_);
lean_dec(v_x_2181_);
v___x_2186_ = lean_box(0);
v_isShared_2187_ = v_isSharedCheck_2211_;
goto v_resetjp_2185_;
}
v_resetjp_2185_:
{
lean_object* v_fst_2188_; lean_object* v_snd_2189_; lean_object* v___x_2190_; uint64_t v___x_2191_; uint64_t v___x_2192_; uint64_t v___x_2193_; uint64_t v___x_2194_; uint64_t v___x_2195_; uint64_t v_fold_2196_; uint64_t v___x_2197_; uint64_t v___x_2198_; uint64_t v___x_2199_; size_t v___x_2200_; size_t v___x_2201_; size_t v___x_2202_; size_t v___x_2203_; size_t v___x_2204_; lean_object* v___x_2205_; lean_object* v___x_2207_; 
v_fst_2188_ = lean_ctor_get(v_key_2182_, 0);
v_snd_2189_ = lean_ctor_get(v_key_2182_, 1);
v___x_2190_ = lean_array_get_size(v_x_2180_);
v___x_2191_ = l_String_instHashableRaw_hash(v_fst_2188_);
v___x_2192_ = l_String_instHashableRaw_hash(v_snd_2189_);
v___x_2193_ = lean_uint64_mix_hash(v___x_2191_, v___x_2192_);
v___x_2194_ = 32ULL;
v___x_2195_ = lean_uint64_shift_right(v___x_2193_, v___x_2194_);
v_fold_2196_ = lean_uint64_xor(v___x_2193_, v___x_2195_);
v___x_2197_ = 16ULL;
v___x_2198_ = lean_uint64_shift_right(v_fold_2196_, v___x_2197_);
v___x_2199_ = lean_uint64_xor(v_fold_2196_, v___x_2198_);
v___x_2200_ = lean_uint64_to_usize(v___x_2199_);
v___x_2201_ = lean_usize_of_nat(v___x_2190_);
v___x_2202_ = ((size_t)1ULL);
v___x_2203_ = lean_usize_sub(v___x_2201_, v___x_2202_);
v___x_2204_ = lean_usize_land(v___x_2200_, v___x_2203_);
v___x_2205_ = lean_array_uget_borrowed(v_x_2180_, v___x_2204_);
lean_inc(v___x_2205_);
if (v_isShared_2187_ == 0)
{
lean_ctor_set(v___x_2186_, 2, v___x_2205_);
v___x_2207_ = v___x_2186_;
goto v_reusejp_2206_;
}
else
{
lean_object* v_reuseFailAlloc_2210_; 
v_reuseFailAlloc_2210_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2210_, 0, v_key_2182_);
lean_ctor_set(v_reuseFailAlloc_2210_, 1, v_value_2183_);
lean_ctor_set(v_reuseFailAlloc_2210_, 2, v___x_2205_);
v___x_2207_ = v_reuseFailAlloc_2210_;
goto v_reusejp_2206_;
}
v_reusejp_2206_:
{
lean_object* v___x_2208_; 
v___x_2208_ = lean_array_uset(v_x_2180_, v___x_2204_, v___x_2207_);
v_x_2180_ = v___x_2208_;
v_x_2181_ = v_tail_2184_;
goto _start;
}
}
}
else
{
return v_x_2180_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29_spec__41___redArg(lean_object* v_i_2212_, lean_object* v_source_2213_, lean_object* v_target_2214_){
_start:
{
lean_object* v___x_2215_; uint8_t v___x_2216_; 
v___x_2215_ = lean_array_get_size(v_source_2213_);
v___x_2216_ = lean_nat_dec_lt(v_i_2212_, v___x_2215_);
if (v___x_2216_ == 0)
{
lean_dec_ref(v_source_2213_);
lean_dec(v_i_2212_);
return v_target_2214_;
}
else
{
lean_object* v_xs_2217_; lean_object* v_es_2218_; lean_object* v___x_2219_; lean_object* v_source_2220_; lean_object* v_target_2221_; lean_object* v___x_2222_; lean_object* v___x_2223_; 
v_xs_2217_ = lean_ensure_exclusive_array(v_source_2213_);
v_es_2218_ = lean_array_fget_borrowed(v_xs_2217_, v_i_2212_);
v___x_2219_ = lean_box(0);
v_source_2220_ = lean_array_fset_exclusive_no_dec(v_xs_2217_, v_i_2212_, v___x_2219_);
v_target_2221_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29_spec__41_spec__51___redArg(v_target_2214_, v_es_2218_);
v___x_2222_ = lean_unsigned_to_nat(1u);
v___x_2223_ = lean_nat_add(v_i_2212_, v___x_2222_);
lean_dec(v_i_2212_);
v_i_2212_ = v___x_2223_;
v_source_2213_ = v_source_2220_;
v_target_2214_ = v_target_2221_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29___redArg(lean_object* v_data_2225_){
_start:
{
lean_object* v___x_2226_; lean_object* v___x_2227_; lean_object* v_nbuckets_2228_; lean_object* v___x_2229_; lean_object* v___x_2230_; lean_object* v___x_2231_; lean_object* v___x_2232_; lean_object* v___x_2233_; 
v___x_2226_ = lean_array_get_size(v_data_2225_);
v___x_2227_ = lean_unsigned_to_nat(2u);
v_nbuckets_2228_ = lean_nat_mul(v___x_2226_, v___x_2227_);
v___x_2229_ = lean_unsigned_to_nat(0u);
v___x_2230_ = lean_box(0);
v___x_2231_ = lean_mk_array(v_nbuckets_2228_, v___x_2230_);
v___x_2232_ = lean_array_propagate_mark(v_data_2225_, v___x_2231_);
v___x_2233_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29_spec__41___redArg(v___x_2229_, v_data_2225_, v___x_2232_);
return v___x_2233_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__30___redArg(lean_object* v_a_2234_, lean_object* v_b_2235_, lean_object* v_x_2236_){
_start:
{
if (!lean_is_scalar(v_x_2236_))
{
lean_object* v_key_2237_; lean_object* v_value_2238_; lean_object* v_tail_2239_; lean_object* v___x_2241_; uint8_t v_isShared_2242_; uint8_t v_isSharedCheck_2255_; 
v_key_2237_ = lean_ctor_get(v_x_2236_, 0);
v_value_2238_ = lean_ctor_get(v_x_2236_, 1);
v_tail_2239_ = lean_ctor_get(v_x_2236_, 2);
v_isSharedCheck_2255_ = !lean_is_exclusive(v_x_2236_);
if (v_isSharedCheck_2255_ == 0)
{
v___x_2241_ = v_x_2236_;
v_isShared_2242_ = v_isSharedCheck_2255_;
goto v_resetjp_2240_;
}
else
{
lean_inc(v_tail_2239_);
lean_inc(v_value_2238_);
lean_inc(v_key_2237_);
lean_dec(v_x_2236_);
v___x_2241_ = lean_box(0);
v_isShared_2242_ = v_isSharedCheck_2255_;
goto v_resetjp_2240_;
}
v_resetjp_2240_:
{
lean_object* v_fst_2248_; lean_object* v_snd_2249_; lean_object* v_fst_2250_; lean_object* v_snd_2251_; uint8_t v_decide_2252_; 
v_fst_2248_ = lean_ctor_get(v_key_2237_, 0);
v_snd_2249_ = lean_ctor_get(v_key_2237_, 1);
v_fst_2250_ = lean_ctor_get(v_a_2234_, 0);
v_snd_2251_ = lean_ctor_get(v_a_2234_, 1);
v_decide_2252_ = lean_nat_dec_eq(v_fst_2248_, v_fst_2250_);
if (v_decide_2252_ == 0)
{
goto v___jp_2243_;
}
else
{
uint8_t v_decide_2253_; 
v_decide_2253_ = lean_nat_dec_eq(v_snd_2249_, v_snd_2251_);
if (v_decide_2253_ == 0)
{
goto v___jp_2243_;
}
else
{
lean_object* v___x_2254_; 
lean_del_object(v___x_2241_);
lean_dec(v_value_2238_);
lean_dec(v_key_2237_);
v___x_2254_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2254_, 0, v_a_2234_);
lean_ctor_set(v___x_2254_, 1, v_b_2235_);
lean_ctor_set(v___x_2254_, 2, v_tail_2239_);
return v___x_2254_;
}
}
v___jp_2243_:
{
lean_object* v___x_2244_; lean_object* v___x_2246_; 
v___x_2244_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__30___redArg(v_a_2234_, v_b_2235_, v_tail_2239_);
if (v_isShared_2242_ == 0)
{
lean_ctor_set(v___x_2241_, 2, v___x_2244_);
v___x_2246_ = v___x_2241_;
goto v_reusejp_2245_;
}
else
{
lean_object* v_reuseFailAlloc_2247_; 
v_reuseFailAlloc_2247_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2247_, 0, v_key_2237_);
lean_ctor_set(v_reuseFailAlloc_2247_, 1, v_value_2238_);
lean_ctor_set(v_reuseFailAlloc_2247_, 2, v___x_2244_);
v___x_2246_ = v_reuseFailAlloc_2247_;
goto v_reusejp_2245_;
}
v_reusejp_2245_:
{
return v___x_2246_;
}
}
}
}
else
{
lean_dec(v_b_2235_);
lean_dec_ref(v_a_2234_);
return v_x_2236_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23___redArg(lean_object* v_m_2256_, lean_object* v_a_2257_, lean_object* v_b_2258_){
_start:
{
lean_object* v_size_2259_; lean_object* v_buckets_2260_; lean_object* v___x_2262_; uint8_t v_isShared_2263_; uint8_t v_isSharedCheck_2307_; 
v_size_2259_ = lean_ctor_get(v_m_2256_, 0);
v_buckets_2260_ = lean_ctor_get(v_m_2256_, 1);
v_isSharedCheck_2307_ = !lean_is_exclusive(v_m_2256_);
if (v_isSharedCheck_2307_ == 0)
{
v___x_2262_ = v_m_2256_;
v_isShared_2263_ = v_isSharedCheck_2307_;
goto v_resetjp_2261_;
}
else
{
lean_inc(v_buckets_2260_);
lean_inc(v_size_2259_);
lean_dec(v_m_2256_);
v___x_2262_ = lean_box(0);
v_isShared_2263_ = v_isSharedCheck_2307_;
goto v_resetjp_2261_;
}
v_resetjp_2261_:
{
lean_object* v_fst_2264_; lean_object* v_snd_2265_; lean_object* v___x_2266_; uint64_t v___x_2267_; uint64_t v___x_2268_; uint64_t v___x_2269_; uint64_t v___x_2270_; uint64_t v___x_2271_; uint64_t v_fold_2272_; uint64_t v___x_2273_; uint64_t v___x_2274_; uint64_t v___x_2275_; size_t v___x_2276_; size_t v___x_2277_; size_t v___x_2278_; size_t v___x_2279_; size_t v___x_2280_; lean_object* v_bkt_2281_; uint8_t v___x_2282_; 
v_fst_2264_ = lean_ctor_get(v_a_2257_, 0);
v_snd_2265_ = lean_ctor_get(v_a_2257_, 1);
v___x_2266_ = lean_array_get_size(v_buckets_2260_);
v___x_2267_ = l_String_instHashableRaw_hash(v_fst_2264_);
v___x_2268_ = l_String_instHashableRaw_hash(v_snd_2265_);
v___x_2269_ = lean_uint64_mix_hash(v___x_2267_, v___x_2268_);
v___x_2270_ = 32ULL;
v___x_2271_ = lean_uint64_shift_right(v___x_2269_, v___x_2270_);
v_fold_2272_ = lean_uint64_xor(v___x_2269_, v___x_2271_);
v___x_2273_ = 16ULL;
v___x_2274_ = lean_uint64_shift_right(v_fold_2272_, v___x_2273_);
v___x_2275_ = lean_uint64_xor(v_fold_2272_, v___x_2274_);
v___x_2276_ = lean_uint64_to_usize(v___x_2275_);
v___x_2277_ = lean_usize_of_nat(v___x_2266_);
v___x_2278_ = ((size_t)1ULL);
v___x_2279_ = lean_usize_sub(v___x_2277_, v___x_2278_);
v___x_2280_ = lean_usize_land(v___x_2276_, v___x_2279_);
v_bkt_2281_ = lean_array_uget_borrowed(v_buckets_2260_, v___x_2280_);
v___x_2282_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__28___redArg(v_a_2257_, v_bkt_2281_);
if (v___x_2282_ == 0)
{
lean_object* v___x_2283_; lean_object* v_size_x27_2284_; lean_object* v___x_2285_; lean_object* v_buckets_x27_2286_; lean_object* v___x_2287_; lean_object* v___x_2288_; lean_object* v___x_2289_; lean_object* v___x_2290_; lean_object* v___x_2291_; uint8_t v___x_2292_; 
v___x_2283_ = lean_unsigned_to_nat(1u);
v_size_x27_2284_ = lean_nat_add(v_size_2259_, v___x_2283_);
lean_dec(v_size_2259_);
lean_inc(v_bkt_2281_);
v___x_2285_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2285_, 0, v_a_2257_);
lean_ctor_set(v___x_2285_, 1, v_b_2258_);
lean_ctor_set(v___x_2285_, 2, v_bkt_2281_);
v_buckets_x27_2286_ = lean_array_uset(v_buckets_2260_, v___x_2280_, v___x_2285_);
v___x_2287_ = lean_unsigned_to_nat(4u);
v___x_2288_ = lean_nat_mul(v_size_x27_2284_, v___x_2287_);
v___x_2289_ = lean_unsigned_to_nat(3u);
v___x_2290_ = lean_nat_div(v___x_2288_, v___x_2289_);
lean_dec(v___x_2288_);
v___x_2291_ = lean_array_get_size(v_buckets_x27_2286_);
v___x_2292_ = lean_nat_dec_le(v___x_2290_, v___x_2291_);
lean_dec(v___x_2290_);
if (v___x_2292_ == 0)
{
lean_object* v_val_2293_; lean_object* v___x_2295_; 
v_val_2293_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29___redArg(v_buckets_x27_2286_);
if (v_isShared_2263_ == 0)
{
lean_ctor_set(v___x_2262_, 1, v_val_2293_);
lean_ctor_set(v___x_2262_, 0, v_size_x27_2284_);
v___x_2295_ = v___x_2262_;
goto v_reusejp_2294_;
}
else
{
lean_object* v_reuseFailAlloc_2296_; 
v_reuseFailAlloc_2296_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2296_, 0, v_size_x27_2284_);
lean_ctor_set(v_reuseFailAlloc_2296_, 1, v_val_2293_);
v___x_2295_ = v_reuseFailAlloc_2296_;
goto v_reusejp_2294_;
}
v_reusejp_2294_:
{
return v___x_2295_;
}
}
else
{
lean_object* v___x_2298_; 
if (v_isShared_2263_ == 0)
{
lean_ctor_set(v___x_2262_, 1, v_buckets_x27_2286_);
lean_ctor_set(v___x_2262_, 0, v_size_x27_2284_);
v___x_2298_ = v___x_2262_;
goto v_reusejp_2297_;
}
else
{
lean_object* v_reuseFailAlloc_2299_; 
v_reuseFailAlloc_2299_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2299_, 0, v_size_x27_2284_);
lean_ctor_set(v_reuseFailAlloc_2299_, 1, v_buckets_x27_2286_);
v___x_2298_ = v_reuseFailAlloc_2299_;
goto v_reusejp_2297_;
}
v_reusejp_2297_:
{
return v___x_2298_;
}
}
}
else
{
lean_object* v___x_2300_; lean_object* v_buckets_x27_2301_; lean_object* v___x_2302_; lean_object* v___x_2303_; lean_object* v___x_2305_; 
lean_inc(v_bkt_2281_);
v___x_2300_ = lean_box(0);
v_buckets_x27_2301_ = lean_array_uset(v_buckets_2260_, v___x_2280_, v___x_2300_);
v___x_2302_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__30___redArg(v_a_2257_, v_b_2258_, v_bkt_2281_);
v___x_2303_ = lean_array_uset(v_buckets_x27_2301_, v___x_2280_, v___x_2302_);
if (v_isShared_2263_ == 0)
{
lean_ctor_set(v___x_2262_, 1, v___x_2303_);
v___x_2305_ = v___x_2262_;
goto v_reusejp_2304_;
}
else
{
lean_object* v_reuseFailAlloc_2306_; 
v_reuseFailAlloc_2306_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2306_, 0, v_size_2259_);
lean_ctor_set(v_reuseFailAlloc_2306_, 1, v___x_2303_);
v___x_2305_ = v_reuseFailAlloc_2306_;
goto v_reusejp_2304_;
}
v_reusejp_2304_:
{
return v___x_2305_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56___redArg(uint8_t v___x_2310_, lean_object* v_as_2311_, size_t v_sz_2312_, size_t v_i_2313_, lean_object* v_b_2314_, lean_object* v___y_2315_){
_start:
{
uint8_t v___x_2317_; 
v___x_2317_ = lean_usize_dec_lt(v_i_2313_, v_sz_2312_);
if (v___x_2317_ == 0)
{
lean_object* v___x_2318_; 
v___x_2318_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2318_, 0, v_b_2314_);
return v___x_2318_;
}
else
{
lean_object* v_snd_2319_; lean_object* v___x_2321_; uint8_t v_isShared_2322_; uint8_t v_isSharedCheck_2356_; 
v_snd_2319_ = lean_ctor_get(v_b_2314_, 1);
v_isSharedCheck_2356_ = !lean_is_exclusive(v_b_2314_);
if (v_isSharedCheck_2356_ == 0)
{
lean_object* v_unused_2357_; 
v_unused_2357_ = lean_ctor_get(v_b_2314_, 0);
lean_dec(v_unused_2357_);
v___x_2321_ = v_b_2314_;
v_isShared_2322_ = v_isSharedCheck_2356_;
goto v_resetjp_2320_;
}
else
{
lean_inc(v_snd_2319_);
lean_dec(v_b_2314_);
v___x_2321_ = lean_box(0);
v_isShared_2322_ = v_isSharedCheck_2356_;
goto v_resetjp_2320_;
}
v_resetjp_2320_:
{
lean_object* v_ref_2323_; lean_object* v_a_2324_; lean_object* v_ref_2325_; lean_object* v_msg_2326_; lean_object* v___x_2328_; uint8_t v_isShared_2329_; uint8_t v_isSharedCheck_2355_; 
v_ref_2323_ = lean_ctor_get(v___y_2315_, 2);
v_a_2324_ = lean_array_uget(v_as_2311_, v_i_2313_);
v_ref_2325_ = lean_ctor_get(v_a_2324_, 0);
v_msg_2326_ = lean_ctor_get(v_a_2324_, 1);
v_isSharedCheck_2355_ = !lean_is_exclusive(v_a_2324_);
if (v_isSharedCheck_2355_ == 0)
{
v___x_2328_ = v_a_2324_;
v_isShared_2329_ = v_isSharedCheck_2355_;
goto v_resetjp_2327_;
}
else
{
lean_inc(v_msg_2326_);
lean_inc(v_ref_2325_);
lean_dec(v_a_2324_);
v___x_2328_ = lean_box(0);
v_isShared_2329_ = v_isSharedCheck_2355_;
goto v_resetjp_2327_;
}
v_resetjp_2327_:
{
lean_object* v___x_2330_; lean_object* v___y_2332_; lean_object* v___y_2333_; lean_object* v_ref_2347_; lean_object* v___y_2349_; lean_object* v___x_2352_; 
v___x_2330_ = lean_box(0);
v_ref_2347_ = l_Lean_replaceRef(v_ref_2325_, v_ref_2323_);
lean_dec(v_ref_2325_);
v___x_2352_ = l_Lean_Syntax_getPos_x3f(v_ref_2347_, v___x_2310_);
if (!lean_is_scalar(v___x_2352_))
{
lean_object* v_val_2354_; 
v_val_2354_ = lean_ctor_get(v___x_2352_, 0);
lean_inc(v_val_2354_);
lean_dec_ref_known(v___x_2352_, 1);
v___y_2349_ = v_val_2354_;
goto v___jp_2348_;
}
else
{
lean_object* v___x_2353_; 
v___x_2353_ = lean_unsigned_to_nat(0u);
v___y_2349_ = v___x_2353_;
goto v___jp_2348_;
}
v___jp_2331_:
{
lean_object* v___x_2335_; 
if (v_isShared_2322_ == 0)
{
lean_ctor_set(v___x_2321_, 1, v___y_2333_);
lean_ctor_set(v___x_2321_, 0, v___y_2332_);
v___x_2335_ = v___x_2321_;
goto v_reusejp_2334_;
}
else
{
lean_object* v_reuseFailAlloc_2346_; 
v_reuseFailAlloc_2346_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2346_, 0, v___y_2332_);
lean_ctor_set(v_reuseFailAlloc_2346_, 1, v___y_2333_);
v___x_2335_ = v_reuseFailAlloc_2346_;
goto v_reusejp_2334_;
}
v_reusejp_2334_:
{
lean_object* v___x_2336_; lean_object* v___x_2337_; lean_object* v___x_2338_; lean_object* v_pos2traces_2339_; lean_object* v___x_2341_; 
v___x_2336_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56___redArg___closed__0));
v___x_2337_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22___redArg(v_snd_2319_, v___x_2335_, v___x_2336_);
v___x_2338_ = lean_array_push(v___x_2337_, v_msg_2326_);
v_pos2traces_2339_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23___redArg(v_snd_2319_, v___x_2335_, v___x_2338_);
if (v_isShared_2329_ == 0)
{
lean_ctor_set(v___x_2328_, 1, v_pos2traces_2339_);
lean_ctor_set(v___x_2328_, 0, v___x_2330_);
v___x_2341_ = v___x_2328_;
goto v_reusejp_2340_;
}
else
{
lean_object* v_reuseFailAlloc_2345_; 
v_reuseFailAlloc_2345_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2345_, 0, v___x_2330_);
lean_ctor_set(v_reuseFailAlloc_2345_, 1, v_pos2traces_2339_);
v___x_2341_ = v_reuseFailAlloc_2345_;
goto v_reusejp_2340_;
}
v_reusejp_2340_:
{
size_t v___x_2342_; size_t v___x_2343_; 
v___x_2342_ = ((size_t)1ULL);
v___x_2343_ = lean_usize_add(v_i_2313_, v___x_2342_);
v_i_2313_ = v___x_2343_;
v_b_2314_ = v___x_2341_;
goto _start;
}
}
}
v___jp_2348_:
{
lean_object* v___x_2350_; 
v___x_2350_ = l_Lean_Syntax_getTailPos_x3f(v_ref_2347_, v___x_2310_);
lean_dec(v_ref_2347_);
if (!lean_is_scalar(v___x_2350_))
{
lean_object* v_val_2351_; 
v_val_2351_ = lean_ctor_get(v___x_2350_, 0);
lean_inc(v_val_2351_);
lean_dec_ref_known(v___x_2350_, 1);
v___y_2332_ = v___y_2349_;
v___y_2333_ = v_val_2351_;
goto v___jp_2331_;
}
else
{
lean_inc(v___y_2349_);
v___y_2332_ = v___y_2349_;
v___y_2333_ = v___y_2349_;
goto v___jp_2331_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56___redArg___boxed(lean_object* v___x_2358_, lean_object* v_as_2359_, lean_object* v_sz_2360_, lean_object* v_i_2361_, lean_object* v_b_2362_, lean_object* v___y_2363_, lean_object* v___y_2364_){
_start:
{
uint8_t v___x_37012__boxed_2365_; size_t v_sz_boxed_2366_; size_t v_i_boxed_2367_; lean_object* v_res_2368_; 
v___x_37012__boxed_2365_ = lean_unbox(v___x_2358_);
v_sz_boxed_2366_ = lean_unbox_usize(v_sz_2360_);
lean_dec(v_sz_2360_);
v_i_boxed_2367_ = lean_unbox_usize(v_i_2361_);
lean_dec(v_i_2361_);
v_res_2368_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56___redArg(v___x_37012__boxed_2365_, v_as_2359_, v_sz_boxed_2366_, v_i_boxed_2367_, v_b_2362_, v___y_2363_);
lean_dec_ref(v___y_2363_);
lean_dec_ref(v_as_2359_);
return v_res_2368_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46(uint8_t v___x_2369_, lean_object* v_as_2370_, size_t v_sz_2371_, size_t v_i_2372_, lean_object* v_b_2373_, lean_object* v___y_2374_, lean_object* v___y_2375_){
_start:
{
uint8_t v___x_2377_; 
v___x_2377_ = lean_usize_dec_lt(v_i_2372_, v_sz_2371_);
if (v___x_2377_ == 0)
{
lean_object* v___x_2378_; 
v___x_2378_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2378_, 0, v_b_2373_);
return v___x_2378_;
}
else
{
lean_object* v_snd_2379_; lean_object* v___x_2381_; uint8_t v_isShared_2382_; uint8_t v_isSharedCheck_2416_; 
v_snd_2379_ = lean_ctor_get(v_b_2373_, 1);
v_isSharedCheck_2416_ = !lean_is_exclusive(v_b_2373_);
if (v_isSharedCheck_2416_ == 0)
{
lean_object* v_unused_2417_; 
v_unused_2417_ = lean_ctor_get(v_b_2373_, 0);
lean_dec(v_unused_2417_);
v___x_2381_ = v_b_2373_;
v_isShared_2382_ = v_isSharedCheck_2416_;
goto v_resetjp_2380_;
}
else
{
lean_inc(v_snd_2379_);
lean_dec(v_b_2373_);
v___x_2381_ = lean_box(0);
v_isShared_2382_ = v_isSharedCheck_2416_;
goto v_resetjp_2380_;
}
v_resetjp_2380_:
{
lean_object* v_ref_2383_; lean_object* v_a_2384_; lean_object* v_ref_2385_; lean_object* v_msg_2386_; lean_object* v___x_2388_; uint8_t v_isShared_2389_; uint8_t v_isSharedCheck_2415_; 
v_ref_2383_ = lean_ctor_get(v___y_2374_, 2);
v_a_2384_ = lean_array_uget(v_as_2370_, v_i_2372_);
v_ref_2385_ = lean_ctor_get(v_a_2384_, 0);
v_msg_2386_ = lean_ctor_get(v_a_2384_, 1);
v_isSharedCheck_2415_ = !lean_is_exclusive(v_a_2384_);
if (v_isSharedCheck_2415_ == 0)
{
v___x_2388_ = v_a_2384_;
v_isShared_2389_ = v_isSharedCheck_2415_;
goto v_resetjp_2387_;
}
else
{
lean_inc(v_msg_2386_);
lean_inc(v_ref_2385_);
lean_dec(v_a_2384_);
v___x_2388_ = lean_box(0);
v_isShared_2389_ = v_isSharedCheck_2415_;
goto v_resetjp_2387_;
}
v_resetjp_2387_:
{
lean_object* v___x_2390_; lean_object* v___y_2392_; lean_object* v___y_2393_; lean_object* v_ref_2407_; lean_object* v___y_2409_; lean_object* v___x_2412_; 
v___x_2390_ = lean_box(0);
v_ref_2407_ = l_Lean_replaceRef(v_ref_2385_, v_ref_2383_);
lean_dec(v_ref_2385_);
v___x_2412_ = l_Lean_Syntax_getPos_x3f(v_ref_2407_, v___x_2369_);
if (!lean_is_scalar(v___x_2412_))
{
lean_object* v_val_2414_; 
v_val_2414_ = lean_ctor_get(v___x_2412_, 0);
lean_inc(v_val_2414_);
lean_dec_ref_known(v___x_2412_, 1);
v___y_2409_ = v_val_2414_;
goto v___jp_2408_;
}
else
{
lean_object* v___x_2413_; 
v___x_2413_ = lean_unsigned_to_nat(0u);
v___y_2409_ = v___x_2413_;
goto v___jp_2408_;
}
v___jp_2391_:
{
lean_object* v___x_2395_; 
if (v_isShared_2382_ == 0)
{
lean_ctor_set(v___x_2381_, 1, v___y_2393_);
lean_ctor_set(v___x_2381_, 0, v___y_2392_);
v___x_2395_ = v___x_2381_;
goto v_reusejp_2394_;
}
else
{
lean_object* v_reuseFailAlloc_2406_; 
v_reuseFailAlloc_2406_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2406_, 0, v___y_2392_);
lean_ctor_set(v_reuseFailAlloc_2406_, 1, v___y_2393_);
v___x_2395_ = v_reuseFailAlloc_2406_;
goto v_reusejp_2394_;
}
v_reusejp_2394_:
{
lean_object* v___x_2396_; lean_object* v___x_2397_; lean_object* v___x_2398_; lean_object* v_pos2traces_2399_; lean_object* v___x_2401_; 
v___x_2396_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56___redArg___closed__0));
v___x_2397_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22___redArg(v_snd_2379_, v___x_2395_, v___x_2396_);
v___x_2398_ = lean_array_push(v___x_2397_, v_msg_2386_);
v_pos2traces_2399_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23___redArg(v_snd_2379_, v___x_2395_, v___x_2398_);
if (v_isShared_2389_ == 0)
{
lean_ctor_set(v___x_2388_, 1, v_pos2traces_2399_);
lean_ctor_set(v___x_2388_, 0, v___x_2390_);
v___x_2401_ = v___x_2388_;
goto v_reusejp_2400_;
}
else
{
lean_object* v_reuseFailAlloc_2405_; 
v_reuseFailAlloc_2405_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2405_, 0, v___x_2390_);
lean_ctor_set(v_reuseFailAlloc_2405_, 1, v_pos2traces_2399_);
v___x_2401_ = v_reuseFailAlloc_2405_;
goto v_reusejp_2400_;
}
v_reusejp_2400_:
{
size_t v___x_2402_; size_t v___x_2403_; lean_object* v___x_2404_; 
v___x_2402_ = ((size_t)1ULL);
v___x_2403_ = lean_usize_add(v_i_2372_, v___x_2402_);
v___x_2404_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56___redArg(v___x_2369_, v_as_2370_, v_sz_2371_, v___x_2403_, v___x_2401_, v___y_2374_);
return v___x_2404_;
}
}
}
v___jp_2408_:
{
lean_object* v___x_2410_; 
v___x_2410_ = l_Lean_Syntax_getTailPos_x3f(v_ref_2407_, v___x_2369_);
lean_dec(v_ref_2407_);
if (!lean_is_scalar(v___x_2410_))
{
lean_object* v_val_2411_; 
v_val_2411_ = lean_ctor_get(v___x_2410_, 0);
lean_inc(v_val_2411_);
lean_dec_ref_known(v___x_2410_, 1);
v___y_2392_ = v___y_2409_;
v___y_2393_ = v_val_2411_;
goto v___jp_2391_;
}
else
{
lean_inc(v___y_2409_);
v___y_2392_ = v___y_2409_;
v___y_2393_ = v___y_2409_;
goto v___jp_2391_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46___boxed(lean_object* v___x_2418_, lean_object* v_as_2419_, lean_object* v_sz_2420_, lean_object* v_i_2421_, lean_object* v_b_2422_, lean_object* v___y_2423_, lean_object* v___y_2424_, lean_object* v___y_2425_){
_start:
{
uint8_t v___x_37093__boxed_2426_; size_t v_sz_boxed_2427_; size_t v_i_boxed_2428_; lean_object* v_res_2429_; 
v___x_37093__boxed_2426_ = lean_unbox(v___x_2418_);
v_sz_boxed_2427_ = lean_unbox_usize(v_sz_2420_);
lean_dec(v_sz_2420_);
v_i_boxed_2428_ = lean_unbox_usize(v_i_2421_);
lean_dec(v_i_2421_);
v_res_2429_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46(v___x_37093__boxed_2426_, v_as_2419_, v_sz_boxed_2427_, v_i_boxed_2428_, v_b_2422_, v___y_2423_, v___y_2424_);
lean_dec(v___y_2424_);
lean_dec_ref(v___y_2423_);
lean_dec_ref(v_as_2419_);
return v_res_2429_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32(lean_object* v_init_2430_, uint8_t v___x_2431_, lean_object* v_n_2432_, lean_object* v_b_2433_, lean_object* v___y_2434_, lean_object* v___y_2435_){
_start:
{
if (lean_ptr_tag(v_n_2432_) == 0)
{
lean_object* v_cs_2437_; lean_object* v___x_2438_; lean_object* v___x_2439_; size_t v_sz_2440_; size_t v___x_2441_; lean_object* v___x_2442_; 
v_cs_2437_ = lean_ctor_get(v_n_2432_, 0);
v___x_2438_ = lean_box(0);
v___x_2439_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2439_, 0, v___x_2438_);
lean_ctor_set(v___x_2439_, 1, v_b_2433_);
v_sz_2440_ = lean_array_size(v_cs_2437_);
v___x_2441_ = ((size_t)0ULL);
v___x_2442_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__45(v_init_2430_, v___x_2431_, v_cs_2437_, v_sz_2440_, v___x_2441_, v___x_2439_, v___y_2434_, v___y_2435_);
if (lean_ptr_tag(v___x_2442_) == 0)
{
lean_object* v_a_2443_; lean_object* v___x_2445_; uint8_t v_isShared_2446_; uint8_t v_isSharedCheck_2457_; 
v_a_2443_ = lean_ctor_get(v___x_2442_, 0);
v_isSharedCheck_2457_ = !lean_is_exclusive(v___x_2442_);
if (v_isSharedCheck_2457_ == 0)
{
v___x_2445_ = v___x_2442_;
v_isShared_2446_ = v_isSharedCheck_2457_;
goto v_resetjp_2444_;
}
else
{
lean_inc(v_a_2443_);
lean_dec(v___x_2442_);
v___x_2445_ = lean_box(0);
v_isShared_2446_ = v_isSharedCheck_2457_;
goto v_resetjp_2444_;
}
v_resetjp_2444_:
{
lean_object* v_fst_2447_; 
v_fst_2447_ = lean_ctor_get(v_a_2443_, 0);
if (!lean_is_scalar(v_fst_2447_))
{
lean_object* v_val_2453_; lean_object* v___x_2455_; 
lean_inc_ref(v_fst_2447_);
lean_dec(v_a_2443_);
v_val_2453_ = lean_ctor_get(v_fst_2447_, 0);
lean_inc(v_val_2453_);
lean_dec_ref_known(v_fst_2447_, 1);
if (v_isShared_2446_ == 0)
{
lean_ctor_set(v___x_2445_, 0, v_val_2453_);
v___x_2455_ = v___x_2445_;
goto v_reusejp_2454_;
}
else
{
lean_object* v_reuseFailAlloc_2456_; 
v_reuseFailAlloc_2456_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2456_, 0, v_val_2453_);
v___x_2455_ = v_reuseFailAlloc_2456_;
goto v_reusejp_2454_;
}
v_reusejp_2454_:
{
return v___x_2455_;
}
}
else
{
lean_object* v_snd_2448_; lean_object* v___x_2449_; lean_object* v___x_2451_; 
v_snd_2448_ = lean_ctor_get(v_a_2443_, 1);
lean_inc(v_snd_2448_);
lean_dec(v_a_2443_);
v___x_2449_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2449_, 0, v_snd_2448_);
if (v_isShared_2446_ == 0)
{
lean_ctor_set(v___x_2445_, 0, v___x_2449_);
v___x_2451_ = v___x_2445_;
goto v_reusejp_2450_;
}
else
{
lean_object* v_reuseFailAlloc_2452_; 
v_reuseFailAlloc_2452_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2452_, 0, v___x_2449_);
v___x_2451_ = v_reuseFailAlloc_2452_;
goto v_reusejp_2450_;
}
v_reusejp_2450_:
{
return v___x_2451_;
}
}
}
}
else
{
lean_object* v_a_2458_; lean_object* v___x_2460_; uint8_t v_isShared_2461_; uint8_t v_isSharedCheck_2465_; 
v_a_2458_ = lean_ctor_get(v___x_2442_, 0);
v_isSharedCheck_2465_ = !lean_is_exclusive(v___x_2442_);
if (v_isSharedCheck_2465_ == 0)
{
v___x_2460_ = v___x_2442_;
v_isShared_2461_ = v_isSharedCheck_2465_;
goto v_resetjp_2459_;
}
else
{
lean_inc(v_a_2458_);
lean_dec(v___x_2442_);
v___x_2460_ = lean_box(0);
v_isShared_2461_ = v_isSharedCheck_2465_;
goto v_resetjp_2459_;
}
v_resetjp_2459_:
{
lean_object* v___x_2463_; 
if (v_isShared_2461_ == 0)
{
v___x_2463_ = v___x_2460_;
goto v_reusejp_2462_;
}
else
{
lean_object* v_reuseFailAlloc_2464_; 
v_reuseFailAlloc_2464_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2464_, 0, v_a_2458_);
v___x_2463_ = v_reuseFailAlloc_2464_;
goto v_reusejp_2462_;
}
v_reusejp_2462_:
{
return v___x_2463_;
}
}
}
}
else
{
lean_object* v_vs_2466_; lean_object* v___x_2467_; lean_object* v___x_2468_; size_t v_sz_2469_; size_t v___x_2470_; lean_object* v___x_2471_; 
v_vs_2466_ = lean_ctor_get(v_n_2432_, 0);
v___x_2467_ = lean_box(0);
v___x_2468_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2468_, 0, v___x_2467_);
lean_ctor_set(v___x_2468_, 1, v_b_2433_);
v_sz_2469_ = lean_array_size(v_vs_2466_);
v___x_2470_ = ((size_t)0ULL);
v___x_2471_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46(v___x_2431_, v_vs_2466_, v_sz_2469_, v___x_2470_, v___x_2468_, v___y_2434_, v___y_2435_);
if (lean_ptr_tag(v___x_2471_) == 0)
{
lean_object* v_a_2472_; lean_object* v___x_2474_; uint8_t v_isShared_2475_; uint8_t v_isSharedCheck_2486_; 
v_a_2472_ = lean_ctor_get(v___x_2471_, 0);
v_isSharedCheck_2486_ = !lean_is_exclusive(v___x_2471_);
if (v_isSharedCheck_2486_ == 0)
{
v___x_2474_ = v___x_2471_;
v_isShared_2475_ = v_isSharedCheck_2486_;
goto v_resetjp_2473_;
}
else
{
lean_inc(v_a_2472_);
lean_dec(v___x_2471_);
v___x_2474_ = lean_box(0);
v_isShared_2475_ = v_isSharedCheck_2486_;
goto v_resetjp_2473_;
}
v_resetjp_2473_:
{
lean_object* v_fst_2476_; 
v_fst_2476_ = lean_ctor_get(v_a_2472_, 0);
if (!lean_is_scalar(v_fst_2476_))
{
lean_object* v_val_2482_; lean_object* v___x_2484_; 
lean_inc_ref(v_fst_2476_);
lean_dec(v_a_2472_);
v_val_2482_ = lean_ctor_get(v_fst_2476_, 0);
lean_inc(v_val_2482_);
lean_dec_ref_known(v_fst_2476_, 1);
if (v_isShared_2475_ == 0)
{
lean_ctor_set(v___x_2474_, 0, v_val_2482_);
v___x_2484_ = v___x_2474_;
goto v_reusejp_2483_;
}
else
{
lean_object* v_reuseFailAlloc_2485_; 
v_reuseFailAlloc_2485_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2485_, 0, v_val_2482_);
v___x_2484_ = v_reuseFailAlloc_2485_;
goto v_reusejp_2483_;
}
v_reusejp_2483_:
{
return v___x_2484_;
}
}
else
{
lean_object* v_snd_2477_; lean_object* v___x_2478_; lean_object* v___x_2480_; 
v_snd_2477_ = lean_ctor_get(v_a_2472_, 1);
lean_inc(v_snd_2477_);
lean_dec(v_a_2472_);
v___x_2478_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2478_, 0, v_snd_2477_);
if (v_isShared_2475_ == 0)
{
lean_ctor_set(v___x_2474_, 0, v___x_2478_);
v___x_2480_ = v___x_2474_;
goto v_reusejp_2479_;
}
else
{
lean_object* v_reuseFailAlloc_2481_; 
v_reuseFailAlloc_2481_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2481_, 0, v___x_2478_);
v___x_2480_ = v_reuseFailAlloc_2481_;
goto v_reusejp_2479_;
}
v_reusejp_2479_:
{
return v___x_2480_;
}
}
}
}
else
{
lean_object* v_a_2487_; lean_object* v___x_2489_; uint8_t v_isShared_2490_; uint8_t v_isSharedCheck_2494_; 
v_a_2487_ = lean_ctor_get(v___x_2471_, 0);
v_isSharedCheck_2494_ = !lean_is_exclusive(v___x_2471_);
if (v_isSharedCheck_2494_ == 0)
{
v___x_2489_ = v___x_2471_;
v_isShared_2490_ = v_isSharedCheck_2494_;
goto v_resetjp_2488_;
}
else
{
lean_inc(v_a_2487_);
lean_dec(v___x_2471_);
v___x_2489_ = lean_box(0);
v_isShared_2490_ = v_isSharedCheck_2494_;
goto v_resetjp_2488_;
}
v_resetjp_2488_:
{
lean_object* v___x_2492_; 
if (v_isShared_2490_ == 0)
{
v___x_2492_ = v___x_2489_;
goto v_reusejp_2491_;
}
else
{
lean_object* v_reuseFailAlloc_2493_; 
v_reuseFailAlloc_2493_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2493_, 0, v_a_2487_);
v___x_2492_ = v_reuseFailAlloc_2493_;
goto v_reusejp_2491_;
}
v_reusejp_2491_:
{
return v___x_2492_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__45(lean_object* v_init_2495_, uint8_t v___x_2496_, lean_object* v_as_2497_, size_t v_sz_2498_, size_t v_i_2499_, lean_object* v_b_2500_, lean_object* v___y_2501_, lean_object* v___y_2502_){
_start:
{
uint8_t v___x_2504_; 
v___x_2504_ = lean_usize_dec_lt(v_i_2499_, v_sz_2498_);
if (v___x_2504_ == 0)
{
lean_object* v___x_2505_; 
v___x_2505_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2505_, 0, v_b_2500_);
return v___x_2505_;
}
else
{
lean_object* v_snd_2506_; lean_object* v___x_2508_; uint8_t v_isShared_2509_; uint8_t v_isSharedCheck_2540_; 
v_snd_2506_ = lean_ctor_get(v_b_2500_, 1);
v_isSharedCheck_2540_ = !lean_is_exclusive(v_b_2500_);
if (v_isSharedCheck_2540_ == 0)
{
lean_object* v_unused_2541_; 
v_unused_2541_ = lean_ctor_get(v_b_2500_, 0);
lean_dec(v_unused_2541_);
v___x_2508_ = v_b_2500_;
v_isShared_2509_ = v_isSharedCheck_2540_;
goto v_resetjp_2507_;
}
else
{
lean_inc(v_snd_2506_);
lean_dec(v_b_2500_);
v___x_2508_ = lean_box(0);
v_isShared_2509_ = v_isSharedCheck_2540_;
goto v_resetjp_2507_;
}
v_resetjp_2507_:
{
lean_object* v___x_2510_; lean_object* v_a_2511_; lean_object* v___x_2512_; 
v___x_2510_ = lean_box(0);
v_a_2511_ = lean_array_uget_borrowed(v_as_2497_, v_i_2499_);
lean_inc(v_snd_2506_);
v___x_2512_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32(v_init_2495_, v___x_2496_, v_a_2511_, v_snd_2506_, v___y_2501_, v___y_2502_);
if (lean_ptr_tag(v___x_2512_) == 0)
{
lean_object* v_a_2513_; lean_object* v___x_2515_; uint8_t v_isShared_2516_; uint8_t v_isSharedCheck_2531_; 
v_a_2513_ = lean_ctor_get(v___x_2512_, 0);
v_isSharedCheck_2531_ = !lean_is_exclusive(v___x_2512_);
if (v_isSharedCheck_2531_ == 0)
{
v___x_2515_ = v___x_2512_;
v_isShared_2516_ = v_isSharedCheck_2531_;
goto v_resetjp_2514_;
}
else
{
lean_inc(v_a_2513_);
lean_dec(v___x_2512_);
v___x_2515_ = lean_box(0);
v_isShared_2516_ = v_isSharedCheck_2531_;
goto v_resetjp_2514_;
}
v_resetjp_2514_:
{
if (lean_obj_tag(v_a_2513_) == 0)
{
lean_object* v___x_2517_; lean_object* v___x_2519_; 
v___x_2517_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2517_, 0, v_a_2513_);
if (v_isShared_2509_ == 0)
{
lean_ctor_set(v___x_2508_, 0, v___x_2517_);
v___x_2519_ = v___x_2508_;
goto v_reusejp_2518_;
}
else
{
lean_object* v_reuseFailAlloc_2523_; 
v_reuseFailAlloc_2523_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2523_, 0, v___x_2517_);
lean_ctor_set(v_reuseFailAlloc_2523_, 1, v_snd_2506_);
v___x_2519_ = v_reuseFailAlloc_2523_;
goto v_reusejp_2518_;
}
v_reusejp_2518_:
{
lean_object* v___x_2521_; 
if (v_isShared_2516_ == 0)
{
lean_ctor_set(v___x_2515_, 0, v___x_2519_);
v___x_2521_ = v___x_2515_;
goto v_reusejp_2520_;
}
else
{
lean_object* v_reuseFailAlloc_2522_; 
v_reuseFailAlloc_2522_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2522_, 0, v___x_2519_);
v___x_2521_ = v_reuseFailAlloc_2522_;
goto v_reusejp_2520_;
}
v_reusejp_2520_:
{
return v___x_2521_;
}
}
}
else
{
lean_object* v_a_2524_; lean_object* v___x_2526_; 
lean_del_object(v___x_2515_);
lean_dec(v_snd_2506_);
v_a_2524_ = lean_ctor_get(v_a_2513_, 0);
lean_inc(v_a_2524_);
lean_dec_ref_known(v_a_2513_, 1);
if (v_isShared_2509_ == 0)
{
lean_ctor_set(v___x_2508_, 1, v_a_2524_);
lean_ctor_set(v___x_2508_, 0, v___x_2510_);
v___x_2526_ = v___x_2508_;
goto v_reusejp_2525_;
}
else
{
lean_object* v_reuseFailAlloc_2530_; 
v_reuseFailAlloc_2530_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2530_, 0, v___x_2510_);
lean_ctor_set(v_reuseFailAlloc_2530_, 1, v_a_2524_);
v___x_2526_ = v_reuseFailAlloc_2530_;
goto v_reusejp_2525_;
}
v_reusejp_2525_:
{
size_t v___x_2527_; size_t v___x_2528_; 
v___x_2527_ = ((size_t)1ULL);
v___x_2528_ = lean_usize_add(v_i_2499_, v___x_2527_);
v_i_2499_ = v___x_2528_;
v_b_2500_ = v___x_2526_;
goto _start;
}
}
}
}
else
{
lean_object* v_a_2532_; lean_object* v___x_2534_; uint8_t v_isShared_2535_; uint8_t v_isSharedCheck_2539_; 
lean_del_object(v___x_2508_);
lean_dec(v_snd_2506_);
v_a_2532_ = lean_ctor_get(v___x_2512_, 0);
v_isSharedCheck_2539_ = !lean_is_exclusive(v___x_2512_);
if (v_isSharedCheck_2539_ == 0)
{
v___x_2534_ = v___x_2512_;
v_isShared_2535_ = v_isSharedCheck_2539_;
goto v_resetjp_2533_;
}
else
{
lean_inc(v_a_2532_);
lean_dec(v___x_2512_);
v___x_2534_ = lean_box(0);
v_isShared_2535_ = v_isSharedCheck_2539_;
goto v_resetjp_2533_;
}
v_resetjp_2533_:
{
lean_object* v___x_2537_; 
if (v_isShared_2535_ == 0)
{
v___x_2537_ = v___x_2534_;
goto v_reusejp_2536_;
}
else
{
lean_object* v_reuseFailAlloc_2538_; 
v_reuseFailAlloc_2538_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2538_, 0, v_a_2532_);
v___x_2537_ = v_reuseFailAlloc_2538_;
goto v_reusejp_2536_;
}
v_reusejp_2536_:
{
return v___x_2537_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__45___boxed(lean_object* v_init_2542_, lean_object* v___x_2543_, lean_object* v_as_2544_, lean_object* v_sz_2545_, lean_object* v_i_2546_, lean_object* v_b_2547_, lean_object* v___y_2548_, lean_object* v___y_2549_, lean_object* v___y_2550_){
_start:
{
uint8_t v___x_37174__boxed_2551_; size_t v_sz_boxed_2552_; size_t v_i_boxed_2553_; lean_object* v_res_2554_; 
v___x_37174__boxed_2551_ = lean_unbox(v___x_2543_);
v_sz_boxed_2552_ = lean_unbox_usize(v_sz_2545_);
lean_dec(v_sz_2545_);
v_i_boxed_2553_ = lean_unbox_usize(v_i_2546_);
lean_dec(v_i_2546_);
v_res_2554_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__45(v_init_2542_, v___x_37174__boxed_2551_, v_as_2544_, v_sz_boxed_2552_, v_i_boxed_2553_, v_b_2547_, v___y_2548_, v___y_2549_);
lean_dec(v___y_2549_);
lean_dec_ref(v___y_2548_);
lean_dec_ref(v_as_2544_);
lean_dec_ref(v_init_2542_);
return v_res_2554_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32___boxed(lean_object* v_init_2555_, lean_object* v___x_2556_, lean_object* v_n_2557_, lean_object* v_b_2558_, lean_object* v___y_2559_, lean_object* v___y_2560_, lean_object* v___y_2561_){
_start:
{
uint8_t v___x_37194__boxed_2562_; lean_object* v_res_2563_; 
v___x_37194__boxed_2562_ = lean_unbox(v___x_2556_);
v_res_2563_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32(v_init_2555_, v___x_37194__boxed_2562_, v_n_2557_, v_b_2558_, v___y_2559_, v___y_2560_);
lean_dec(v___y_2560_);
lean_dec_ref(v___y_2559_);
lean_dec_ref(v_n_2557_);
lean_dec_ref(v_init_2555_);
return v_res_2563_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33_spec__48___redArg(uint8_t v___x_2564_, lean_object* v_as_2565_, size_t v_sz_2566_, size_t v_i_2567_, lean_object* v_b_2568_, lean_object* v___y_2569_){
_start:
{
uint8_t v___x_2571_; 
v___x_2571_ = lean_usize_dec_lt(v_i_2567_, v_sz_2566_);
if (v___x_2571_ == 0)
{
lean_object* v___x_2572_; 
v___x_2572_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2572_, 0, v_b_2568_);
return v___x_2572_;
}
else
{
lean_object* v_snd_2573_; lean_object* v___x_2575_; uint8_t v_isShared_2576_; uint8_t v_isSharedCheck_2610_; 
v_snd_2573_ = lean_ctor_get(v_b_2568_, 1);
v_isSharedCheck_2610_ = !lean_is_exclusive(v_b_2568_);
if (v_isSharedCheck_2610_ == 0)
{
lean_object* v_unused_2611_; 
v_unused_2611_ = lean_ctor_get(v_b_2568_, 0);
lean_dec(v_unused_2611_);
v___x_2575_ = v_b_2568_;
v_isShared_2576_ = v_isSharedCheck_2610_;
goto v_resetjp_2574_;
}
else
{
lean_inc(v_snd_2573_);
lean_dec(v_b_2568_);
v___x_2575_ = lean_box(0);
v_isShared_2576_ = v_isSharedCheck_2610_;
goto v_resetjp_2574_;
}
v_resetjp_2574_:
{
lean_object* v_ref_2577_; lean_object* v_a_2578_; lean_object* v_ref_2579_; lean_object* v_msg_2580_; lean_object* v___x_2582_; uint8_t v_isShared_2583_; uint8_t v_isSharedCheck_2609_; 
v_ref_2577_ = lean_ctor_get(v___y_2569_, 2);
v_a_2578_ = lean_array_uget(v_as_2565_, v_i_2567_);
v_ref_2579_ = lean_ctor_get(v_a_2578_, 0);
v_msg_2580_ = lean_ctor_get(v_a_2578_, 1);
v_isSharedCheck_2609_ = !lean_is_exclusive(v_a_2578_);
if (v_isSharedCheck_2609_ == 0)
{
v___x_2582_ = v_a_2578_;
v_isShared_2583_ = v_isSharedCheck_2609_;
goto v_resetjp_2581_;
}
else
{
lean_inc(v_msg_2580_);
lean_inc(v_ref_2579_);
lean_dec(v_a_2578_);
v___x_2582_ = lean_box(0);
v_isShared_2583_ = v_isSharedCheck_2609_;
goto v_resetjp_2581_;
}
v_resetjp_2581_:
{
lean_object* v___x_2584_; lean_object* v___y_2586_; lean_object* v___y_2587_; lean_object* v_ref_2601_; lean_object* v___y_2603_; lean_object* v___x_2606_; 
v___x_2584_ = lean_box(0);
v_ref_2601_ = l_Lean_replaceRef(v_ref_2579_, v_ref_2577_);
lean_dec(v_ref_2579_);
v___x_2606_ = l_Lean_Syntax_getPos_x3f(v_ref_2601_, v___x_2564_);
if (!lean_is_scalar(v___x_2606_))
{
lean_object* v_val_2608_; 
v_val_2608_ = lean_ctor_get(v___x_2606_, 0);
lean_inc(v_val_2608_);
lean_dec_ref_known(v___x_2606_, 1);
v___y_2603_ = v_val_2608_;
goto v___jp_2602_;
}
else
{
lean_object* v___x_2607_; 
v___x_2607_ = lean_unsigned_to_nat(0u);
v___y_2603_ = v___x_2607_;
goto v___jp_2602_;
}
v___jp_2585_:
{
lean_object* v___x_2589_; 
if (v_isShared_2576_ == 0)
{
lean_ctor_set(v___x_2575_, 1, v___y_2587_);
lean_ctor_set(v___x_2575_, 0, v___y_2586_);
v___x_2589_ = v___x_2575_;
goto v_reusejp_2588_;
}
else
{
lean_object* v_reuseFailAlloc_2600_; 
v_reuseFailAlloc_2600_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2600_, 0, v___y_2586_);
lean_ctor_set(v_reuseFailAlloc_2600_, 1, v___y_2587_);
v___x_2589_ = v_reuseFailAlloc_2600_;
goto v_reusejp_2588_;
}
v_reusejp_2588_:
{
lean_object* v___x_2590_; lean_object* v___x_2591_; lean_object* v___x_2592_; lean_object* v_pos2traces_2593_; lean_object* v___x_2595_; 
v___x_2590_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56___redArg___closed__0));
v___x_2591_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22___redArg(v_snd_2573_, v___x_2589_, v___x_2590_);
v___x_2592_ = lean_array_push(v___x_2591_, v_msg_2580_);
v_pos2traces_2593_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23___redArg(v_snd_2573_, v___x_2589_, v___x_2592_);
if (v_isShared_2583_ == 0)
{
lean_ctor_set(v___x_2582_, 1, v_pos2traces_2593_);
lean_ctor_set(v___x_2582_, 0, v___x_2584_);
v___x_2595_ = v___x_2582_;
goto v_reusejp_2594_;
}
else
{
lean_object* v_reuseFailAlloc_2599_; 
v_reuseFailAlloc_2599_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2599_, 0, v___x_2584_);
lean_ctor_set(v_reuseFailAlloc_2599_, 1, v_pos2traces_2593_);
v___x_2595_ = v_reuseFailAlloc_2599_;
goto v_reusejp_2594_;
}
v_reusejp_2594_:
{
size_t v___x_2596_; size_t v___x_2597_; 
v___x_2596_ = ((size_t)1ULL);
v___x_2597_ = lean_usize_add(v_i_2567_, v___x_2596_);
v_i_2567_ = v___x_2597_;
v_b_2568_ = v___x_2595_;
goto _start;
}
}
}
v___jp_2602_:
{
lean_object* v___x_2604_; 
v___x_2604_ = l_Lean_Syntax_getTailPos_x3f(v_ref_2601_, v___x_2564_);
lean_dec(v_ref_2601_);
if (!lean_is_scalar(v___x_2604_))
{
lean_object* v_val_2605_; 
v_val_2605_ = lean_ctor_get(v___x_2604_, 0);
lean_inc(v_val_2605_);
lean_dec_ref_known(v___x_2604_, 1);
v___y_2586_ = v___y_2603_;
v___y_2587_ = v_val_2605_;
goto v___jp_2585_;
}
else
{
lean_inc(v___y_2603_);
v___y_2586_ = v___y_2603_;
v___y_2587_ = v___y_2603_;
goto v___jp_2585_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33_spec__48___redArg___boxed(lean_object* v___x_2612_, lean_object* v_as_2613_, lean_object* v_sz_2614_, lean_object* v_i_2615_, lean_object* v_b_2616_, lean_object* v___y_2617_, lean_object* v___y_2618_){
_start:
{
uint8_t v___x_37377__boxed_2619_; size_t v_sz_boxed_2620_; size_t v_i_boxed_2621_; lean_object* v_res_2622_; 
v___x_37377__boxed_2619_ = lean_unbox(v___x_2612_);
v_sz_boxed_2620_ = lean_unbox_usize(v_sz_2614_);
lean_dec(v_sz_2614_);
v_i_boxed_2621_ = lean_unbox_usize(v_i_2615_);
lean_dec(v_i_2615_);
v_res_2622_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33_spec__48___redArg(v___x_37377__boxed_2619_, v_as_2613_, v_sz_boxed_2620_, v_i_boxed_2621_, v_b_2616_, v___y_2617_);
lean_dec_ref(v___y_2617_);
lean_dec_ref(v_as_2613_);
return v_res_2622_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33(uint8_t v___x_2623_, lean_object* v_as_2624_, size_t v_sz_2625_, size_t v_i_2626_, lean_object* v_b_2627_, lean_object* v___y_2628_, lean_object* v___y_2629_){
_start:
{
uint8_t v___x_2631_; 
v___x_2631_ = lean_usize_dec_lt(v_i_2626_, v_sz_2625_);
if (v___x_2631_ == 0)
{
lean_object* v___x_2632_; 
v___x_2632_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2632_, 0, v_b_2627_);
return v___x_2632_;
}
else
{
lean_object* v_snd_2633_; lean_object* v___x_2635_; uint8_t v_isShared_2636_; uint8_t v_isSharedCheck_2670_; 
v_snd_2633_ = lean_ctor_get(v_b_2627_, 1);
v_isSharedCheck_2670_ = !lean_is_exclusive(v_b_2627_);
if (v_isSharedCheck_2670_ == 0)
{
lean_object* v_unused_2671_; 
v_unused_2671_ = lean_ctor_get(v_b_2627_, 0);
lean_dec(v_unused_2671_);
v___x_2635_ = v_b_2627_;
v_isShared_2636_ = v_isSharedCheck_2670_;
goto v_resetjp_2634_;
}
else
{
lean_inc(v_snd_2633_);
lean_dec(v_b_2627_);
v___x_2635_ = lean_box(0);
v_isShared_2636_ = v_isSharedCheck_2670_;
goto v_resetjp_2634_;
}
v_resetjp_2634_:
{
lean_object* v_ref_2637_; lean_object* v_a_2638_; lean_object* v_ref_2639_; lean_object* v_msg_2640_; lean_object* v___x_2642_; uint8_t v_isShared_2643_; uint8_t v_isSharedCheck_2669_; 
v_ref_2637_ = lean_ctor_get(v___y_2628_, 2);
v_a_2638_ = lean_array_uget(v_as_2624_, v_i_2626_);
v_ref_2639_ = lean_ctor_get(v_a_2638_, 0);
v_msg_2640_ = lean_ctor_get(v_a_2638_, 1);
v_isSharedCheck_2669_ = !lean_is_exclusive(v_a_2638_);
if (v_isSharedCheck_2669_ == 0)
{
v___x_2642_ = v_a_2638_;
v_isShared_2643_ = v_isSharedCheck_2669_;
goto v_resetjp_2641_;
}
else
{
lean_inc(v_msg_2640_);
lean_inc(v_ref_2639_);
lean_dec(v_a_2638_);
v___x_2642_ = lean_box(0);
v_isShared_2643_ = v_isSharedCheck_2669_;
goto v_resetjp_2641_;
}
v_resetjp_2641_:
{
lean_object* v___x_2644_; lean_object* v___y_2646_; lean_object* v___y_2647_; lean_object* v_ref_2661_; lean_object* v___y_2663_; lean_object* v___x_2666_; 
v___x_2644_ = lean_box(0);
v_ref_2661_ = l_Lean_replaceRef(v_ref_2639_, v_ref_2637_);
lean_dec(v_ref_2639_);
v___x_2666_ = l_Lean_Syntax_getPos_x3f(v_ref_2661_, v___x_2623_);
if (!lean_is_scalar(v___x_2666_))
{
lean_object* v_val_2668_; 
v_val_2668_ = lean_ctor_get(v___x_2666_, 0);
lean_inc(v_val_2668_);
lean_dec_ref_known(v___x_2666_, 1);
v___y_2663_ = v_val_2668_;
goto v___jp_2662_;
}
else
{
lean_object* v___x_2667_; 
v___x_2667_ = lean_unsigned_to_nat(0u);
v___y_2663_ = v___x_2667_;
goto v___jp_2662_;
}
v___jp_2645_:
{
lean_object* v___x_2649_; 
if (v_isShared_2636_ == 0)
{
lean_ctor_set(v___x_2635_, 1, v___y_2647_);
lean_ctor_set(v___x_2635_, 0, v___y_2646_);
v___x_2649_ = v___x_2635_;
goto v_reusejp_2648_;
}
else
{
lean_object* v_reuseFailAlloc_2660_; 
v_reuseFailAlloc_2660_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2660_, 0, v___y_2646_);
lean_ctor_set(v_reuseFailAlloc_2660_, 1, v___y_2647_);
v___x_2649_ = v_reuseFailAlloc_2660_;
goto v_reusejp_2648_;
}
v_reusejp_2648_:
{
lean_object* v___x_2650_; lean_object* v___x_2651_; lean_object* v___x_2652_; lean_object* v_pos2traces_2653_; lean_object* v___x_2655_; 
v___x_2650_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56___redArg___closed__0));
v___x_2651_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22___redArg(v_snd_2633_, v___x_2649_, v___x_2650_);
v___x_2652_ = lean_array_push(v___x_2651_, v_msg_2640_);
v_pos2traces_2653_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23___redArg(v_snd_2633_, v___x_2649_, v___x_2652_);
if (v_isShared_2643_ == 0)
{
lean_ctor_set(v___x_2642_, 1, v_pos2traces_2653_);
lean_ctor_set(v___x_2642_, 0, v___x_2644_);
v___x_2655_ = v___x_2642_;
goto v_reusejp_2654_;
}
else
{
lean_object* v_reuseFailAlloc_2659_; 
v_reuseFailAlloc_2659_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2659_, 0, v___x_2644_);
lean_ctor_set(v_reuseFailAlloc_2659_, 1, v_pos2traces_2653_);
v___x_2655_ = v_reuseFailAlloc_2659_;
goto v_reusejp_2654_;
}
v_reusejp_2654_:
{
size_t v___x_2656_; size_t v___x_2657_; lean_object* v___x_2658_; 
v___x_2656_ = ((size_t)1ULL);
v___x_2657_ = lean_usize_add(v_i_2626_, v___x_2656_);
v___x_2658_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33_spec__48___redArg(v___x_2623_, v_as_2624_, v_sz_2625_, v___x_2657_, v___x_2655_, v___y_2628_);
return v___x_2658_;
}
}
}
v___jp_2662_:
{
lean_object* v___x_2664_; 
v___x_2664_ = l_Lean_Syntax_getTailPos_x3f(v_ref_2661_, v___x_2623_);
lean_dec(v_ref_2661_);
if (!lean_is_scalar(v___x_2664_))
{
lean_object* v_val_2665_; 
v_val_2665_ = lean_ctor_get(v___x_2664_, 0);
lean_inc(v_val_2665_);
lean_dec_ref_known(v___x_2664_, 1);
v___y_2646_ = v___y_2663_;
v___y_2647_ = v_val_2665_;
goto v___jp_2645_;
}
else
{
lean_inc(v___y_2663_);
v___y_2646_ = v___y_2663_;
v___y_2647_ = v___y_2663_;
goto v___jp_2645_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33___boxed(lean_object* v___x_2672_, lean_object* v_as_2673_, lean_object* v_sz_2674_, lean_object* v_i_2675_, lean_object* v_b_2676_, lean_object* v___y_2677_, lean_object* v___y_2678_, lean_object* v___y_2679_){
_start:
{
uint8_t v___x_37457__boxed_2680_; size_t v_sz_boxed_2681_; size_t v_i_boxed_2682_; lean_object* v_res_2683_; 
v___x_37457__boxed_2680_ = lean_unbox(v___x_2672_);
v_sz_boxed_2681_ = lean_unbox_usize(v_sz_2674_);
lean_dec(v_sz_2674_);
v_i_boxed_2682_ = lean_unbox_usize(v_i_2675_);
lean_dec(v_i_2675_);
v_res_2683_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33(v___x_37457__boxed_2680_, v_as_2673_, v_sz_boxed_2681_, v_i_boxed_2682_, v_b_2676_, v___y_2677_, v___y_2678_);
lean_dec(v___y_2678_);
lean_dec_ref(v___y_2677_);
lean_dec_ref(v_as_2673_);
return v_res_2683_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24(uint8_t v___x_2684_, lean_object* v_t_2685_, lean_object* v_init_2686_, lean_object* v___y_2687_, lean_object* v___y_2688_){
_start:
{
lean_object* v_root_2690_; lean_object* v_tail_2691_; lean_object* v___x_2692_; 
v_root_2690_ = lean_ctor_get(v_t_2685_, 0);
v_tail_2691_ = lean_ctor_get(v_t_2685_, 1);
lean_inc_ref(v_init_2686_);
v___x_2692_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32(v_init_2686_, v___x_2684_, v_root_2690_, v_init_2686_, v___y_2687_, v___y_2688_);
lean_dec_ref(v_init_2686_);
if (lean_ptr_tag(v___x_2692_) == 0)
{
lean_object* v_a_2693_; lean_object* v___x_2695_; uint8_t v_isShared_2696_; uint8_t v_isSharedCheck_2729_; 
v_a_2693_ = lean_ctor_get(v___x_2692_, 0);
v_isSharedCheck_2729_ = !lean_is_exclusive(v___x_2692_);
if (v_isSharedCheck_2729_ == 0)
{
v___x_2695_ = v___x_2692_;
v_isShared_2696_ = v_isSharedCheck_2729_;
goto v_resetjp_2694_;
}
else
{
lean_inc(v_a_2693_);
lean_dec(v___x_2692_);
v___x_2695_ = lean_box(0);
v_isShared_2696_ = v_isSharedCheck_2729_;
goto v_resetjp_2694_;
}
v_resetjp_2694_:
{
if (lean_obj_tag(v_a_2693_) == 0)
{
lean_object* v_a_2697_; lean_object* v___x_2699_; 
v_a_2697_ = lean_ctor_get(v_a_2693_, 0);
lean_inc(v_a_2697_);
lean_dec_ref_known(v_a_2693_, 1);
if (v_isShared_2696_ == 0)
{
lean_ctor_set(v___x_2695_, 0, v_a_2697_);
v___x_2699_ = v___x_2695_;
goto v_reusejp_2698_;
}
else
{
lean_object* v_reuseFailAlloc_2700_; 
v_reuseFailAlloc_2700_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2700_, 0, v_a_2697_);
v___x_2699_ = v_reuseFailAlloc_2700_;
goto v_reusejp_2698_;
}
v_reusejp_2698_:
{
return v___x_2699_;
}
}
else
{
lean_object* v_a_2701_; lean_object* v___x_2702_; lean_object* v___x_2703_; size_t v_sz_2704_; size_t v___x_2705_; lean_object* v___x_2706_; 
lean_del_object(v___x_2695_);
v_a_2701_ = lean_ctor_get(v_a_2693_, 0);
lean_inc(v_a_2701_);
lean_dec_ref_known(v_a_2693_, 1);
v___x_2702_ = lean_box(0);
v___x_2703_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2703_, 0, v___x_2702_);
lean_ctor_set(v___x_2703_, 1, v_a_2701_);
v_sz_2704_ = lean_array_size(v_tail_2691_);
v___x_2705_ = ((size_t)0ULL);
v___x_2706_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33(v___x_2684_, v_tail_2691_, v_sz_2704_, v___x_2705_, v___x_2703_, v___y_2687_, v___y_2688_);
if (lean_ptr_tag(v___x_2706_) == 0)
{
lean_object* v_a_2707_; lean_object* v___x_2709_; uint8_t v_isShared_2710_; uint8_t v_isSharedCheck_2720_; 
v_a_2707_ = lean_ctor_get(v___x_2706_, 0);
v_isSharedCheck_2720_ = !lean_is_exclusive(v___x_2706_);
if (v_isSharedCheck_2720_ == 0)
{
v___x_2709_ = v___x_2706_;
v_isShared_2710_ = v_isSharedCheck_2720_;
goto v_resetjp_2708_;
}
else
{
lean_inc(v_a_2707_);
lean_dec(v___x_2706_);
v___x_2709_ = lean_box(0);
v_isShared_2710_ = v_isSharedCheck_2720_;
goto v_resetjp_2708_;
}
v_resetjp_2708_:
{
lean_object* v_fst_2711_; 
v_fst_2711_ = lean_ctor_get(v_a_2707_, 0);
if (!lean_is_scalar(v_fst_2711_))
{
lean_object* v_val_2716_; lean_object* v___x_2718_; 
lean_inc_ref(v_fst_2711_);
lean_dec(v_a_2707_);
v_val_2716_ = lean_ctor_get(v_fst_2711_, 0);
lean_inc(v_val_2716_);
lean_dec_ref_known(v_fst_2711_, 1);
if (v_isShared_2710_ == 0)
{
lean_ctor_set(v___x_2709_, 0, v_val_2716_);
v___x_2718_ = v___x_2709_;
goto v_reusejp_2717_;
}
else
{
lean_object* v_reuseFailAlloc_2719_; 
v_reuseFailAlloc_2719_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2719_, 0, v_val_2716_);
v___x_2718_ = v_reuseFailAlloc_2719_;
goto v_reusejp_2717_;
}
v_reusejp_2717_:
{
return v___x_2718_;
}
}
else
{
lean_object* v_snd_2712_; lean_object* v___x_2714_; 
v_snd_2712_ = lean_ctor_get(v_a_2707_, 1);
lean_inc(v_snd_2712_);
lean_dec(v_a_2707_);
if (v_isShared_2710_ == 0)
{
lean_ctor_set(v___x_2709_, 0, v_snd_2712_);
v___x_2714_ = v___x_2709_;
goto v_reusejp_2713_;
}
else
{
lean_object* v_reuseFailAlloc_2715_; 
v_reuseFailAlloc_2715_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2715_, 0, v_snd_2712_);
v___x_2714_ = v_reuseFailAlloc_2715_;
goto v_reusejp_2713_;
}
v_reusejp_2713_:
{
return v___x_2714_;
}
}
}
}
else
{
lean_object* v_a_2721_; lean_object* v___x_2723_; uint8_t v_isShared_2724_; uint8_t v_isSharedCheck_2728_; 
v_a_2721_ = lean_ctor_get(v___x_2706_, 0);
v_isSharedCheck_2728_ = !lean_is_exclusive(v___x_2706_);
if (v_isSharedCheck_2728_ == 0)
{
v___x_2723_ = v___x_2706_;
v_isShared_2724_ = v_isSharedCheck_2728_;
goto v_resetjp_2722_;
}
else
{
lean_inc(v_a_2721_);
lean_dec(v___x_2706_);
v___x_2723_ = lean_box(0);
v_isShared_2724_ = v_isSharedCheck_2728_;
goto v_resetjp_2722_;
}
v_resetjp_2722_:
{
lean_object* v___x_2726_; 
if (v_isShared_2724_ == 0)
{
v___x_2726_ = v___x_2723_;
goto v_reusejp_2725_;
}
else
{
lean_object* v_reuseFailAlloc_2727_; 
v_reuseFailAlloc_2727_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2727_, 0, v_a_2721_);
v___x_2726_ = v_reuseFailAlloc_2727_;
goto v_reusejp_2725_;
}
v_reusejp_2725_:
{
return v___x_2726_;
}
}
}
}
}
}
else
{
lean_object* v_a_2730_; lean_object* v___x_2732_; uint8_t v_isShared_2733_; uint8_t v_isSharedCheck_2737_; 
v_a_2730_ = lean_ctor_get(v___x_2692_, 0);
v_isSharedCheck_2737_ = !lean_is_exclusive(v___x_2692_);
if (v_isSharedCheck_2737_ == 0)
{
v___x_2732_ = v___x_2692_;
v_isShared_2733_ = v_isSharedCheck_2737_;
goto v_resetjp_2731_;
}
else
{
lean_inc(v_a_2730_);
lean_dec(v___x_2692_);
v___x_2732_ = lean_box(0);
v_isShared_2733_ = v_isSharedCheck_2737_;
goto v_resetjp_2731_;
}
v_resetjp_2731_:
{
lean_object* v___x_2735_; 
if (v_isShared_2733_ == 0)
{
v___x_2735_ = v___x_2732_;
goto v_reusejp_2734_;
}
else
{
lean_object* v_reuseFailAlloc_2736_; 
v_reuseFailAlloc_2736_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2736_, 0, v_a_2730_);
v___x_2735_ = v_reuseFailAlloc_2736_;
goto v_reusejp_2734_;
}
v_reusejp_2734_:
{
return v___x_2735_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24___boxed(lean_object* v___x_2738_, lean_object* v_t_2739_, lean_object* v_init_2740_, lean_object* v___y_2741_, lean_object* v___y_2742_, lean_object* v___y_2743_){
_start:
{
uint8_t v___x_37538__boxed_2744_; lean_object* v_res_2745_; 
v___x_37538__boxed_2744_ = lean_unbox(v___x_2738_);
v_res_2745_ = l_Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24(v___x_37538__boxed_2744_, v_t_2739_, v_init_2740_, v___y_2741_, v___y_2742_);
lean_dec(v___y_2742_);
lean_dec_ref(v___y_2741_);
lean_dec_ref(v_t_2739_);
return v_res_2745_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__0(void){
_start:
{
lean_object* v___x_2746_; lean_object* v___x_2747_; lean_object* v___x_2748_; 
v___x_2746_ = lean_unsigned_to_nat(32u);
v___x_2747_ = lean_mk_empty_array_with_capacity(v___x_2746_);
v___x_2748_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2748_, 0, v___x_2747_);
return v___x_2748_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__1(void){
_start:
{
size_t v___x_2749_; lean_object* v___x_2750_; lean_object* v___x_2751_; lean_object* v___x_2752_; lean_object* v___x_2753_; lean_object* v___x_2754_; 
v___x_2749_ = ((size_t)5ULL);
v___x_2750_ = lean_unsigned_to_nat(0u);
v___x_2751_ = lean_unsigned_to_nat(32u);
v___x_2752_ = lean_mk_empty_array_with_capacity(v___x_2751_);
v___x_2753_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__0);
v___x_2754_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2754_, 0, v___x_2753_);
lean_ctor_set(v___x_2754_, 1, v___x_2752_);
lean_ctor_set(v___x_2754_, 2, v___x_2750_);
lean_ctor_set(v___x_2754_, 3, v___x_2750_);
lean_ctor_set_usize(v___x_2754_, 4, v___x_2749_);
return v___x_2754_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg(lean_object* v___y_2755_){
_start:
{
lean_object* v___x_2757_; lean_object* v_traceState_2758_; lean_object* v_traces_2759_; lean_object* v___x_2760_; lean_object* v_traceState_2761_; lean_object* v_env_2762_; lean_object* v_nextMacroScope_2763_; lean_object* v_ngen_2764_; lean_object* v_auxDeclNGen_2765_; lean_object* v_cache_2766_; lean_object* v_recordedDeps_2767_; lean_object* v_messages_2768_; lean_object* v_infoState_2769_; lean_object* v_snapshotTasks_2770_; lean_object* v___x_2772_; uint8_t v_isShared_2773_; uint8_t v_isSharedCheck_2789_; 
v___x_2757_ = lean_st_ref_get(v___y_2755_);
v_traceState_2758_ = lean_ctor_get(v___x_2757_, 4);
lean_inc_ref(v_traceState_2758_);
lean_dec(v___x_2757_);
v_traces_2759_ = lean_ctor_get(v_traceState_2758_, 0);
lean_inc_ref(v_traces_2759_);
lean_dec_ref(v_traceState_2758_);
v___x_2760_ = lean_st_ref_take(v___y_2755_);
v_traceState_2761_ = lean_ctor_get(v___x_2760_, 4);
v_env_2762_ = lean_ctor_get(v___x_2760_, 0);
v_nextMacroScope_2763_ = lean_ctor_get(v___x_2760_, 1);
v_ngen_2764_ = lean_ctor_get(v___x_2760_, 2);
v_auxDeclNGen_2765_ = lean_ctor_get(v___x_2760_, 3);
v_cache_2766_ = lean_ctor_get(v___x_2760_, 5);
v_recordedDeps_2767_ = lean_ctor_get(v___x_2760_, 6);
v_messages_2768_ = lean_ctor_get(v___x_2760_, 7);
v_infoState_2769_ = lean_ctor_get(v___x_2760_, 8);
v_snapshotTasks_2770_ = lean_ctor_get(v___x_2760_, 9);
v_isSharedCheck_2789_ = !lean_is_exclusive(v___x_2760_);
if (v_isSharedCheck_2789_ == 0)
{
v___x_2772_ = v___x_2760_;
v_isShared_2773_ = v_isSharedCheck_2789_;
goto v_resetjp_2771_;
}
else
{
lean_inc(v_snapshotTasks_2770_);
lean_inc(v_infoState_2769_);
lean_inc(v_messages_2768_);
lean_inc(v_recordedDeps_2767_);
lean_inc(v_cache_2766_);
lean_inc(v_traceState_2761_);
lean_inc(v_auxDeclNGen_2765_);
lean_inc(v_ngen_2764_);
lean_inc(v_nextMacroScope_2763_);
lean_inc(v_env_2762_);
lean_dec(v___x_2760_);
v___x_2772_ = lean_box(0);
v_isShared_2773_ = v_isSharedCheck_2789_;
goto v_resetjp_2771_;
}
v_resetjp_2771_:
{
uint64_t v_tid_2774_; lean_object* v___x_2776_; uint8_t v_isShared_2777_; uint8_t v_isSharedCheck_2787_; 
v_tid_2774_ = lean_ctor_get_uint64(v_traceState_2761_, sizeof(void*)*1);
v_isSharedCheck_2787_ = !lean_is_exclusive(v_traceState_2761_);
if (v_isSharedCheck_2787_ == 0)
{
lean_object* v_unused_2788_; 
v_unused_2788_ = lean_ctor_get(v_traceState_2761_, 0);
lean_dec(v_unused_2788_);
v___x_2776_ = v_traceState_2761_;
v_isShared_2777_ = v_isSharedCheck_2787_;
goto v_resetjp_2775_;
}
else
{
lean_dec(v_traceState_2761_);
v___x_2776_ = lean_box(0);
v_isShared_2777_ = v_isSharedCheck_2787_;
goto v_resetjp_2775_;
}
v_resetjp_2775_:
{
lean_object* v___x_2778_; lean_object* v___x_2780_; 
v___x_2778_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__1);
if (v_isShared_2777_ == 0)
{
lean_ctor_set(v___x_2776_, 0, v___x_2778_);
v___x_2780_ = v___x_2776_;
goto v_reusejp_2779_;
}
else
{
lean_object* v_reuseFailAlloc_2786_; 
v_reuseFailAlloc_2786_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2786_, 0, v___x_2778_);
lean_ctor_set_uint64(v_reuseFailAlloc_2786_, sizeof(void*)*1, v_tid_2774_);
v___x_2780_ = v_reuseFailAlloc_2786_;
goto v_reusejp_2779_;
}
v_reusejp_2779_:
{
lean_object* v___x_2782_; 
if (v_isShared_2773_ == 0)
{
lean_ctor_set(v___x_2772_, 4, v___x_2780_);
v___x_2782_ = v___x_2772_;
goto v_reusejp_2781_;
}
else
{
lean_object* v_reuseFailAlloc_2785_; 
v_reuseFailAlloc_2785_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2785_, 0, v_env_2762_);
lean_ctor_set(v_reuseFailAlloc_2785_, 1, v_nextMacroScope_2763_);
lean_ctor_set(v_reuseFailAlloc_2785_, 2, v_ngen_2764_);
lean_ctor_set(v_reuseFailAlloc_2785_, 3, v_auxDeclNGen_2765_);
lean_ctor_set(v_reuseFailAlloc_2785_, 4, v___x_2780_);
lean_ctor_set(v_reuseFailAlloc_2785_, 5, v_cache_2766_);
lean_ctor_set(v_reuseFailAlloc_2785_, 6, v_recordedDeps_2767_);
lean_ctor_set(v_reuseFailAlloc_2785_, 7, v_messages_2768_);
lean_ctor_set(v_reuseFailAlloc_2785_, 8, v_infoState_2769_);
lean_ctor_set(v_reuseFailAlloc_2785_, 9, v_snapshotTasks_2770_);
v___x_2782_ = v_reuseFailAlloc_2785_;
goto v_reusejp_2781_;
}
v_reusejp_2781_:
{
lean_object* v___x_2783_; lean_object* v___x_2784_; 
v___x_2783_ = lean_st_ref_put(v___y_2755_, v___x_2782_);
v___x_2784_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2784_, 0, v_traces_2759_);
return v___x_2784_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___boxed(lean_object* v___y_2790_, lean_object* v___y_2791_){
_start:
{
lean_object* v_res_2792_; 
v_res_2792_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg(v___y_2790_);
lean_dec(v___y_2790_);
return v_res_2792_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__27(lean_object* v_x_2793_, lean_object* v_x_2794_){
_start:
{
if (!lean_is_scalar(v_x_2794_))
{
lean_object* v_key_2795_; lean_object* v_value_2796_; lean_object* v_tail_2797_; lean_object* v___x_2798_; lean_object* v___x_2799_; 
v_key_2795_ = lean_ctor_get(v_x_2794_, 0);
v_value_2796_ = lean_ctor_get(v_x_2794_, 1);
v_tail_2797_ = lean_ctor_get(v_x_2794_, 2);
lean_inc(v_value_2796_);
lean_inc(v_key_2795_);
v___x_2798_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2798_, 0, v_key_2795_);
lean_ctor_set(v___x_2798_, 1, v_value_2796_);
v___x_2799_ = lean_array_push(v_x_2793_, v___x_2798_);
v_x_2793_ = v___x_2799_;
v_x_2794_ = v_tail_2797_;
goto _start;
}
else
{
return v_x_2793_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__27___boxed(lean_object* v_x_2801_, lean_object* v_x_2802_){
_start:
{
lean_object* v_res_2803_; 
v_res_2803_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__27(v_x_2801_, v_x_2802_);
lean_dec(v_x_2802_);
return v_res_2803_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__28(lean_object* v_as_2804_, size_t v_i_2805_, size_t v_stop_2806_, lean_object* v_b_2807_){
_start:
{
uint8_t v___x_2808_; 
v___x_2808_ = lean_usize_dec_eq(v_i_2805_, v_stop_2806_);
if (v___x_2808_ == 0)
{
lean_object* v___x_2809_; lean_object* v___x_2810_; size_t v___x_2811_; size_t v___x_2812_; 
v___x_2809_ = lean_array_uget_borrowed(v_as_2804_, v_i_2805_);
v___x_2810_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__27(v_b_2807_, v___x_2809_);
v___x_2811_ = ((size_t)1ULL);
v___x_2812_ = lean_usize_add(v_i_2805_, v___x_2811_);
v_i_2805_ = v___x_2812_;
v_b_2807_ = v___x_2810_;
goto _start;
}
else
{
return v_b_2807_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__28___boxed(lean_object* v_as_2814_, lean_object* v_i_2815_, lean_object* v_stop_2816_, lean_object* v_b_2817_){
_start:
{
size_t v_i_boxed_2818_; size_t v_stop_boxed_2819_; lean_object* v_res_2820_; 
v_i_boxed_2818_ = lean_unbox_usize(v_i_2815_);
lean_dec(v_i_2815_);
v_stop_boxed_2819_ = lean_unbox_usize(v_stop_2816_);
lean_dec(v_stop_2816_);
v_res_2820_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__28(v_as_2814_, v_i_boxed_2818_, v_stop_boxed_2819_, v_b_2817_);
lean_dec_ref(v_as_2814_);
return v_res_2820_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get_x3f___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__19(lean_object* v_opts_2821_, lean_object* v_opt_2822_){
_start:
{
lean_object* v_name_2823_; lean_object* v_map_2824_; lean_object* v___x_2825_; 
v_name_2823_ = lean_ctor_get(v_opt_2822_, 0);
v_map_2824_ = lean_ctor_get(v_opts_2821_, 0);
v___x_2825_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_2824_, v_name_2823_);
if (!lean_is_scalar(v___x_2825_))
{
lean_object* v_val_2827_; lean_object* v___x_2829_; uint8_t v_isShared_2830_; uint8_t v_isSharedCheck_2836_; 
v_val_2827_ = lean_ctor_get(v___x_2825_, 0);
v_isSharedCheck_2836_ = !lean_is_exclusive(v___x_2825_);
if (v_isSharedCheck_2836_ == 0)
{
v___x_2829_ = v___x_2825_;
v_isShared_2830_ = v_isSharedCheck_2836_;
goto v_resetjp_2828_;
}
else
{
lean_inc(v_val_2827_);
lean_dec(v___x_2825_);
v___x_2829_ = lean_box(0);
v_isShared_2830_ = v_isSharedCheck_2836_;
goto v_resetjp_2828_;
}
v_resetjp_2828_:
{
if (lean_obj_tag(v_val_2827_) == 0)
{
lean_object* v_v_2831_; lean_object* v___x_2833_; 
v_v_2831_ = lean_ctor_get(v_val_2827_, 0);
lean_inc_ref(v_v_2831_);
lean_dec_ref_known(v_val_2827_, 1);
if (v_isShared_2830_ == 0)
{
lean_ctor_set(v___x_2829_, 0, v_v_2831_);
v___x_2833_ = v___x_2829_;
goto v_reusejp_2832_;
}
else
{
lean_object* v_reuseFailAlloc_2834_; 
v_reuseFailAlloc_2834_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2834_, 0, v_v_2831_);
v___x_2833_ = v_reuseFailAlloc_2834_;
goto v_reusejp_2832_;
}
v_reusejp_2832_:
{
return v___x_2833_;
}
}
else
{
lean_object* v___x_2835_; 
lean_del_object(v___x_2829_);
lean_dec(v_val_2827_);
v___x_2835_ = lean_box(0);
return v___x_2835_;
}
}
}
else
{
lean_object* v___x_2826_; 
v___x_2826_ = lean_box(0);
return v___x_2826_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get_x3f___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__19___boxed(lean_object* v_opts_2837_, lean_object* v_opt_2838_){
_start:
{
lean_object* v_res_2839_; 
v_res_2839_ = l_Lean_Option_get_x3f___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__19(v_opts_2837_, v_opt_2838_);
lean_dec_ref(v_opt_2838_);
lean_dec_ref(v_opts_2837_);
return v_res_2839_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26___redArg___lam__0(lean_object* v_x_2840_, lean_object* v_x_2841_){
_start:
{
lean_object* v_fst_2842_; lean_object* v_fst_2843_; lean_object* v_fst_2844_; lean_object* v_fst_2845_; uint8_t v___x_2846_; 
v_fst_2842_ = lean_ctor_get(v_x_2840_, 0);
v_fst_2843_ = lean_ctor_get(v_x_2841_, 0);
v_fst_2844_ = lean_ctor_get(v_fst_2842_, 0);
v_fst_2845_ = lean_ctor_get(v_fst_2843_, 0);
v___x_2846_ = lean_nat_dec_lt(v_fst_2844_, v_fst_2845_);
return v___x_2846_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26___redArg___lam__0___boxed(lean_object* v_x_2847_, lean_object* v_x_2848_){
_start:
{
uint8_t v_res_2849_; lean_object* v_r_2850_; 
v_res_2849_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26___redArg___lam__0(v_x_2847_, v_x_2848_);
lean_dec_ref(v_x_2848_);
lean_dec_ref(v_x_2847_);
v_r_2850_ = lean_box(v_res_2849_);
return v_r_2850_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26_spec__36___redArg(lean_object* v_hi_2851_, lean_object* v_pivot_2852_, lean_object* v_as_2853_, lean_object* v_i_2854_, lean_object* v_k_2855_){
_start:
{
uint8_t v___x_2856_; 
v___x_2856_ = lean_nat_dec_lt(v_k_2855_, v_hi_2851_);
if (v___x_2856_ == 0)
{
lean_object* v___x_2857_; lean_object* v___x_2858_; 
lean_dec(v_k_2855_);
v___x_2857_ = lean_array_fswap(v_as_2853_, v_i_2854_, v_hi_2851_);
v___x_2858_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2858_, 0, v_i_2854_);
lean_ctor_set(v___x_2858_, 1, v___x_2857_);
return v___x_2858_;
}
else
{
lean_object* v___x_2859_; lean_object* v_fst_2860_; lean_object* v_fst_2861_; lean_object* v_fst_2862_; lean_object* v_fst_2863_; uint8_t v___x_2864_; 
v___x_2859_ = lean_array_fget_borrowed(v_as_2853_, v_k_2855_);
v_fst_2860_ = lean_ctor_get(v___x_2859_, 0);
v_fst_2861_ = lean_ctor_get(v_pivot_2852_, 0);
v_fst_2862_ = lean_ctor_get(v_fst_2860_, 0);
v_fst_2863_ = lean_ctor_get(v_fst_2861_, 0);
v___x_2864_ = lean_nat_dec_lt(v_fst_2862_, v_fst_2863_);
if (v___x_2864_ == 0)
{
lean_object* v___x_2865_; lean_object* v___x_2866_; 
v___x_2865_ = lean_unsigned_to_nat(1u);
v___x_2866_ = lean_nat_add(v_k_2855_, v___x_2865_);
lean_dec(v_k_2855_);
v_k_2855_ = v___x_2866_;
goto _start;
}
else
{
lean_object* v___x_2868_; lean_object* v___x_2869_; lean_object* v___x_2870_; lean_object* v___x_2871_; 
v___x_2868_ = lean_array_fswap(v_as_2853_, v_i_2854_, v_k_2855_);
v___x_2869_ = lean_unsigned_to_nat(1u);
v___x_2870_ = lean_nat_add(v_i_2854_, v___x_2869_);
lean_dec(v_i_2854_);
v___x_2871_ = lean_nat_add(v_k_2855_, v___x_2869_);
lean_dec(v_k_2855_);
v_as_2853_ = v___x_2868_;
v_i_2854_ = v___x_2870_;
v_k_2855_ = v___x_2871_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26_spec__36___redArg___boxed(lean_object* v_hi_2873_, lean_object* v_pivot_2874_, lean_object* v_as_2875_, lean_object* v_i_2876_, lean_object* v_k_2877_){
_start:
{
lean_object* v_res_2878_; 
v_res_2878_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26_spec__36___redArg(v_hi_2873_, v_pivot_2874_, v_as_2875_, v_i_2876_, v_k_2877_);
lean_dec_ref(v_pivot_2874_);
lean_dec(v_hi_2873_);
return v_res_2878_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26___redArg(lean_object* v_n_2879_, lean_object* v_as_2880_, lean_object* v_lo_2881_, lean_object* v_hi_2882_){
_start:
{
lean_object* v___y_2884_; uint8_t v___x_2894_; 
v___x_2894_ = lean_nat_dec_lt(v_lo_2881_, v_hi_2882_);
if (v___x_2894_ == 0)
{
lean_dec(v_lo_2881_);
return v_as_2880_;
}
else
{
lean_object* v___x_2895_; lean_object* v___x_2896_; lean_object* v_mid_2897_; lean_object* v___y_2899_; lean_object* v___y_2905_; lean_object* v___x_2910_; lean_object* v___x_2911_; uint8_t v___x_2912_; 
v___x_2895_ = lean_nat_add(v_lo_2881_, v_hi_2882_);
v___x_2896_ = lean_unsigned_to_nat(1u);
v_mid_2897_ = lean_nat_shiftr(v___x_2895_, v___x_2896_);
lean_dec(v___x_2895_);
v___x_2910_ = lean_array_fget_borrowed(v_as_2880_, v_mid_2897_);
v___x_2911_ = lean_array_fget_borrowed(v_as_2880_, v_lo_2881_);
v___x_2912_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26___redArg___lam__0(v___x_2910_, v___x_2911_);
if (v___x_2912_ == 0)
{
v___y_2905_ = v_as_2880_;
goto v___jp_2904_;
}
else
{
lean_object* v___x_2913_; 
v___x_2913_ = lean_array_fswap(v_as_2880_, v_lo_2881_, v_mid_2897_);
v___y_2905_ = v___x_2913_;
goto v___jp_2904_;
}
v___jp_2898_:
{
lean_object* v___x_2900_; lean_object* v___x_2901_; uint8_t v___x_2902_; 
v___x_2900_ = lean_array_fget_borrowed(v___y_2899_, v_mid_2897_);
v___x_2901_ = lean_array_fget_borrowed(v___y_2899_, v_hi_2882_);
v___x_2902_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26___redArg___lam__0(v___x_2900_, v___x_2901_);
if (v___x_2902_ == 0)
{
lean_dec(v_mid_2897_);
v___y_2884_ = v___y_2899_;
goto v___jp_2883_;
}
else
{
lean_object* v___x_2903_; 
v___x_2903_ = lean_array_fswap(v___y_2899_, v_mid_2897_, v_hi_2882_);
lean_dec(v_mid_2897_);
v___y_2884_ = v___x_2903_;
goto v___jp_2883_;
}
}
v___jp_2904_:
{
lean_object* v___x_2906_; lean_object* v___x_2907_; uint8_t v___x_2908_; 
v___x_2906_ = lean_array_fget_borrowed(v___y_2905_, v_hi_2882_);
v___x_2907_ = lean_array_fget_borrowed(v___y_2905_, v_lo_2881_);
v___x_2908_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26___redArg___lam__0(v___x_2906_, v___x_2907_);
if (v___x_2908_ == 0)
{
v___y_2899_ = v___y_2905_;
goto v___jp_2898_;
}
else
{
lean_object* v___x_2909_; 
v___x_2909_ = lean_array_fswap(v___y_2905_, v_lo_2881_, v_hi_2882_);
v___y_2899_ = v___x_2909_;
goto v___jp_2898_;
}
}
}
v___jp_2883_:
{
lean_object* v_pivot_2885_; lean_object* v___x_2886_; lean_object* v_fst_2887_; lean_object* v_snd_2888_; uint8_t v___x_2889_; 
v_pivot_2885_ = lean_array_fget(v___y_2884_, v_hi_2882_);
lean_inc_n(v_lo_2881_, 2);
v___x_2886_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26_spec__36___redArg(v_hi_2882_, v_pivot_2885_, v___y_2884_, v_lo_2881_, v_lo_2881_);
lean_dec(v_pivot_2885_);
v_fst_2887_ = lean_ctor_get(v___x_2886_, 0);
lean_inc(v_fst_2887_);
v_snd_2888_ = lean_ctor_get(v___x_2886_, 1);
lean_inc(v_snd_2888_);
lean_dec_ref(v___x_2886_);
v___x_2889_ = lean_nat_dec_le(v_hi_2882_, v_fst_2887_);
if (v___x_2889_ == 0)
{
lean_object* v___x_2890_; lean_object* v___x_2891_; lean_object* v___x_2892_; 
v___x_2890_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26___redArg(v_n_2879_, v_snd_2888_, v_lo_2881_, v_fst_2887_);
v___x_2891_ = lean_unsigned_to_nat(1u);
v___x_2892_ = lean_nat_add(v_fst_2887_, v___x_2891_);
lean_dec(v_fst_2887_);
v_as_2880_ = v___x_2890_;
v_lo_2881_ = v___x_2892_;
goto _start;
}
else
{
lean_dec(v_fst_2887_);
lean_dec(v_lo_2881_);
return v_snd_2888_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26___redArg___boxed(lean_object* v_n_2914_, lean_object* v_as_2915_, lean_object* v_lo_2916_, lean_object* v_hi_2917_){
_start:
{
lean_object* v_res_2918_; 
v_res_2918_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26___redArg(v_n_2914_, v_as_2915_, v_lo_2916_, v_hi_2917_);
lean_dec(v_hi_2917_);
lean_dec(v_n_2914_);
return v_res_2918_;
}
}
static lean_object* _init_l_Lean_addTraceAsMessages___at___00main_spec__11___closed__0(void){
_start:
{
lean_object* v___x_2919_; lean_object* v___x_2920_; lean_object* v___x_2921_; 
v___x_2919_ = lean_box(0);
v___x_2920_ = lean_unsigned_to_nat(16u);
v___x_2921_ = lean_mk_array(v___x_2920_, v___x_2919_);
return v___x_2921_;
}
}
static lean_object* _init_l_Lean_addTraceAsMessages___at___00main_spec__11___closed__1(void){
_start:
{
lean_object* v___x_2922_; lean_object* v___x_2923_; lean_object* v_pos2traces_2924_; 
v___x_2922_ = lean_obj_once(&l_Lean_addTraceAsMessages___at___00main_spec__11___closed__0, &l_Lean_addTraceAsMessages___at___00main_spec__11___closed__0_once, _init_l_Lean_addTraceAsMessages___at___00main_spec__11___closed__0);
v___x_2923_ = lean_unsigned_to_nat(0u);
v_pos2traces_2924_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_pos2traces_2924_, 0, v___x_2923_);
lean_ctor_set(v_pos2traces_2924_, 1, v___x_2922_);
return v_pos2traces_2924_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___at___00main_spec__11(lean_object* v___y_2925_, lean_object* v___y_2926_){
_start:
{
lean_object* v_toCold_2931_; lean_object* v_options_2932_; lean_object* v___x_2933_; lean_object* v___x_2934_; 
v_toCold_2931_ = lean_ctor_get(v___y_2925_, 0);
v_options_2932_ = lean_ctor_get(v_toCold_2931_, 2);
v___x_2933_ = l_Lean_trace_profiler_output;
v___x_2934_ = l_Lean_Option_get_x3f___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__19(v_options_2932_, v___x_2933_);
if (!lean_is_scalar(v___x_2934_))
{
lean_dec_ref_known(v___x_2934_, 1);
goto v___jp_2928_;
}
else
{
lean_object* v___x_2935_; uint8_t v___x_2936_; 
v___x_2935_ = l_Lean_trace_profiler_serve;
v___x_2936_ = l_Lean_Option_get___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__20(v_options_2932_, v___x_2935_);
if (v___x_2936_ == 0)
{
lean_object* v___x_2937_; lean_object* v_a_2938_; lean_object* v___x_2940_; uint8_t v_isShared_2941_; uint8_t v_isSharedCheck_3000_; 
v___x_2937_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg(v___y_2926_);
v_a_2938_ = lean_ctor_get(v___x_2937_, 0);
v_isSharedCheck_3000_ = !lean_is_exclusive(v___x_2937_);
if (v_isSharedCheck_3000_ == 0)
{
v___x_2940_ = v___x_2937_;
v_isShared_2941_ = v_isSharedCheck_3000_;
goto v_resetjp_2939_;
}
else
{
lean_inc(v_a_2938_);
lean_dec(v___x_2937_);
v___x_2940_ = lean_box(0);
v_isShared_2941_ = v_isSharedCheck_3000_;
goto v_resetjp_2939_;
}
v_resetjp_2939_:
{
uint8_t v___x_2942_; 
v___x_2942_ = l_Lean_PersistentArray_isEmpty___redArg(v_a_2938_);
if (v___x_2942_ == 0)
{
lean_object* v___x_2943_; lean_object* v_pos2traces_2944_; lean_object* v___x_2945_; 
lean_del_object(v___x_2940_);
v___x_2943_ = lean_unsigned_to_nat(0u);
v_pos2traces_2944_ = lean_obj_once(&l_Lean_addTraceAsMessages___at___00main_spec__11___closed__1, &l_Lean_addTraceAsMessages___at___00main_spec__11___closed__1_once, _init_l_Lean_addTraceAsMessages___at___00main_spec__11___closed__1);
v___x_2945_ = l_Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24(v___x_2942_, v_a_2938_, v_pos2traces_2944_, v___y_2925_, v___y_2926_);
lean_dec(v_a_2938_);
if (lean_ptr_tag(v___x_2945_) == 0)
{
lean_object* v_a_2946_; lean_object* v___y_2948_; lean_object* v___y_2962_; lean_object* v___y_2963_; lean_object* v___y_2964_; lean_object* v___y_2965_; lean_object* v___y_2968_; lean_object* v___y_2969_; lean_object* v___y_2970_; lean_object* v___y_2971_; lean_object* v___y_2974_; lean_object* v_size_2980_; lean_object* v_buckets_2981_; lean_object* v___x_2982_; lean_object* v___x_2983_; uint8_t v___x_2984_; 
v_a_2946_ = lean_ctor_get(v___x_2945_, 0);
lean_inc(v_a_2946_);
lean_dec_ref_known(v___x_2945_, 1);
v_size_2980_ = lean_ctor_get(v_a_2946_, 0);
lean_inc(v_size_2980_);
v_buckets_2981_ = lean_ctor_get(v_a_2946_, 1);
lean_inc_ref(v_buckets_2981_);
lean_dec(v_a_2946_);
v___x_2982_ = lean_mk_empty_array_with_capacity(v_size_2980_);
lean_dec(v_size_2980_);
v___x_2983_ = lean_array_get_size(v_buckets_2981_);
v___x_2984_ = lean_nat_dec_lt(v___x_2943_, v___x_2983_);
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
v___jp_2947_:
{
lean_object* v___x_2949_; size_t v_sz_2950_; size_t v___x_2951_; lean_object* v___x_2952_; 
v___x_2949_ = lean_box(0);
v_sz_2950_ = lean_array_size(v___y_2948_);
v___x_2951_ = ((size_t)0ULL);
v___x_2952_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__25(v___x_2936_, v___y_2948_, v_sz_2950_, v___x_2951_, v___x_2949_, v___y_2925_, v___y_2926_);
lean_dec_ref(v___y_2948_);
if (lean_ptr_tag(v___x_2952_) == 0)
{
lean_object* v___x_2954_; uint8_t v_isShared_2955_; uint8_t v_isSharedCheck_2959_; 
v_isSharedCheck_2959_ = !lean_is_exclusive(v___x_2952_);
if (v_isSharedCheck_2959_ == 0)
{
lean_object* v_unused_2960_; 
v_unused_2960_ = lean_ctor_get(v___x_2952_, 0);
lean_dec(v_unused_2960_);
v___x_2954_ = v___x_2952_;
v_isShared_2955_ = v_isSharedCheck_2959_;
goto v_resetjp_2953_;
}
else
{
lean_dec(v___x_2952_);
v___x_2954_ = lean_box(0);
v_isShared_2955_ = v_isSharedCheck_2959_;
goto v_resetjp_2953_;
}
v_resetjp_2953_:
{
lean_object* v___x_2957_; 
if (v_isShared_2955_ == 0)
{
lean_ctor_set(v___x_2954_, 0, v___x_2949_);
v___x_2957_ = v___x_2954_;
goto v_reusejp_2956_;
}
else
{
lean_object* v_reuseFailAlloc_2958_; 
v_reuseFailAlloc_2958_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2958_, 0, v___x_2949_);
v___x_2957_ = v_reuseFailAlloc_2958_;
goto v_reusejp_2956_;
}
v_reusejp_2956_:
{
return v___x_2957_;
}
}
}
else
{
return v___x_2952_;
}
}
v___jp_2961_:
{
lean_object* v___x_2966_; 
v___x_2966_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26___redArg(v___y_2963_, v___y_2962_, v___y_2964_, v___y_2965_);
lean_dec(v___y_2965_);
lean_dec(v___y_2963_);
v___y_2948_ = v___x_2966_;
goto v___jp_2947_;
}
v___jp_2967_:
{
uint8_t v___x_2972_; 
v___x_2972_ = lean_nat_dec_le(v___y_2971_, v___y_2970_);
if (v___x_2972_ == 0)
{
lean_dec(v___y_2970_);
lean_inc(v___y_2971_);
v___y_2962_ = v___y_2969_;
v___y_2963_ = v___y_2968_;
v___y_2964_ = v___y_2971_;
v___y_2965_ = v___y_2971_;
goto v___jp_2961_;
}
else
{
v___y_2962_ = v___y_2969_;
v___y_2963_ = v___y_2968_;
v___y_2964_ = v___y_2971_;
v___y_2965_ = v___y_2970_;
goto v___jp_2961_;
}
}
v___jp_2973_:
{
lean_object* v___x_2975_; uint8_t v___x_2976_; 
v___x_2975_ = lean_array_get_size(v___y_2974_);
v___x_2976_ = lean_nat_dec_eq(v___x_2975_, v___x_2943_);
if (v___x_2976_ == 0)
{
lean_object* v___x_2977_; lean_object* v___x_2978_; uint8_t v___x_2979_; 
v___x_2977_ = lean_unsigned_to_nat(1u);
v___x_2978_ = lean_nat_sub(v___x_2975_, v___x_2977_);
v___x_2979_ = lean_nat_dec_le(v___x_2943_, v___x_2978_);
if (v___x_2979_ == 0)
{
lean_inc(v___x_2978_);
v___y_2968_ = v___x_2975_;
v___y_2969_ = v___y_2974_;
v___y_2970_ = v___x_2978_;
v___y_2971_ = v___x_2978_;
goto v___jp_2967_;
}
else
{
v___y_2968_ = v___x_2975_;
v___y_2969_ = v___y_2974_;
v___y_2970_ = v___x_2978_;
v___y_2971_ = v___x_2943_;
goto v___jp_2967_;
}
}
else
{
v___y_2948_ = v___y_2974_;
goto v___jp_2947_;
}
}
}
else
{
lean_object* v_a_2988_; lean_object* v___x_2990_; uint8_t v_isShared_2991_; uint8_t v_isSharedCheck_2995_; 
v_a_2988_ = lean_ctor_get(v___x_2945_, 0);
v_isSharedCheck_2995_ = !lean_is_exclusive(v___x_2945_);
if (v_isSharedCheck_2995_ == 0)
{
v___x_2990_ = v___x_2945_;
v_isShared_2991_ = v_isSharedCheck_2995_;
goto v_resetjp_2989_;
}
else
{
lean_inc(v_a_2988_);
lean_dec(v___x_2945_);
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
lean_dec(v_a_2938_);
v___x_2996_ = lean_box(0);
if (v_isShared_2941_ == 0)
{
lean_ctor_set(v___x_2940_, 0, v___x_2996_);
v___x_2998_ = v___x_2940_;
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
goto v___jp_2928_;
}
}
v___jp_2928_:
{
lean_object* v___x_2929_; lean_object* v___x_2930_; 
v___x_2929_ = lean_box(0);
v___x_2930_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2930_, 0, v___x_2929_);
return v___x_2930_;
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
v___x_3184_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__0);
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
lean_object* v___x_3280_; uint8_t v___x_3281_; lean_object* v___x_3282_; lean_object* v___x_3283_; lean_object* v___x_3284_; lean_object* v___x_3285_; uint8_t v___y_3287_; uint8_t v___y_3288_; lean_object* v___y_3289_; lean_object* v___y_3290_; lean_object* v___y_3291_; lean_object* v___y_3292_; lean_object* v___y_3293_; lean_object* v___y_3294_; lean_object* v___y_3295_; lean_object* v___y_3296_; lean_object* v___y_3297_; lean_object* v___y_3298_; lean_object* v___y_3299_; lean_object* v___y_3300_; lean_object* v___y_3301_; lean_object* v___y_3302_; lean_object* v___y_3303_; lean_object* v___y_3304_; lean_object* v___y_3305_; lean_object* v___y_3306_; lean_object* v___y_3307_; lean_object* v___y_3308_; uint8_t v___y_3447_; uint8_t v___y_3448_; lean_object* v___y_3449_; lean_object* v___y_3450_; lean_object* v___y_3451_; lean_object* v___y_3452_; lean_object* v___y_3453_; lean_object* v___y_3454_; lean_object* v___y_3455_; lean_object* v___y_3456_; lean_object* v_nextMacroScope_3457_; lean_object* v_ngen_3458_; lean_object* v_auxDeclNGen_3459_; lean_object* v_traceState_3460_; lean_object* v_recordedDeps_3461_; lean_object* v_messages_3462_; lean_object* v_infoState_3463_; lean_object* v_snapshotTasks_3464_; lean_object* v___y_3465_; lean_object* v___y_3466_; lean_object* v___y_3467_; lean_object* v___y_3468_; lean_object* v___y_3469_; lean_object* v___y_3470_; lean_object* v___y_3471_; lean_object* v___y_3472_; lean_object* v___y_3473_; lean_object* v___y_3474_; lean_object* v___y_3475_; lean_object* v___y_3476_; lean_object* v___y_3477_; lean_object* v___y_3478_; lean_object* v___y_3479_; lean_object* v___y_3480_; uint8_t v___y_3494_; uint8_t v___y_3495_; lean_object* v___y_3496_; lean_object* v___y_3497_; lean_object* v___y_3498_; lean_object* v___y_3499_; lean_object* v___y_3500_; lean_object* v___y_3501_; lean_object* v___y_3502_; lean_object* v___y_3503_; lean_object* v___y_3504_; lean_object* v___y_3505_; lean_object* v___y_3506_; lean_object* v___y_3507_; lean_object* v___y_3508_; lean_object* v___y_3509_; lean_object* v___y_3510_; lean_object* v___y_3511_; lean_object* v___y_3512_; lean_object* v___y_3513_; lean_object* v___y_3514_; lean_object* v___y_3515_; lean_object* v___y_3516_; uint16_t v___y_3517_; lean_object* v___y_3518_; lean_object* v_fileName_3519_; lean_object* v_fileMap_3520_; lean_object* v_currNamespace_3521_; lean_object* v_openDecls_3522_; lean_object* v_initHeartbeats_3523_; lean_object* v_maxHeartbeats_3524_; lean_object* v_quotContext_3525_; lean_object* v_currMacroScope_3526_; lean_object* v_cancelTk_x3f_3527_; lean_object* v_inheritedTraceOptions_3528_; lean_object* v_currRecDepth_3529_; lean_object* v_ref_3530_; uint8_t v_suppressElabErrors_3531_; uint8_t v_checkDeprecated_3532_; uint8_t v_isRecordingDeps_3533_; lean_object* v___y_3534_; uint8_t v___y_3557_; uint8_t v___y_3558_; lean_object* v___y_3559_; lean_object* v___y_3560_; lean_object* v___y_3561_; lean_object* v___y_3562_; lean_object* v___y_3563_; lean_object* v___y_3564_; lean_object* v___y_3565_; lean_object* v___y_3566_; lean_object* v___y_3567_; lean_object* v___y_3568_; lean_object* v___y_3569_; lean_object* v___y_3570_; lean_object* v___y_3571_; lean_object* v___y_3572_; lean_object* v___y_3573_; uint8_t v___y_3574_; lean_object* v___y_3575_; lean_object* v___y_3576_; lean_object* v___y_3577_; lean_object* v___y_3578_; lean_object* v___y_3579_; lean_object* v___y_3580_; lean_object* v___y_3581_; uint16_t v___y_3582_; lean_object* v___y_3583_; lean_object* v___x_3620_; 
v___x_3280_ = l_Lean_Compiler_compiler_inLeanIR;
v___x_3281_ = 1;
v___x_3282_ = l_Lean_Option_set___at___00main_spec__3(v_snd_3276_, v___x_3280_, v___x_3281_);
v___x_3283_ = l_Lean_maxHeartbeats;
v___x_3284_ = lean_unsigned_to_nat(0u);
v___x_3285_ = l_Lean_Option_set___at___00main_spec__5(v___x_3282_, v___x_3283_, v___x_3284_);
v___x_3620_ = lean_init_search_path();
if (lean_ptr_tag(v___x_3620_) == 0)
{
lean_object* v___x_3621_; lean_object* v___x_3622_; lean_object* v___x_3623_; lean_object* v___x_3624_; lean_object* v___x_3625_; uint8_t v___x_3626_; lean_object* v___y_3628_; lean_object* v___y_3629_; lean_object* v___y_3630_; lean_object* v___y_3631_; lean_object* v___y_3742_; lean_object* v___y_3743_; lean_object* v___y_3744_; lean_object* v___y_3745_; uint8_t v___y_3746_; lean_object* v___y_3747_; lean_object* v___y_3748_; lean_object* v___y_3749_; lean_object* v___y_3759_; lean_object* v___y_3760_; lean_object* v___y_3761_; lean_object* v___y_3762_; lean_object* v___y_3777_; lean_object* v___y_3778_; lean_object* v___y_3779_; lean_object* v___y_3780_; lean_object* v___y_3781_; lean_object* v___y_3782_; lean_object* v___y_3788_; lean_object* v___y_3789_; lean_object* v___y_3790_; lean_object* v___y_3791_; lean_object* v___y_3792_; lean_object* v___y_3799_; lean_object* v___y_3800_; uint8_t v___y_3871_; uint8_t v___x_3898_; 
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
v___x_3635_ = lean_nat_dec_lt(v___y_3630_, v___x_3634_);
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
v___x_3686_ = lean_array_fget(v_moduleData_3633_, v___y_3630_);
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
v___x_3697_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_3260_, v___x_3696_, v___x_3695_, v___y_3630_, v___x_3626_);
lean_dec(v___y_3630_);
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
lean_inc_n(v___y_3629_, 3);
v___x_3708_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3708_, 0, v___y_3629_);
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
lean_ctor_set(v___x_3720_, 4, v___y_3629_);
lean_ctor_set(v___x_3720_, 5, v___x_3253_);
lean_ctor_set(v___x_3720_, 6, v___x_3284_);
lean_ctor_set(v___x_3720_, 7, v___x_3700_);
lean_ctor_set(v___x_3720_, 8, v___y_3629_);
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
v___y_3558_ = v___x_3705_;
v___y_3559_ = v___x_3710_;
v___y_3560_ = v___y_3628_;
v___y_3561_ = v___x_3703_;
v___y_3562_ = v___x_3698_;
v___y_3563_ = v___x_3702_;
v___y_3564_ = v___x_3712_;
v___y_3565_ = v___x_3253_;
v___y_3566_ = v___x_3701_;
v___y_3567_ = v___x_3708_;
v___y_3568_ = v___x_3717_;
v___y_3569_ = v___x_3713_;
v___y_3570_ = v___x_3710_;
v___y_3571_ = v___x_3714_;
v___y_3572_ = v___x_3696_;
v___y_3573_ = v___x_3712_;
v___y_3574_ = v___x_3635_;
v___y_3575_ = v___x_3707_;
v___y_3576_ = v___x_3706_;
v___y_3577_ = v___y_3629_;
v___y_3578_ = v___x_3709_;
v___y_3579_ = v___x_3711_;
v___y_3580_ = v___x_3715_;
v___y_3581_ = v___x_3721_;
v___y_3582_ = v___x_3704_;
v___y_3583_ = v___x_3697_;
goto v___jp_3556_;
}
else
{
lean_dec_ref_known(v___x_3721_, 3);
lean_inc(v_head_3243_);
lean_inc_n(v___y_3629_, 2);
lean_inc(v___x_3717_);
v___y_3494_ = v___x_3705_;
v___y_3495_ = v___x_3635_;
v___y_3496_ = v___y_3628_;
v___y_3497_ = v___x_3710_;
v___y_3498_ = v___x_3703_;
v___y_3499_ = v___x_3702_;
v___y_3500_ = v___x_3698_;
v___y_3501_ = v___x_3701_;
v___y_3502_ = v___x_3253_;
v___y_3503_ = v___x_3712_;
v___y_3504_ = v___x_3708_;
v___y_3505_ = v___x_3717_;
v___y_3506_ = v___x_3713_;
v___y_3507_ = v___x_3710_;
v___y_3508_ = v___x_3714_;
v___y_3509_ = v___x_3696_;
v___y_3510_ = v___x_3712_;
v___y_3511_ = v___x_3707_;
v___y_3512_ = v___x_3706_;
v___y_3513_ = v___x_3709_;
v___y_3514_ = v___y_3629_;
v___y_3515_ = v___x_3711_;
v___y_3516_ = v___x_3715_;
v___y_3517_ = v___x_3704_;
v___y_3518_ = v___x_3697_;
v_fileName_3519_ = v_head_3243_;
v_fileMap_3520_ = v___x_3698_;
v_currNamespace_3521_ = v___y_3629_;
v_openDecls_3522_ = v___x_3253_;
v_initHeartbeats_3523_ = v___x_3284_;
v_maxHeartbeats_3524_ = v___x_3700_;
v_quotContext_3525_ = v___y_3629_;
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
lean_inc_n(v___y_3629_, 2);
lean_inc(v___x_3717_);
v___y_3494_ = v___x_3705_;
v___y_3495_ = v___x_3635_;
v___y_3496_ = v___y_3628_;
v___y_3497_ = v___x_3710_;
v___y_3498_ = v___x_3703_;
v___y_3499_ = v___x_3702_;
v___y_3500_ = v___x_3698_;
v___y_3501_ = v___x_3701_;
v___y_3502_ = v___x_3253_;
v___y_3503_ = v___x_3712_;
v___y_3504_ = v___x_3708_;
v___y_3505_ = v___x_3717_;
v___y_3506_ = v___x_3713_;
v___y_3507_ = v___x_3710_;
v___y_3508_ = v___x_3714_;
v___y_3509_ = v___x_3696_;
v___y_3510_ = v___x_3712_;
v___y_3511_ = v___x_3707_;
v___y_3512_ = v___x_3706_;
v___y_3513_ = v___x_3709_;
v___y_3514_ = v___y_3629_;
v___y_3515_ = v___x_3711_;
v___y_3516_ = v___x_3715_;
v___y_3517_ = v___x_3704_;
v___y_3518_ = v___x_3697_;
v_fileName_3519_ = v_head_3243_;
v_fileMap_3520_ = v___x_3698_;
v_currNamespace_3521_ = v___y_3629_;
v_openDecls_3522_ = v___x_3253_;
v_initHeartbeats_3523_ = v___x_3284_;
v_maxHeartbeats_3524_ = v___x_3700_;
v_quotContext_3525_ = v___y_3629_;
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
v___y_3558_ = v___x_3705_;
v___y_3559_ = v___x_3710_;
v___y_3560_ = v___y_3628_;
v___y_3561_ = v___x_3703_;
v___y_3562_ = v___x_3698_;
v___y_3563_ = v___x_3702_;
v___y_3564_ = v___x_3712_;
v___y_3565_ = v___x_3253_;
v___y_3566_ = v___x_3701_;
v___y_3567_ = v___x_3708_;
v___y_3568_ = v___x_3717_;
v___y_3569_ = v___x_3713_;
v___y_3570_ = v___x_3710_;
v___y_3571_ = v___x_3714_;
v___y_3572_ = v___x_3696_;
v___y_3573_ = v___x_3712_;
v___y_3574_ = v___x_3268_;
v___y_3575_ = v___x_3707_;
v___y_3576_ = v___x_3706_;
v___y_3577_ = v___y_3629_;
v___y_3578_ = v___x_3709_;
v___y_3579_ = v___x_3711_;
v___y_3580_ = v___x_3715_;
v___y_3581_ = v___x_3721_;
v___y_3582_ = v___x_3704_;
v___y_3583_ = v___x_3697_;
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
lean_ctor_set(v___x_3241_, 0, v___y_3744_);
v___x_3751_ = v___x_3241_;
goto v_reusejp_3750_;
}
else
{
lean_object* v_reuseFailAlloc_3757_; 
v_reuseFailAlloc_3757_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3757_, 0, v___y_3744_);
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
if (v___y_3746_ == 0)
{
lean_object* v___x_3754_; 
lean_inc(v___y_3745_);
lean_inc_ref(v___y_3747_);
v___x_3754_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore___redArg(v___y_3747_, v___y_3743_, v___f_3752_, v___x_3753_, v___y_3745_, v___x_3281_);
v___y_3628_ = v___y_3742_;
v___y_3629_ = v___y_3745_;
v___y_3630_ = v___y_3748_;
v___y_3631_ = v___x_3754_;
goto v___jp_3627_;
}
else
{
lean_object* v___x_3755_; lean_object* v___x_3756_; 
lean_inc_ref_n(v___y_3747_, 2);
v___x_3755_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite___redArg(v___y_3747_, v___y_3743_);
lean_dec_ref(v___y_3743_);
lean_inc(v___y_3745_);
v___x_3756_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore___redArg(v___y_3747_, v___x_3755_, v___f_3752_, v___x_3753_, v___y_3745_, v___x_3281_);
v___y_3628_ = v___y_3742_;
v___y_3629_ = v___y_3745_;
v___y_3630_ = v___y_3748_;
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
lean_inc(v___y_3760_);
v___x_3767_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_3257_, v_toEnvExtension_3764_, v___y_3762_, v_asyncMode_3765_, v___y_3760_, v___x_3268_);
v_importedEntries_3768_ = lean_ctor_get(v___x_3767_, 0);
lean_inc_ref(v_importedEntries_3768_);
v_state_3769_ = lean_ctor_get(v___x_3767_, 1);
lean_inc(v_state_3769_);
lean_dec(v___x_3767_);
v___x_3770_ = lean_array_get_borrowed(v___x_3258_, v_importedEntries_3768_, v___y_3761_);
v___x_3771_ = lean_array_get_size(v___x_3770_);
v___x_3772_ = lean_nat_dec_lt(v___x_3284_, v___x_3771_);
if (v___x_3772_ == 0)
{
v___y_3742_ = v___y_3759_;
v___y_3743_ = v___y_3762_;
v___y_3744_ = v_importedEntries_3768_;
v___y_3745_ = v___y_3760_;
v___y_3746_ = v_logWrites_3766_;
v___y_3747_ = v_toEnvExtension_3764_;
v___y_3748_ = v___y_3761_;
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
v___y_3743_ = v___y_3762_;
v___y_3744_ = v_importedEntries_3768_;
v___y_3745_ = v___y_3760_;
v___y_3746_ = v_logWrites_3766_;
v___y_3747_ = v_toEnvExtension_3764_;
v___y_3748_ = v___y_3761_;
v___y_3749_ = v___x_3775_;
goto v___jp_3741_;
}
}
v___jp_3776_:
{
uint8_t v___x_3783_; 
v___x_3783_ = lean_nat_dec_lt(v___x_3284_, v___y_3778_);
if (v___x_3783_ == 0)
{
lean_dec_ref(v___y_3779_);
lean_dec(v___y_3778_);
v___y_3759_ = v___y_3777_;
v___y_3760_ = v___y_3780_;
v___y_3761_ = v___y_3781_;
v___y_3762_ = v___y_3782_;
goto v___jp_3758_;
}
else
{
size_t v___x_3784_; size_t v___x_3785_; lean_object* v___x_3786_; 
v___x_3784_ = ((size_t)0ULL);
v___x_3785_ = lean_usize_of_nat(v___y_3778_);
lean_dec(v___y_3778_);
v___x_3786_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__19(v___y_3779_, v___x_3784_, v___x_3785_, v___y_3782_);
lean_dec_ref(v___y_3779_);
v___y_3759_ = v___y_3777_;
v___y_3760_ = v___y_3780_;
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
v___y_3778_ = v___x_3793_;
v___y_3779_ = v___y_3792_;
v___y_3780_ = v___y_3789_;
v___y_3781_ = v___y_3790_;
v___y_3782_ = v___y_3791_;
goto v___jp_3776_;
}
else
{
size_t v___x_3795_; size_t v___x_3796_; lean_object* v___x_3797_; 
v___x_3795_ = ((size_t)0ULL);
v___x_3796_ = lean_usize_of_nat(v___x_3793_);
v___x_3797_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__20(v___y_3792_, v___x_3795_, v___x_3796_, v___y_3791_);
v___y_3777_ = v___y_3788_;
v___y_3778_ = v___x_3793_;
v___y_3779_ = v___y_3792_;
v___y_3780_ = v___y_3789_;
v___y_3781_ = v___y_3790_;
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
v___y_3789_ = v___y_3799_;
v___y_3790_ = v_val_3819_;
v___y_3791_ = v_a_3814_;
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
v___y_3789_ = v___y_3799_;
v___y_3790_ = v_val_3819_;
v___y_3791_ = v_a_3814_;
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
v___x_3309_ = lean_st_ref_get(v___y_3300_);
lean_dec(v___y_3300_);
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
v___x_3344_ = l_Lean_Core_getMaxHeartbeats(v___y_3308_);
v___x_3345_ = l_Lean_OptionFlags_ofOptions(v___y_3308_);
lean_inc_ref(v___y_3306_);
lean_inc_ref(v___y_3307_);
lean_inc_ref(v___y_3303_);
lean_inc_ref(v___y_3301_);
lean_inc_ref(v___y_3304_);
lean_inc_ref(v___y_3305_);
lean_inc_ref(v___y_3297_);
lean_inc(v___y_3299_);
lean_inc_ref(v_env_3311_);
if (v_isShared_3314_ == 0)
{
lean_ctor_set(v___x_3313_, 9, v___y_3306_);
lean_ctor_set(v___x_3313_, 8, v___y_3307_);
lean_ctor_set(v___x_3313_, 7, v___y_3303_);
lean_ctor_set(v___x_3313_, 6, v___y_3301_);
lean_ctor_set(v___x_3313_, 5, v___y_3304_);
lean_ctor_set(v___x_3313_, 4, v___y_3305_);
lean_ctor_set(v___x_3313_, 3, v___y_3298_);
lean_ctor_set(v___x_3313_, 2, v___y_3297_);
lean_ctor_set(v___x_3313_, 1, v___y_3299_);
v___x_3347_ = v___x_3313_;
goto v_reusejp_3346_;
}
else
{
lean_object* v_reuseFailAlloc_3374_; 
v_reuseFailAlloc_3374_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3374_, 0, v_env_3311_);
lean_ctor_set(v_reuseFailAlloc_3374_, 1, v___y_3299_);
lean_ctor_set(v_reuseFailAlloc_3374_, 2, v___y_3297_);
lean_ctor_set(v_reuseFailAlloc_3374_, 3, v___y_3298_);
lean_ctor_set(v_reuseFailAlloc_3374_, 4, v___y_3305_);
lean_ctor_set(v_reuseFailAlloc_3374_, 5, v___y_3304_);
lean_ctor_set(v_reuseFailAlloc_3374_, 6, v___y_3301_);
lean_ctor_set(v_reuseFailAlloc_3374_, 7, v___y_3303_);
lean_ctor_set(v_reuseFailAlloc_3374_, 8, v___y_3307_);
lean_ctor_set(v_reuseFailAlloc_3374_, 9, v___y_3306_);
v___x_3347_ = v_reuseFailAlloc_3374_;
goto v_reusejp_3346_;
}
v_reusejp_3346_:
{
lean_object* v___x_3348_; lean_object* v___x_3349_; lean_object* v___x_3350_; lean_object* v___x_3351_; lean_object* v___x_3352_; lean_object* v___f_3353_; lean_object* v___x_3354_; 
v___x_3348_ = lean_box(v___x_3345_);
v___x_3349_ = lean_box(v___y_3288_);
v___x_3350_ = lean_box(v___x_3268_);
v___x_3351_ = lean_box(v___y_3287_);
v___x_3352_ = lean_box(v___x_3321_);
lean_inc_ref(v___y_3290_);
lean_inc_ref(v___y_3296_);
v___f_3353_ = lean_alloc_closure((void*)(l_main___lam__2___boxed), 20, 19);
lean_closure_set(v___f_3353_, 0, v___x_3347_);
lean_closure_set(v___f_3353_, 1, v___y_3296_);
lean_closure_set(v___f_3353_, 2, v___x_3348_);
lean_closure_set(v___f_3353_, 3, v_name_3263_);
lean_closure_set(v___f_3353_, 4, v_a_3342_);
lean_closure_set(v___f_3353_, 5, v___x_3349_);
lean_closure_set(v___f_3353_, 6, v___y_3290_);
lean_closure_set(v___f_3353_, 7, v_head_3243_);
lean_closure_set(v___f_3353_, 8, v___y_3293_);
lean_closure_set(v___f_3353_, 9, v___y_3289_);
lean_closure_set(v___f_3353_, 10, v___y_3295_);
lean_closure_set(v___f_3353_, 11, v___x_3344_);
lean_closure_set(v___f_3353_, 12, v___y_3294_);
lean_closure_set(v___f_3353_, 13, v___y_3292_);
lean_closure_set(v___f_3353_, 14, v___x_3284_);
lean_closure_set(v___f_3353_, 15, v___y_3291_);
lean_closure_set(v___f_3353_, 16, v___x_3350_);
lean_closure_set(v___f_3353_, 17, v___x_3351_);
lean_closure_set(v___f_3353_, 18, v___x_3352_);
v___x_3354_ = l_Lean_profileitIOUnsafe___redArg(v___x_3343_, v___x_3285_, v___f_3353_, v___y_3302_);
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
lean_dec(v___y_3302_);
lean_dec_ref(v___y_3298_);
lean_dec(v___y_3295_);
lean_dec(v___y_3294_);
lean_dec_ref(v___y_3293_);
lean_dec(v___y_3292_);
lean_dec(v___y_3291_);
lean_dec(v___y_3289_);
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
lean_dec(v___y_3302_);
lean_dec_ref(v___y_3298_);
lean_dec(v___y_3295_);
lean_dec(v___y_3294_);
lean_dec_ref(v___y_3293_);
lean_dec(v___y_3292_);
lean_dec(v___y_3291_);
lean_dec(v___y_3289_);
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
lean_dec(v___y_3302_);
lean_dec_ref(v___y_3298_);
lean_dec(v___y_3295_);
lean_dec(v___y_3294_);
lean_dec_ref(v___y_3293_);
lean_dec(v___y_3292_);
lean_dec(v___y_3291_);
lean_dec(v___y_3289_);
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
lean_dec(v___y_3302_);
lean_dec_ref(v___y_3298_);
lean_dec(v___y_3295_);
lean_dec(v___y_3294_);
lean_dec_ref(v___y_3293_);
lean_dec(v___y_3292_);
lean_dec(v___y_3291_);
lean_dec(v___y_3289_);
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
lean_dec(v___y_3302_);
lean_dec_ref(v___y_3298_);
lean_dec(v___y_3295_);
lean_dec(v___y_3294_);
lean_dec_ref(v___y_3293_);
lean_dec(v___y_3292_);
lean_dec(v___y_3291_);
lean_dec(v___y_3289_);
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
lean_dec(v___y_3302_);
lean_dec_ref(v___y_3298_);
lean_dec(v___y_3295_);
lean_dec(v___y_3294_);
lean_dec_ref(v___y_3293_);
lean_dec(v___y_3292_);
lean_dec(v___y_3291_);
lean_dec(v___y_3289_);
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
lean_inc_ref(v___y_3468_);
v___x_3481_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_3481_, 0, v___y_3480_);
lean_ctor_set(v___x_3481_, 1, v_nextMacroScope_3457_);
lean_ctor_set(v___x_3481_, 2, v_ngen_3458_);
lean_ctor_set(v___x_3481_, 3, v_auxDeclNGen_3459_);
lean_ctor_set(v___x_3481_, 4, v_traceState_3460_);
lean_ctor_set(v___x_3481_, 5, v___y_3468_);
lean_ctor_set(v___x_3481_, 6, v_recordedDeps_3461_);
lean_ctor_set(v___x_3481_, 7, v_messages_3462_);
lean_ctor_set(v___x_3481_, 8, v_infoState_3463_);
lean_ctor_set(v___x_3481_, 9, v_snapshotTasks_3464_);
v___x_3482_ = lean_st_ref_put(v___y_3471_, v___x_3481_);
v___x_3483_ = lean_box(0);
v_sz_3484_ = lean_array_size(v___y_3479_);
v___x_3485_ = ((size_t)0ULL);
v___x_3486_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__14(v___y_3479_, v_sz_3484_, v___x_3485_, v___x_3483_, v___y_3478_, v___y_3471_);
lean_dec_ref(v___y_3479_);
if (lean_ptr_tag(v___x_3486_) == 0)
{
lean_dec_ref_known(v___x_3486_, 1);
lean_dec_ref(v___y_3478_);
lean_dec(v___y_3471_);
v___y_3287_ = v___y_3448_;
v___y_3288_ = v___y_3447_;
v___y_3289_ = v___y_3450_;
v___y_3290_ = v___y_3449_;
v___y_3291_ = v___y_3451_;
v___y_3292_ = v___y_3453_;
v___y_3293_ = v___y_3452_;
v___y_3294_ = v___y_3456_;
v___y_3295_ = v___y_3455_;
v___y_3296_ = v___y_3454_;
v___y_3297_ = v___y_3472_;
v___y_3298_ = v___y_3465_;
v___y_3299_ = v___y_3473_;
v___y_3300_ = v___y_3466_;
v___y_3301_ = v___y_3467_;
v___y_3302_ = v___y_3475_;
v___y_3303_ = v___y_3469_;
v___y_3304_ = v___y_3468_;
v___y_3305_ = v___y_3474_;
v___y_3306_ = v___y_3476_;
v___y_3307_ = v___y_3477_;
v___y_3308_ = v___y_3470_;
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
v___x_3490_ = l_Lean_logError___at___00main_spec__15(v___x_3489_, v___y_3478_, v___y_3471_);
lean_dec(v___y_3471_);
lean_dec_ref(v___y_3478_);
if (lean_ptr_tag(v___x_3490_) == 0)
{
lean_dec_ref_known(v___x_3490_, 1);
v___y_3287_ = v___y_3448_;
v___y_3288_ = v___y_3447_;
v___y_3289_ = v___y_3450_;
v___y_3290_ = v___y_3449_;
v___y_3291_ = v___y_3451_;
v___y_3292_ = v___y_3453_;
v___y_3293_ = v___y_3452_;
v___y_3294_ = v___y_3456_;
v___y_3295_ = v___y_3455_;
v___y_3296_ = v___y_3454_;
v___y_3297_ = v___y_3472_;
v___y_3298_ = v___y_3465_;
v___y_3299_ = v___y_3473_;
v___y_3300_ = v___y_3466_;
v___y_3301_ = v___y_3467_;
v___y_3302_ = v___y_3475_;
v___y_3303_ = v___y_3469_;
v___y_3304_ = v___y_3468_;
v___y_3305_ = v___y_3474_;
v___y_3306_ = v___y_3476_;
v___y_3307_ = v___y_3477_;
v___y_3308_ = v___y_3470_;
goto v___jp_3286_;
}
else
{
lean_object* v___x_3491_; lean_object* v___x_3492_; 
lean_dec_ref_known(v___x_3490_, 1);
lean_dec(v___y_3475_);
lean_dec(v___y_3466_);
lean_dec_ref(v___y_3465_);
lean_dec(v___y_3456_);
lean_dec(v___y_3455_);
lean_dec(v___y_3453_);
lean_dec_ref(v___y_3452_);
lean_dec(v___y_3451_);
lean_dec(v___y_3450_);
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
lean_dec_ref(v___y_3478_);
lean_dec(v___y_3471_);
v___y_3287_ = v___y_3448_;
v___y_3288_ = v___y_3447_;
v___y_3289_ = v___y_3450_;
v___y_3290_ = v___y_3449_;
v___y_3291_ = v___y_3451_;
v___y_3292_ = v___y_3453_;
v___y_3293_ = v___y_3452_;
v___y_3294_ = v___y_3456_;
v___y_3295_ = v___y_3455_;
v___y_3296_ = v___y_3454_;
v___y_3297_ = v___y_3472_;
v___y_3298_ = v___y_3465_;
v___y_3299_ = v___y_3473_;
v___y_3300_ = v___y_3466_;
v___y_3301_ = v___y_3467_;
v___y_3302_ = v___y_3475_;
v___y_3303_ = v___y_3469_;
v___y_3304_ = v___y_3468_;
v___y_3305_ = v___y_3474_;
v___y_3306_ = v___y_3476_;
v___y_3307_ = v___y_3477_;
v___y_3308_ = v___y_3470_;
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
v___x_3549_ = lean_array_get_size(v___y_3518_);
v___x_3550_ = lean_nat_dec_lt(v___x_3284_, v___x_3549_);
if (v___x_3550_ == 0)
{
lean_object* v___x_3551_; 
lean_inc_ref(v___y_3509_);
v___x_3551_ = l_Lean_SimplePersistentEnvExtension_setState___redArg(v___y_3509_, v_env_3540_, v___x_3259_);
v___y_3447_ = v___y_3495_;
v___y_3448_ = v___y_3494_;
v___y_3449_ = v___y_3497_;
v___y_3450_ = v___y_3496_;
v___y_3451_ = v___y_3498_;
v___y_3452_ = v___y_3500_;
v___y_3453_ = v___y_3499_;
v___y_3454_ = v___y_3503_;
v___y_3455_ = v___y_3502_;
v___y_3456_ = v___y_3501_;
v_nextMacroScope_3457_ = v_nextMacroScope_3541_;
v_ngen_3458_ = v_ngen_3542_;
v_auxDeclNGen_3459_ = v_auxDeclNGen_3543_;
v_traceState_3460_ = v_traceState_3544_;
v_recordedDeps_3461_ = v_recordedDeps_3545_;
v_messages_3462_ = v_messages_3546_;
v_infoState_3463_ = v_infoState_3547_;
v_snapshotTasks_3464_ = v_snapshotTasks_3548_;
v___y_3465_ = v___y_3504_;
v___y_3466_ = v___y_3505_;
v___y_3467_ = v___y_3506_;
v___y_3468_ = v___y_3507_;
v___y_3469_ = v___y_3508_;
v___y_3470_ = v___y_3510_;
v___y_3471_ = v___y_3534_;
v___y_3472_ = v___y_3511_;
v___y_3473_ = v___y_3512_;
v___y_3474_ = v___y_3513_;
v___y_3475_ = v___y_3514_;
v___y_3476_ = v___y_3515_;
v___y_3477_ = v___y_3516_;
v___y_3478_ = v___x_3538_;
v___y_3479_ = v___y_3518_;
v___y_3480_ = v___x_3551_;
goto v___jp_3446_;
}
else
{
size_t v___x_3552_; size_t v___x_3553_; lean_object* v___x_3554_; lean_object* v___x_3555_; 
v___x_3552_ = ((size_t)0ULL);
v___x_3553_ = lean_usize_of_nat(v___x_3549_);
v___x_3554_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__16(v___y_3518_, v___x_3552_, v___x_3553_, v___x_3259_);
lean_inc_ref(v___y_3509_);
v___x_3555_ = l_Lean_SimplePersistentEnvExtension_setState___redArg(v___y_3509_, v_env_3540_, v___x_3554_);
v___y_3447_ = v___y_3495_;
v___y_3448_ = v___y_3494_;
v___y_3449_ = v___y_3497_;
v___y_3450_ = v___y_3496_;
v___y_3451_ = v___y_3498_;
v___y_3452_ = v___y_3500_;
v___y_3453_ = v___y_3499_;
v___y_3454_ = v___y_3503_;
v___y_3455_ = v___y_3502_;
v___y_3456_ = v___y_3501_;
v_nextMacroScope_3457_ = v_nextMacroScope_3541_;
v_ngen_3458_ = v_ngen_3542_;
v_auxDeclNGen_3459_ = v_auxDeclNGen_3543_;
v_traceState_3460_ = v_traceState_3544_;
v_recordedDeps_3461_ = v_recordedDeps_3545_;
v_messages_3462_ = v_messages_3546_;
v_infoState_3463_ = v_infoState_3547_;
v_snapshotTasks_3464_ = v_snapshotTasks_3548_;
v___y_3465_ = v___y_3504_;
v___y_3466_ = v___y_3505_;
v___y_3467_ = v___y_3506_;
v___y_3468_ = v___y_3507_;
v___y_3469_ = v___y_3508_;
v___y_3470_ = v___y_3510_;
v___y_3471_ = v___y_3534_;
v___y_3472_ = v___y_3511_;
v___y_3473_ = v___y_3512_;
v___y_3474_ = v___y_3513_;
v___y_3475_ = v___y_3514_;
v___y_3476_ = v___y_3515_;
v___y_3477_ = v___y_3516_;
v___y_3478_ = v___x_3538_;
v___y_3479_ = v___y_3518_;
v___y_3480_ = v___x_3555_;
goto v___jp_3446_;
}
}
v___jp_3556_:
{
lean_object* v___x_3584_; lean_object* v_env_3585_; lean_object* v_nextMacroScope_3586_; lean_object* v_ngen_3587_; lean_object* v_auxDeclNGen_3588_; lean_object* v_traceState_3589_; lean_object* v_recordedDeps_3590_; lean_object* v_messages_3591_; lean_object* v_infoState_3592_; lean_object* v_snapshotTasks_3593_; lean_object* v___x_3595_; uint8_t v_isShared_3596_; uint8_t v_isSharedCheck_3618_; 
v___x_3584_ = lean_st_ref_take(v___y_3568_);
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
v___x_3597_ = l_Lean_Kernel_enableDiag(v_env_3585_, v___y_3574_);
lean_inc_ref(v___y_3570_);
if (v_isShared_3596_ == 0)
{
lean_ctor_set(v___x_3595_, 5, v___y_3570_);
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
lean_ctor_set(v_reuseFailAlloc_3617_, 5, v___y_3570_);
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
v___x_3600_ = lean_st_ref_put(v___y_3568_, v___x_3599_);
v_toCold_3601_ = lean_ctor_get(v___y_3581_, 0);
lean_inc_ref(v_toCold_3601_);
v_currRecDepth_3602_ = lean_ctor_get(v___y_3581_, 1);
lean_inc(v_currRecDepth_3602_);
v_ref_3603_ = lean_ctor_get(v___y_3581_, 2);
lean_inc(v_ref_3603_);
v_suppressElabErrors_3604_ = lean_ctor_get_uint8(v___y_3581_, sizeof(void*)*3 + 2);
v_checkDeprecated_3605_ = lean_ctor_get_uint8(v___y_3581_, sizeof(void*)*3 + 3);
v_isRecordingDeps_3606_ = lean_ctor_get_uint8(v___y_3581_, sizeof(void*)*3 + 4);
lean_dec_ref(v___y_3581_);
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
lean_inc(v___y_3568_);
v___y_3494_ = v___y_3558_;
v___y_3495_ = v___y_3557_;
v___y_3496_ = v___y_3560_;
v___y_3497_ = v___y_3559_;
v___y_3498_ = v___y_3561_;
v___y_3499_ = v___y_3563_;
v___y_3500_ = v___y_3562_;
v___y_3501_ = v___y_3566_;
v___y_3502_ = v___y_3565_;
v___y_3503_ = v___y_3564_;
v___y_3504_ = v___y_3567_;
v___y_3505_ = v___y_3568_;
v___y_3506_ = v___y_3569_;
v___y_3507_ = v___y_3570_;
v___y_3508_ = v___y_3571_;
v___y_3509_ = v___y_3572_;
v___y_3510_ = v___y_3573_;
v___y_3511_ = v___y_3575_;
v___y_3512_ = v___y_3576_;
v___y_3513_ = v___y_3578_;
v___y_3514_ = v___y_3577_;
v___y_3515_ = v___y_3579_;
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
v___y_3534_ = v___y_3568_;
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26(lean_object* v_n_3982_, lean_object* v_as_3983_, lean_object* v_lo_3984_, lean_object* v_hi_3985_, lean_object* v_w_3986_, lean_object* v_hlo_3987_, lean_object* v_hhi_3988_){
_start:
{
lean_object* v___x_3989_; 
v___x_3989_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26___redArg(v_n_3982_, v_as_3983_, v_lo_3984_, v_hi_3985_);
return v___x_3989_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26___boxed(lean_object* v_n_3990_, lean_object* v_as_3991_, lean_object* v_lo_3992_, lean_object* v_hi_3993_, lean_object* v_w_3994_, lean_object* v_hlo_3995_, lean_object* v_hhi_3996_){
_start:
{
lean_object* v_res_3997_; 
v_res_3997_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26(v_n_3990_, v_as_3991_, v_lo_3992_, v_hi_3993_, v_w_3994_, v_hlo_3995_, v_hhi_3996_);
lean_dec(v_hi_3993_);
lean_dec(v_n_3990_);
return v_res_3997_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38(lean_object* v_00_u03b2_3998_, lean_object* v_x_3999_, size_t v_x_4000_, size_t v_x_4001_, lean_object* v_x_4002_, lean_object* v_x_4003_){
_start:
{
lean_object* v___x_4004_; 
v___x_4004_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38___redArg(v_x_3999_, v_x_4000_, v_x_4001_, v_x_4002_, v_x_4003_);
return v___x_4004_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38___boxed(lean_object* v_00_u03b2_4005_, lean_object* v_x_4006_, lean_object* v_x_4007_, lean_object* v_x_4008_, lean_object* v_x_4009_, lean_object* v_x_4010_){
_start:
{
size_t v_x_39782__boxed_4011_; size_t v_x_39783__boxed_4012_; lean_object* v_res_4013_; 
v_x_39782__boxed_4011_ = lean_unbox_usize(v_x_4007_);
lean_dec(v_x_4007_);
v_x_39783__boxed_4012_ = lean_unbox_usize(v_x_4008_);
lean_dec(v_x_4008_);
v_res_4013_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38(v_00_u03b2_4005_, v_x_4006_, v_x_39782__boxed_4011_, v_x_39783__boxed_4012_, v_x_4009_, v_x_4010_);
return v_res_4013_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22_spec__26(lean_object* v_00_u03b2_4014_, lean_object* v_a_4015_, lean_object* v_fallback_4016_, lean_object* v_x_4017_){
_start:
{
lean_object* v___x_4018_; 
v___x_4018_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22_spec__26___redArg(v_a_4015_, v_fallback_4016_, v_x_4017_);
return v___x_4018_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22_spec__26___boxed(lean_object* v_00_u03b2_4019_, lean_object* v_a_4020_, lean_object* v_fallback_4021_, lean_object* v_x_4022_){
_start:
{
lean_object* v_res_4023_; 
v_res_4023_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22_spec__26(v_00_u03b2_4019_, v_a_4020_, v_fallback_4021_, v_x_4022_);
lean_dec(v_x_4022_);
lean_dec(v_fallback_4021_);
lean_dec_ref(v_a_4020_);
return v_res_4023_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__28(lean_object* v_00_u03b2_4024_, lean_object* v_a_4025_, lean_object* v_x_4026_){
_start:
{
uint8_t v___x_4027_; 
v___x_4027_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__28___redArg(v_a_4025_, v_x_4026_);
return v___x_4027_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__28___boxed(lean_object* v_00_u03b2_4028_, lean_object* v_a_4029_, lean_object* v_x_4030_){
_start:
{
uint8_t v_res_4031_; lean_object* v_r_4032_; 
v_res_4031_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__28(v_00_u03b2_4028_, v_a_4029_, v_x_4030_);
lean_dec(v_x_4030_);
lean_dec_ref(v_a_4029_);
v_r_4032_ = lean_box(v_res_4031_);
return v_r_4032_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29(lean_object* v_00_u03b2_4033_, lean_object* v_data_4034_){
_start:
{
lean_object* v___x_4035_; 
v___x_4035_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29___redArg(v_data_4034_);
return v___x_4035_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__30(lean_object* v_00_u03b2_4036_, lean_object* v_a_4037_, lean_object* v_b_4038_, lean_object* v_x_4039_){
_start:
{
lean_object* v___x_4040_; 
v___x_4040_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__30___redArg(v_a_4037_, v_b_4038_, v_x_4039_);
return v___x_4040_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26_spec__36(lean_object* v_n_4041_, lean_object* v_lo_4042_, lean_object* v_hi_4043_, lean_object* v_hhi_4044_, lean_object* v_pivot_4045_, lean_object* v_as_4046_, lean_object* v_i_4047_, lean_object* v_k_4048_, lean_object* v_ilo_4049_, lean_object* v_ik_4050_, lean_object* v_w_4051_){
_start:
{
lean_object* v___x_4052_; 
v___x_4052_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26_spec__36___redArg(v_hi_4043_, v_pivot_4045_, v_as_4046_, v_i_4047_, v_k_4048_);
return v___x_4052_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26_spec__36___boxed(lean_object* v_n_4053_, lean_object* v_lo_4054_, lean_object* v_hi_4055_, lean_object* v_hhi_4056_, lean_object* v_pivot_4057_, lean_object* v_as_4058_, lean_object* v_i_4059_, lean_object* v_k_4060_, lean_object* v_ilo_4061_, lean_object* v_ik_4062_, lean_object* v_w_4063_){
_start:
{
lean_object* v_res_4064_; 
v_res_4064_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26_spec__36(v_n_4053_, v_lo_4054_, v_hi_4055_, v_hhi_4056_, v_pivot_4057_, v_as_4058_, v_i_4059_, v_k_4060_, v_ilo_4061_, v_ik_4062_, v_w_4063_);
lean_dec_ref(v_pivot_4057_);
lean_dec(v_hi_4055_);
lean_dec(v_lo_4054_);
lean_dec(v_n_4053_);
return v_res_4064_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32_spec__45(lean_object* v_as_4065_, size_t v_sz_4066_, size_t v_i_4067_, lean_object* v_b_4068_, lean_object* v___y_4069_, lean_object* v___y_4070_){
_start:
{
lean_object* v___x_4072_; 
v___x_4072_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32_spec__45___redArg(v_as_4065_, v_sz_4066_, v_i_4067_, v_b_4068_, v___y_4069_);
return v___x_4072_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32_spec__45___boxed(lean_object* v_as_4073_, lean_object* v_sz_4074_, lean_object* v_i_4075_, lean_object* v_b_4076_, lean_object* v___y_4077_, lean_object* v___y_4078_, lean_object* v___y_4079_){
_start:
{
size_t v_sz_boxed_4080_; size_t v_i_boxed_4081_; lean_object* v_res_4082_; 
v_sz_boxed_4080_ = lean_unbox_usize(v_sz_4074_);
lean_dec(v_sz_4074_);
v_i_boxed_4081_ = lean_unbox_usize(v_i_4075_);
lean_dec(v_i_4075_);
v_res_4082_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32_spec__45(v_as_4073_, v_sz_boxed_4080_, v_i_boxed_4081_, v_b_4076_, v___y_4077_, v___y_4078_);
lean_dec(v___y_4078_);
lean_dec_ref(v___y_4077_);
lean_dec_ref(v_as_4073_);
return v_res_4082_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__53(lean_object* v_00_u03b2_4083_, lean_object* v_n_4084_, lean_object* v_k_4085_, lean_object* v_v_4086_){
_start:
{
lean_object* v___x_4087_; 
v___x_4087_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__53___redArg(v_n_4084_, v_k_4085_, v_v_4086_);
return v___x_4087_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__54(lean_object* v_00_u03b2_4088_, size_t v_depth_4089_, lean_object* v_keys_4090_, lean_object* v_vals_4091_, lean_object* v_heq_4092_, lean_object* v_i_4093_, lean_object* v_entries_4094_){
_start:
{
lean_object* v___x_4095_; 
v___x_4095_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__54___redArg(v_depth_4089_, v_keys_4090_, v_vals_4091_, v_i_4093_, v_entries_4094_);
return v___x_4095_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__54___boxed(lean_object* v_00_u03b2_4096_, lean_object* v_depth_4097_, lean_object* v_keys_4098_, lean_object* v_vals_4099_, lean_object* v_heq_4100_, lean_object* v_i_4101_, lean_object* v_entries_4102_){
_start:
{
size_t v_depth_boxed_4103_; lean_object* v_res_4104_; 
v_depth_boxed_4103_ = lean_unbox_usize(v_depth_4097_);
lean_dec(v_depth_4097_);
v_res_4104_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__54(v_00_u03b2_4096_, v_depth_boxed_4103_, v_keys_4098_, v_vals_4099_, v_heq_4100_, v_i_4101_, v_entries_4102_);
lean_dec_ref(v_vals_4099_);
lean_dec_ref(v_keys_4098_);
return v_res_4104_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29_spec__41(lean_object* v_00_u03b2_4105_, lean_object* v_i_4106_, lean_object* v_source_4107_, lean_object* v_target_4108_){
_start:
{
lean_object* v___x_4109_; 
v___x_4109_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29_spec__41___redArg(v_i_4106_, v_source_4107_, v_target_4108_);
return v___x_4109_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33_spec__48(uint8_t v___x_4110_, lean_object* v_as_4111_, size_t v_sz_4112_, size_t v_i_4113_, lean_object* v_b_4114_, lean_object* v___y_4115_, lean_object* v___y_4116_){
_start:
{
lean_object* v___x_4118_; 
v___x_4118_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33_spec__48___redArg(v___x_4110_, v_as_4111_, v_sz_4112_, v_i_4113_, v_b_4114_, v___y_4115_);
return v___x_4118_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33_spec__48___boxed(lean_object* v___x_4119_, lean_object* v_as_4120_, lean_object* v_sz_4121_, lean_object* v_i_4122_, lean_object* v_b_4123_, lean_object* v___y_4124_, lean_object* v___y_4125_, lean_object* v___y_4126_){
_start:
{
uint8_t v___x_39833__boxed_4127_; size_t v_sz_boxed_4128_; size_t v_i_boxed_4129_; lean_object* v_res_4130_; 
v___x_39833__boxed_4127_ = lean_unbox(v___x_4119_);
v_sz_boxed_4128_ = lean_unbox_usize(v_sz_4121_);
lean_dec(v_sz_4121_);
v_i_boxed_4129_ = lean_unbox_usize(v_i_4122_);
lean_dec(v_i_4122_);
v_res_4130_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33_spec__48(v___x_39833__boxed_4127_, v_as_4120_, v_sz_boxed_4128_, v_i_boxed_4129_, v_b_4123_, v___y_4124_, v___y_4125_);
lean_dec(v___y_4125_);
lean_dec_ref(v___y_4124_);
lean_dec_ref(v_as_4120_);
return v_res_4130_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__43_spec__57(lean_object* v_as_4131_, size_t v_sz_4132_, size_t v_i_4133_, lean_object* v_b_4134_, lean_object* v___y_4135_, lean_object* v___y_4136_){
_start:
{
lean_object* v___x_4138_; 
v___x_4138_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__43_spec__57___redArg(v_as_4131_, v_sz_4132_, v_i_4133_, v_b_4134_, v___y_4135_);
return v___x_4138_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__43_spec__57___boxed(lean_object* v_as_4139_, lean_object* v_sz_4140_, lean_object* v_i_4141_, lean_object* v_b_4142_, lean_object* v___y_4143_, lean_object* v___y_4144_, lean_object* v___y_4145_){
_start:
{
size_t v_sz_boxed_4146_; size_t v_i_boxed_4147_; lean_object* v_res_4148_; 
v_sz_boxed_4146_ = lean_unbox_usize(v_sz_4140_);
lean_dec(v_sz_4140_);
v_i_boxed_4147_ = lean_unbox_usize(v_i_4141_);
lean_dec(v_i_4141_);
v_res_4148_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__43_spec__57(v_as_4139_, v_sz_boxed_4146_, v_i_boxed_4147_, v_b_4142_, v___y_4143_, v___y_4144_);
lean_dec(v___y_4144_);
lean_dec_ref(v___y_4143_);
lean_dec_ref(v_as_4139_);
return v_res_4148_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__53_spec__65(lean_object* v_00_u03b2_4149_, lean_object* v_x_4150_, lean_object* v_x_4151_, lean_object* v_x_4152_, lean_object* v_x_4153_){
_start:
{
lean_object* v___x_4154_; 
v___x_4154_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__53_spec__65___redArg(v_x_4150_, v_x_4151_, v_x_4152_, v_x_4153_);
return v___x_4154_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29_spec__41_spec__51(lean_object* v_00_u03b2_4155_, lean_object* v_x_4156_, lean_object* v_x_4157_){
_start:
{
lean_object* v___x_4158_; 
v___x_4158_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29_spec__41_spec__51___redArg(v_x_4156_, v_x_4157_);
return v___x_4158_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56(uint8_t v___x_4159_, lean_object* v_as_4160_, size_t v_sz_4161_, size_t v_i_4162_, lean_object* v_b_4163_, lean_object* v___y_4164_, lean_object* v___y_4165_){
_start:
{
lean_object* v___x_4167_; 
v___x_4167_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56___redArg(v___x_4159_, v_as_4160_, v_sz_4161_, v_i_4162_, v_b_4163_, v___y_4164_);
return v___x_4167_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56___boxed(lean_object* v___x_4168_, lean_object* v_as_4169_, lean_object* v_sz_4170_, lean_object* v_i_4171_, lean_object* v_b_4172_, lean_object* v___y_4173_, lean_object* v___y_4174_, lean_object* v___y_4175_){
_start:
{
uint8_t v___x_39874__boxed_4176_; size_t v_sz_boxed_4177_; size_t v_i_boxed_4178_; lean_object* v_res_4179_; 
v___x_39874__boxed_4176_ = lean_unbox(v___x_4168_);
v_sz_boxed_4177_ = lean_unbox_usize(v_sz_4170_);
lean_dec(v_sz_4170_);
v_i_boxed_4178_ = lean_unbox_usize(v_i_4171_);
lean_dec(v_i_4171_);
v_res_4179_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56(v___x_39874__boxed_4176_, v_as_4169_, v_sz_boxed_4177_, v_i_boxed_4178_, v_b_4172_, v___y_4173_, v___y_4174_);
lean_dec(v___y_4174_);
lean_dec_ref(v___y_4173_);
lean_dec_ref(v_as_4169_);
return v_res_4179_;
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
