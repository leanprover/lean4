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
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getTailPos_x3f(lean_object*, uint8_t);
lean_object* l_Lean_Syntax_getPos_x3f(lean_object*, uint8_t);
double lean_float_of_nat(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
extern lean_object* l_Lean_MessageData_nil;
lean_object* l_Lean_Elab_mkMessageCore(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_MessageLog_add(lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
uint8_t l_Lean_MessageData_hasTag(lean_object*, lean_object*);
lean_object* lean_array_fswap(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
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
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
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
lean_object* l_Lean_FileMap_toPosition(lean_object*, lean_object*);
uint8_t l_Lean_instBEqMessageSeverity_beq(uint8_t, uint8_t);
extern lean_object* l_Lean_warningAsError;
uint8_t l_Lean_MessageData_hasSyntheticSorry(lean_object*);
extern lean_object* l_Lean_firstFrontendMacroScope;
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_instInhabitedError;
lean_object* l_instInhabitedEIO___aux__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
size_t lean_usize_mul(size_t, size_t);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
lean_object* lean_get_stdout();
lean_object* l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___redArg();
extern lean_object* l_Lean_instInhabitedClassState_default;
extern lean_object* l_Lean_Meta_Match_Extension_instInhabitedState;
lean_object* l_Lean_PersistentHashMap_instInhabited___redArg();
lean_object* l_Lean_instInhabitedPersistentEnvExtensionState___redArg(lean_object*);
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
extern lean_object* l_Lean_Options_empty;
extern lean_object* l_Lean_NameSet_empty;
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite___redArg(lean_object*, lean_object*);
extern lean_object* l_Lean_IR_declMapExt;
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_IR_Decl_name(lean_object*);
uint8_t l_Lean_isExtern(lean_object*, lean_object*);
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
uint8_t l_Lean_instOrdOLeanLevel_ord(uint8_t, uint8_t);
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
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__25___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static double l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__25___closed__0;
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
static const lean_ctor_object l_main___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_main___closed__8 = (const lean_object*)&l_main___closed__8_value;
static const lean_string_object l_main___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "sig"};
static const lean_object* l_main___closed__9 = (const lean_object*)&l_main___closed__9_value;
static const lean_string_object l_main___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "ir"};
static const lean_object* l_main___closed__10 = (const lean_object*)&l_main___closed__10_value;
static const lean_ctor_object l_main___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_main___closed__10_value),LEAN_SCALAR_PTR_LITERAL(157, 0, 67, 166, 172, 92, 38, 85)}};
static const lean_object* l_main___closed__11 = (const lean_object*)&l_main___closed__11_value;
static const lean_string_object l_main___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "C code generation"};
static const lean_object* l_main___closed__12 = (const lean_object*)&l_main___closed__12_value;
static const lean_string_object l_main___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "failed to create '"};
static const lean_object* l_main___closed__13 = (const lean_object*)&l_main___closed__13_value;
static const lean_string_object l_main___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "LeanIR"};
static const lean_object* l_main___closed__14 = (const lean_object*)&l_main___closed__14_value;
static const lean_string_object l_main___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "main"};
static const lean_object* l_main___closed__15 = (const lean_object*)&l_main___closed__15_value;
static const lean_string_object l_main___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_main___closed__16 = (const lean_object*)&l_main___closed__16_value;
static lean_once_cell_t l_main___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_main___closed__17;
static const lean_string_object l_main___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "import"};
static const lean_object* l_main___closed__18 = (const lean_object*)&l_main___closed__18_value;
static lean_once_cell_t l_main___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_main___closed__19;
static lean_once_cell_t l_main___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_main___closed__20;
static const lean_string_object l_main___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "_uniq"};
static const lean_object* l_main___closed__21 = (const lean_object*)&l_main___closed__21_value;
static const lean_ctor_object l_main___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_main___closed__21_value),LEAN_SCALAR_PTR_LITERAL(237, 141, 162, 170, 202, 74, 55, 55)}};
static const lean_object* l_main___closed__22 = (const lean_object*)&l_main___closed__22_value;
static const lean_ctor_object l_main___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_main___closed__22_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_main___closed__23 = (const lean_object*)&l_main___closed__23_value;
static lean_once_cell_t l_main___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_main___closed__24;
static lean_once_cell_t l_main___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_main___closed__25;
static lean_once_cell_t l_main___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_main___closed__26;
static const lean_array_object l_main___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_main___closed__27 = (const lean_object*)&l_main___closed__27_value;
static lean_once_cell_t l_main___closed__28_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_main___closed__28;
static lean_once_cell_t l_main___closed__29_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_main___closed__29;
static lean_once_cell_t l_main___closed__30_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_main___closed__30;
static const lean_array_object l_main___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_main___closed__31 = (const lean_object*)&l_main___closed__31_value;
static const lean_string_object l_main___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "module '"};
static const lean_object* l_main___closed__32 = (const lean_object*)&l_main___closed__32_value;
static const lean_string_object l_main___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "' not found"};
static const lean_object* l_main___closed__33 = (const lean_object*)&l_main___closed__33_value;
static lean_once_cell_t l_main___closed__34_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t l_main___closed__34;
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
if (lean_obj_tag(v___x_5_) == 0)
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
if (lean_obj_tag(v___x_118_) == 0)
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
if (lean_obj_tag(v___x_258_) == 0)
{
lean_object* v_startInclusive_259_; lean_object* v_endExclusive_260_; lean_object* v___x_261_; 
v_startInclusive_259_ = lean_ctor_get(v_val_199_, 1);
v_endExclusive_260_ = lean_ctor_get(v_val_199_, 2);
v___x_261_ = lean_nat_sub(v_endExclusive_260_, v_startInclusive_259_);
v___y_204_ = v___x_261_;
goto v___jp_203_;
}
else
{
lean_object* v_val_262_; 
v_val_262_ = lean_ctor_get(v___x_258_, 0);
lean_inc(v_val_262_);
lean_dec_ref_known(v___x_258_, 1);
v___y_204_ = v_val_262_;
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
if (lean_obj_tag(v___x_221_) == 0)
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
lean_inc_ref(v_env_297_);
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
if (lean_obj_tag(v___x_310_) == 0)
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
uint8_t v___x_37960__boxed_343_; lean_object* v_res_344_; 
v___x_37960__boxed_343_ = lean_unbox(v___x_338_);
v_res_344_ = l_main___elam__0___redArg(v___x_337_, v___x_37960__boxed_343_, v_inst_339_, v_ext_340_, v_env_341_);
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
uint8_t v___x_38040__boxed_364_; lean_object* v_res_365_; 
v___x_38040__boxed_364_ = lean_unbox(v___x_356_);
v_res_365_ = l_main___elam__0(v___x_355_, v___x_38040__boxed_364_, v_00_u03b1_357_, v_00_u03b2_358_, v_00_u03c3_359_, v_inst_360_, v_ext_361_, v_env_362_);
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
lean_object* v___x_370_; lean_object* v___x_20148__overap_371_; lean_object* v___x_372_; 
v___x_370_ = lean_obj_once(&l_panic___at___00main_spec__7___closed__0, &l_panic___at___00main_spec__7___closed__0_once, _init_l_panic___at___00main_spec__7___closed__0);
v___x_20148__overap_371_ = lean_panic_fn_borrowed(v___x_370_, v_msg_368_);
v___x_372_ = lean_apply_1(v___x_20148__overap_371_, lean_box(0));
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
if (lean_obj_tag(v___x_381_) == 0)
{
lean_inc(v_defValue_379_);
return v_defValue_379_;
}
else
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
if (lean_obj_tag(v_x_399_) == 0)
{
lean_dec(v_a_398_);
return v_x_399_;
}
else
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
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00main_spec__6_spec__9___redArg(lean_object* v_a_436_, lean_object* v_x_437_){
_start:
{
if (lean_obj_tag(v_x_437_) == 0)
{
uint8_t v___x_438_; 
v___x_438_ = 0;
return v___x_438_;
}
else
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
if (lean_obj_tag(v___x_493_) == 0)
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
uint8_t v___x_38222__boxed_525_; uint8_t v___y_38223__boxed_526_; uint8_t v___x_38224__boxed_527_; uint8_t v___x_38225__boxed_528_; lean_object* v_res_529_; 
v___x_38222__boxed_525_ = lean_unbox(v___x_517_);
v___y_38223__boxed_526_ = lean_unbox(v___y_519_);
v___x_38224__boxed_527_ = lean_unbox(v___x_520_);
v___x_38225__boxed_528_ = lean_unbox(v___x_521_);
v_res_529_ = l_main___lam__1(v___x_515_, v___x_516_, v___x_38222__boxed_525_, v_importArts_518_, v___y_38223__boxed_526_, v___x_38224__boxed_527_, v___x_38225__boxed_528_, v_name_522_, v___x_523_);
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
if (lean_obj_tag(v___x_579_) == 0)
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
if (lean_obj_tag(v___x_595_) == 0)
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
uint16_t v___x_38295__boxed_657_; uint8_t v___x_38297__boxed_658_; uint8_t v___x_38308__boxed_659_; uint8_t v___x_38309__boxed_660_; uint8_t v___x_38310__boxed_661_; lean_object* v_res_662_; 
v___x_38295__boxed_657_ = lean_unbox(v___x_639_);
v___x_38297__boxed_658_ = lean_unbox(v___x_642_);
v___x_38308__boxed_659_ = lean_unbox(v___x_653_);
v___x_38309__boxed_660_ = lean_unbox(v___x_654_);
v___x_38310__boxed_661_ = lean_unbox(v___x_655_);
v_res_662_ = l_main___lam__2(v___x_637_, v___x_638_, v___x_38295__boxed_657_, v_name_640_, v_a_641_, v___x_38297__boxed_658_, v___x_643_, v_head_644_, v___x_645_, v___x_646_, v___x_647_, v___x_648_, v___x_649_, v___x_650_, v___x_651_, v___x_652_, v___x_38308__boxed_659_, v___x_38309__boxed_660_, v___x_38310__boxed_661_);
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
lean_inc_ref(v_a_668_);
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
lean_dec_ref(v_a_668_);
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
if (lean_obj_tag(v_as_x27_729_) == 0)
{
lean_object* v___x_732_; 
v___x_732_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_732_, 0, v_b_730_);
return v___x_732_;
}
else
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
if (lean_obj_tag(v___x_742_) == 0)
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
if (lean_obj_tag(v_x_846_) == 0)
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
lean_object* v___x_858_; uint8_t v_isShared_859_; uint8_t v_isSharedCheck_895_; 
lean_inc_ref(v_es_851_);
v_isSharedCheck_895_ = !lean_is_exclusive(v_x_846_);
if (v_isSharedCheck_895_ == 0)
{
lean_object* v_unused_896_; 
v_unused_896_ = lean_ctor_get(v_x_846_, 0);
lean_dec(v_unused_896_);
v___x_858_ = v_x_846_;
v_isShared_859_ = v_isSharedCheck_895_;
goto v_resetjp_857_;
}
else
{
lean_dec(v_x_846_);
v___x_858_ = lean_box(0);
v_isShared_859_ = v_isSharedCheck_895_;
goto v_resetjp_857_;
}
v_resetjp_857_:
{
lean_object* v_v_860_; lean_object* v___x_861_; lean_object* v_xs_x27_862_; lean_object* v___y_864_; 
v_v_860_ = lean_array_fget(v_es_851_, v_j_854_);
v___x_861_ = lean_box(0);
v_xs_x27_862_ = lean_array_fset(v_es_851_, v_j_854_, v___x_861_);
switch(lean_obj_tag(v_v_860_))
{
case 0:
{
lean_object* v_key_869_; lean_object* v_val_870_; lean_object* v___x_872_; uint8_t v_isShared_873_; uint8_t v_isSharedCheck_880_; 
v_key_869_ = lean_ctor_get(v_v_860_, 0);
v_val_870_ = lean_ctor_get(v_v_860_, 1);
v_isSharedCheck_880_ = !lean_is_exclusive(v_v_860_);
if (v_isSharedCheck_880_ == 0)
{
v___x_872_ = v_v_860_;
v_isShared_873_ = v_isSharedCheck_880_;
goto v_resetjp_871_;
}
else
{
lean_inc(v_val_870_);
lean_inc(v_key_869_);
lean_dec(v_v_860_);
v___x_872_ = lean_box(0);
v_isShared_873_ = v_isSharedCheck_880_;
goto v_resetjp_871_;
}
v_resetjp_871_:
{
uint8_t v___x_874_; 
v___x_874_ = lean_name_eq(v_x_849_, v_key_869_);
if (v___x_874_ == 0)
{
lean_object* v___x_875_; lean_object* v___x_876_; 
lean_del_object(v___x_872_);
v___x_875_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_869_, v_val_870_, v_x_849_, v_x_850_);
v___x_876_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_876_, 0, v___x_875_);
v___y_864_ = v___x_876_;
goto v___jp_863_;
}
else
{
lean_object* v___x_878_; 
lean_dec(v_val_870_);
lean_dec(v_key_869_);
if (v_isShared_873_ == 0)
{
lean_ctor_set(v___x_872_, 1, v_x_850_);
lean_ctor_set(v___x_872_, 0, v_x_849_);
v___x_878_ = v___x_872_;
goto v_reusejp_877_;
}
else
{
lean_object* v_reuseFailAlloc_879_; 
v_reuseFailAlloc_879_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_879_, 0, v_x_849_);
lean_ctor_set(v_reuseFailAlloc_879_, 1, v_x_850_);
v___x_878_ = v_reuseFailAlloc_879_;
goto v_reusejp_877_;
}
v_reusejp_877_:
{
v___y_864_ = v___x_878_;
goto v___jp_863_;
}
}
}
}
case 1:
{
lean_object* v_node_881_; lean_object* v___x_883_; uint8_t v_isShared_884_; uint8_t v_isSharedCheck_893_; 
v_node_881_ = lean_ctor_get(v_v_860_, 0);
v_isSharedCheck_893_ = !lean_is_exclusive(v_v_860_);
if (v_isSharedCheck_893_ == 0)
{
v___x_883_ = v_v_860_;
v_isShared_884_ = v_isSharedCheck_893_;
goto v_resetjp_882_;
}
else
{
lean_inc(v_node_881_);
lean_dec(v_v_860_);
v___x_883_ = lean_box(0);
v_isShared_884_ = v_isSharedCheck_893_;
goto v_resetjp_882_;
}
v_resetjp_882_:
{
size_t v___x_885_; size_t v___x_886_; size_t v___x_887_; size_t v___x_888_; lean_object* v___x_889_; lean_object* v___x_891_; 
v___x_885_ = ((size_t)5ULL);
v___x_886_ = lean_usize_shift_right(v_x_847_, v___x_885_);
v___x_887_ = ((size_t)1ULL);
v___x_888_ = lean_usize_add(v_x_848_, v___x_887_);
v___x_889_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38___redArg(v_node_881_, v___x_886_, v___x_888_, v_x_849_, v_x_850_);
if (v_isShared_884_ == 0)
{
lean_ctor_set(v___x_883_, 0, v___x_889_);
v___x_891_ = v___x_883_;
goto v_reusejp_890_;
}
else
{
lean_object* v_reuseFailAlloc_892_; 
v_reuseFailAlloc_892_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_892_, 0, v___x_889_);
v___x_891_ = v_reuseFailAlloc_892_;
goto v_reusejp_890_;
}
v_reusejp_890_:
{
v___y_864_ = v___x_891_;
goto v___jp_863_;
}
}
}
default: 
{
lean_object* v___x_894_; 
v___x_894_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_894_, 0, v_x_849_);
lean_ctor_set(v___x_894_, 1, v_x_850_);
v___y_864_ = v___x_894_;
goto v___jp_863_;
}
}
v___jp_863_:
{
lean_object* v___x_865_; lean_object* v___x_867_; 
v___x_865_ = lean_array_fset(v_xs_x27_862_, v_j_854_, v___y_864_);
lean_dec(v_j_854_);
if (v_isShared_859_ == 0)
{
lean_ctor_set(v___x_858_, 0, v___x_865_);
v___x_867_ = v___x_858_;
goto v_reusejp_866_;
}
else
{
lean_object* v_reuseFailAlloc_868_; 
v_reuseFailAlloc_868_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_868_, 0, v___x_865_);
v___x_867_ = v_reuseFailAlloc_868_;
goto v_reusejp_866_;
}
v_reusejp_866_:
{
return v___x_867_;
}
}
}
}
}
else
{
lean_object* v_ks_897_; lean_object* v_vs_898_; lean_object* v___x_900_; uint8_t v_isShared_901_; uint8_t v_isSharedCheck_916_; 
v_ks_897_ = lean_ctor_get(v_x_846_, 0);
v_vs_898_ = lean_ctor_get(v_x_846_, 1);
v_isSharedCheck_916_ = !lean_is_exclusive(v_x_846_);
if (v_isSharedCheck_916_ == 0)
{
v___x_900_ = v_x_846_;
v_isShared_901_ = v_isSharedCheck_916_;
goto v_resetjp_899_;
}
else
{
lean_inc(v_vs_898_);
lean_inc(v_ks_897_);
lean_dec(v_x_846_);
v___x_900_ = lean_box(0);
v_isShared_901_ = v_isSharedCheck_916_;
goto v_resetjp_899_;
}
v_resetjp_899_:
{
lean_object* v___x_903_; 
if (v_isShared_901_ == 0)
{
v___x_903_ = v___x_900_;
goto v_reusejp_902_;
}
else
{
lean_object* v_reuseFailAlloc_915_; 
v_reuseFailAlloc_915_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_915_, 0, v_ks_897_);
lean_ctor_set(v_reuseFailAlloc_915_, 1, v_vs_898_);
v___x_903_ = v_reuseFailAlloc_915_;
goto v_reusejp_902_;
}
v_reusejp_902_:
{
lean_object* v_newNode_904_; size_t v___x_905_; uint8_t v___x_906_; 
v_newNode_904_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__53___redArg(v___x_903_, v_x_849_, v_x_850_);
v___x_905_ = ((size_t)7ULL);
v___x_906_ = lean_usize_dec_le(v___x_905_, v_x_848_);
if (v___x_906_ == 0)
{
lean_object* v___x_907_; lean_object* v___x_908_; uint8_t v___x_909_; 
v___x_907_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_904_);
v___x_908_ = lean_unsigned_to_nat(4u);
v___x_909_ = lean_nat_dec_lt(v___x_907_, v___x_908_);
lean_dec(v___x_907_);
if (v___x_909_ == 0)
{
lean_object* v_ks_910_; lean_object* v_vs_911_; lean_object* v___x_912_; lean_object* v___x_913_; lean_object* v___x_914_; 
v_ks_910_ = lean_ctor_get(v_newNode_904_, 0);
lean_inc_ref(v_ks_910_);
v_vs_911_ = lean_ctor_get(v_newNode_904_, 1);
lean_inc_ref(v_vs_911_);
lean_dec_ref(v_newNode_904_);
v___x_912_ = lean_unsigned_to_nat(0u);
v___x_913_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38___redArg___closed__0);
v___x_914_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__54___redArg(v_x_848_, v_ks_910_, v_vs_911_, v___x_912_, v___x_913_);
lean_dec_ref(v_vs_911_);
lean_dec_ref(v_ks_910_);
return v___x_914_;
}
else
{
return v_newNode_904_;
}
}
else
{
return v_newNode_904_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__54___redArg(size_t v_depth_917_, lean_object* v_keys_918_, lean_object* v_vals_919_, lean_object* v_i_920_, lean_object* v_entries_921_){
_start:
{
lean_object* v___x_922_; uint8_t v___x_923_; 
v___x_922_ = lean_array_get_size(v_keys_918_);
v___x_923_ = lean_nat_dec_lt(v_i_920_, v___x_922_);
if (v___x_923_ == 0)
{
lean_dec(v_i_920_);
return v_entries_921_;
}
else
{
lean_object* v_k_924_; lean_object* v_v_925_; uint64_t v___y_927_; 
v_k_924_ = lean_array_fget_borrowed(v_keys_918_, v_i_920_);
v_v_925_ = lean_array_fget_borrowed(v_vals_919_, v_i_920_);
if (lean_obj_tag(v_k_924_) == 0)
{
uint64_t v___x_938_; 
v___x_938_ = 1723ULL;
v___y_927_ = v___x_938_;
goto v___jp_926_;
}
else
{
uint64_t v_hash_939_; 
v_hash_939_ = lean_ctor_get_uint64(v_k_924_, sizeof(void*)*2);
v___y_927_ = v_hash_939_;
goto v___jp_926_;
}
v___jp_926_:
{
size_t v_h_928_; size_t v___x_929_; lean_object* v___x_930_; size_t v___x_931_; size_t v___x_932_; size_t v___x_933_; size_t v_h_934_; lean_object* v___x_935_; lean_object* v___x_936_; 
v_h_928_ = lean_uint64_to_usize(v___y_927_);
v___x_929_ = ((size_t)5ULL);
v___x_930_ = lean_unsigned_to_nat(1u);
v___x_931_ = ((size_t)1ULL);
v___x_932_ = lean_usize_sub(v_depth_917_, v___x_931_);
v___x_933_ = lean_usize_mul(v___x_929_, v___x_932_);
v_h_934_ = lean_usize_shift_right(v_h_928_, v___x_933_);
v___x_935_ = lean_nat_add(v_i_920_, v___x_930_);
lean_dec(v_i_920_);
lean_inc(v_v_925_);
lean_inc(v_k_924_);
v___x_936_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38___redArg(v_entries_921_, v_h_934_, v_depth_917_, v_k_924_, v_v_925_);
v_i_920_ = v___x_935_;
v_entries_921_ = v___x_936_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__54___redArg___boxed(lean_object* v_depth_940_, lean_object* v_keys_941_, lean_object* v_vals_942_, lean_object* v_i_943_, lean_object* v_entries_944_){
_start:
{
size_t v_depth_boxed_945_; lean_object* v_res_946_; 
v_depth_boxed_945_ = lean_unbox_usize(v_depth_940_);
lean_dec(v_depth_940_);
v_res_946_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__54___redArg(v_depth_boxed_945_, v_keys_941_, v_vals_942_, v_i_943_, v_entries_944_);
lean_dec_ref(v_vals_942_);
lean_dec_ref(v_keys_941_);
return v_res_946_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38___redArg___boxed(lean_object* v_x_947_, lean_object* v_x_948_, lean_object* v_x_949_, lean_object* v_x_950_, lean_object* v_x_951_){
_start:
{
size_t v_x_38722__boxed_952_; size_t v_x_38723__boxed_953_; lean_object* v_res_954_; 
v_x_38722__boxed_952_ = lean_unbox_usize(v_x_948_);
lean_dec(v_x_948_);
v_x_38723__boxed_953_ = lean_unbox_usize(v_x_949_);
lean_dec(v_x_949_);
v_res_954_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38___redArg(v_x_947_, v_x_38722__boxed_952_, v_x_38723__boxed_953_, v_x_950_, v_x_951_);
return v_res_954_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00main_spec__17___redArg(lean_object* v_x_955_, lean_object* v_x_956_, lean_object* v_x_957_){
_start:
{
uint64_t v___y_959_; 
if (lean_obj_tag(v_x_956_) == 0)
{
uint64_t v___x_963_; 
v___x_963_ = 1723ULL;
v___y_959_ = v___x_963_;
goto v___jp_958_;
}
else
{
uint64_t v_hash_964_; 
v_hash_964_ = lean_ctor_get_uint64(v_x_956_, sizeof(void*)*2);
v___y_959_ = v_hash_964_;
goto v___jp_958_;
}
v___jp_958_:
{
size_t v___x_960_; size_t v___x_961_; lean_object* v___x_962_; 
v___x_960_ = lean_uint64_to_usize(v___y_959_);
v___x_961_ = ((size_t)1ULL);
v___x_962_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38___redArg(v_x_955_, v___x_960_, v___x_961_, v_x_956_, v_x_957_);
return v___x_962_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__18(lean_object* v___y_966_, lean_object* v_as_967_, size_t v_i_968_, size_t v_stop_969_, lean_object* v_b_970_){
_start:
{
lean_object* v___y_972_; uint8_t v___x_976_; 
v___x_976_ = lean_usize_dec_eq(v_i_968_, v_stop_969_);
if (v___x_976_ == 0)
{
lean_object* v_fst_977_; lean_object* v_snd_978_; lean_object* v___x_979_; lean_object* v___x_980_; lean_object* v___y_982_; 
v_fst_977_ = lean_ctor_get(v_b_970_, 0);
v_snd_978_ = lean_ctor_get(v_b_970_, 1);
v___x_979_ = lean_array_uget_borrowed(v_as_967_, v_i_968_);
v___x_980_ = l_Lean_IR_Decl_name(v___x_979_);
if (lean_obj_tag(v___x_980_) == 1)
{
lean_object* v_pre_995_; lean_object* v_str_996_; lean_object* v___x_997_; uint8_t v___x_998_; 
v_pre_995_ = lean_ctor_get(v___x_980_, 0);
v_str_996_ = lean_ctor_get(v___x_980_, 1);
v___x_997_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__18___closed__0));
v___x_998_ = lean_string_dec_eq(v_str_996_, v___x_997_);
if (v___x_998_ == 0)
{
lean_inc_ref(v___x_980_);
v___y_982_ = v___x_980_;
goto v___jp_981_;
}
else
{
lean_inc(v_pre_995_);
v___y_982_ = v_pre_995_;
goto v___jp_981_;
}
}
else
{
lean_inc(v___x_980_);
v___y_982_ = v___x_980_;
goto v___jp_981_;
}
v___jp_981_:
{
uint8_t v___x_983_; 
lean_inc_ref(v___y_966_);
v___x_983_ = l_Lean_isExtern(v___y_966_, v___y_982_);
if (v___x_983_ == 0)
{
lean_dec(v___x_980_);
v___y_972_ = v_b_970_;
goto v___jp_971_;
}
else
{
lean_object* v___x_985_; uint8_t v_isShared_986_; uint8_t v_isSharedCheck_992_; 
lean_inc(v_snd_978_);
lean_inc(v_fst_977_);
v_isSharedCheck_992_ = !lean_is_exclusive(v_b_970_);
if (v_isSharedCheck_992_ == 0)
{
lean_object* v_unused_993_; lean_object* v_unused_994_; 
v_unused_993_ = lean_ctor_get(v_b_970_, 1);
lean_dec(v_unused_993_);
v_unused_994_ = lean_ctor_get(v_b_970_, 0);
lean_dec(v_unused_994_);
v___x_985_ = v_b_970_;
v_isShared_986_ = v_isSharedCheck_992_;
goto v_resetjp_984_;
}
else
{
lean_dec(v_b_970_);
v___x_985_ = lean_box(0);
v_isShared_986_ = v_isSharedCheck_992_;
goto v_resetjp_984_;
}
v_resetjp_984_:
{
lean_object* v___x_987_; lean_object* v___x_988_; lean_object* v___x_990_; 
lean_inc_n(v___x_979_, 2);
v___x_987_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_987_, 0, v___x_979_);
lean_ctor_set(v___x_987_, 1, v_fst_977_);
v___x_988_ = l_Lean_PersistentHashMap_insert___at___00main_spec__17___redArg(v_snd_978_, v___x_980_, v___x_979_);
if (v_isShared_986_ == 0)
{
lean_ctor_set(v___x_985_, 1, v___x_988_);
lean_ctor_set(v___x_985_, 0, v___x_987_);
v___x_990_ = v___x_985_;
goto v_reusejp_989_;
}
else
{
lean_object* v_reuseFailAlloc_991_; 
v_reuseFailAlloc_991_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_991_, 0, v___x_987_);
lean_ctor_set(v_reuseFailAlloc_991_, 1, v___x_988_);
v___x_990_ = v_reuseFailAlloc_991_;
goto v_reusejp_989_;
}
v_reusejp_989_:
{
v___y_972_ = v___x_990_;
goto v___jp_971_;
}
}
}
}
}
else
{
lean_dec_ref(v___y_966_);
return v_b_970_;
}
v___jp_971_:
{
size_t v___x_973_; size_t v___x_974_; 
v___x_973_ = ((size_t)1ULL);
v___x_974_ = lean_usize_add(v_i_968_, v___x_973_);
v_i_968_ = v___x_974_;
v_b_970_ = v___y_972_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__18___boxed(lean_object* v___y_999_, lean_object* v_as_1000_, lean_object* v_i_1001_, lean_object* v_stop_1002_, lean_object* v_b_1003_){
_start:
{
size_t v_i_boxed_1004_; size_t v_stop_boxed_1005_; lean_object* v_res_1006_; 
v_i_boxed_1004_ = lean_unbox_usize(v_i_1001_);
lean_dec(v_i_1001_);
v_stop_boxed_1005_ = lean_unbox_usize(v_stop_1002_);
lean_dec(v_stop_1002_);
v_res_1006_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__18(v___y_999_, v_as_1000_, v_i_boxed_1004_, v_stop_boxed_1005_, v_b_1003_);
lean_dec_ref(v_as_1000_);
return v_res_1006_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__5_spec__7(lean_object* v_o_1007_, lean_object* v_k_1008_, lean_object* v_v_1009_){
_start:
{
lean_object* v_map_1010_; uint8_t v_hasTrace_1011_; lean_object* v___x_1013_; uint8_t v_isShared_1014_; uint8_t v_isSharedCheck_1025_; 
v_map_1010_ = lean_ctor_get(v_o_1007_, 0);
v_hasTrace_1011_ = lean_ctor_get_uint8(v_o_1007_, sizeof(void*)*1);
v_isSharedCheck_1025_ = !lean_is_exclusive(v_o_1007_);
if (v_isSharedCheck_1025_ == 0)
{
v___x_1013_ = v_o_1007_;
v_isShared_1014_ = v_isSharedCheck_1025_;
goto v_resetjp_1012_;
}
else
{
lean_inc(v_map_1010_);
lean_dec(v_o_1007_);
v___x_1013_ = lean_box(0);
v_isShared_1014_ = v_isSharedCheck_1025_;
goto v_resetjp_1012_;
}
v_resetjp_1012_:
{
lean_object* v___x_1015_; lean_object* v___x_1016_; 
v___x_1015_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1015_, 0, v_v_1009_);
lean_inc(v_k_1008_);
v___x_1016_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_1008_, v___x_1015_, v_map_1010_);
if (v_hasTrace_1011_ == 0)
{
lean_object* v___x_1017_; uint8_t v___x_1018_; lean_object* v___x_1020_; 
v___x_1017_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__3_spec__4___closed__1));
v___x_1018_ = l_Lean_Name_isPrefixOf(v___x_1017_, v_k_1008_);
lean_dec(v_k_1008_);
if (v_isShared_1014_ == 0)
{
lean_ctor_set(v___x_1013_, 0, v___x_1016_);
v___x_1020_ = v___x_1013_;
goto v_reusejp_1019_;
}
else
{
lean_object* v_reuseFailAlloc_1021_; 
v_reuseFailAlloc_1021_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1021_, 0, v___x_1016_);
v___x_1020_ = v_reuseFailAlloc_1021_;
goto v_reusejp_1019_;
}
v_reusejp_1019_:
{
lean_ctor_set_uint8(v___x_1020_, sizeof(void*)*1, v___x_1018_);
return v___x_1020_;
}
}
else
{
lean_object* v___x_1023_; 
lean_dec(v_k_1008_);
if (v_isShared_1014_ == 0)
{
lean_ctor_set(v___x_1013_, 0, v___x_1016_);
v___x_1023_ = v___x_1013_;
goto v_reusejp_1022_;
}
else
{
lean_object* v_reuseFailAlloc_1024_; 
v_reuseFailAlloc_1024_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1024_, 0, v___x_1016_);
lean_ctor_set_uint8(v_reuseFailAlloc_1024_, sizeof(void*)*1, v_hasTrace_1011_);
v___x_1023_ = v_reuseFailAlloc_1024_;
goto v_reusejp_1022_;
}
v_reusejp_1022_:
{
return v___x_1023_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00main_spec__5(lean_object* v_opts_1026_, lean_object* v_opt_1027_, lean_object* v_val_1028_){
_start:
{
lean_object* v_name_1029_; lean_object* v___x_1030_; 
v_name_1029_ = lean_ctor_get(v_opt_1027_, 0);
lean_inc(v_name_1029_);
lean_dec_ref(v_opt_1027_);
v___x_1030_ = l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__5_spec__7(v_opts_1026_, v_name_1029_, v_val_1028_);
return v___x_1030_;
}
}
LEAN_EXPORT lean_object* l_IO_eprint___at___00IO_eprintln___at___00main_spec__8_spec__13(lean_object* v_s_1031_){
_start:
{
lean_object* v___x_1033_; lean_object* v_putStr_1034_; lean_object* v___x_1035_; 
v___x_1033_ = lean_get_stderr();
v_putStr_1034_ = lean_ctor_get(v___x_1033_, 4);
lean_inc_ref(v_putStr_1034_);
lean_dec_ref(v___x_1033_);
v___x_1035_ = lean_apply_2(v_putStr_1034_, v_s_1031_, lean_box(0));
return v___x_1035_;
}
}
LEAN_EXPORT lean_object* l_IO_eprint___at___00IO_eprintln___at___00main_spec__8_spec__13___boxed(lean_object* v_s_1036_, lean_object* v_a_1037_){
_start:
{
lean_object* v_res_1038_; 
v_res_1038_ = l_IO_eprint___at___00IO_eprintln___at___00main_spec__8_spec__13(v_s_1036_);
return v_res_1038_;
}
}
LEAN_EXPORT lean_object* l_IO_eprintln___at___00main_spec__8(lean_object* v_s_1039_){
_start:
{
uint32_t v___x_1041_; lean_object* v___x_1042_; lean_object* v___x_1043_; 
v___x_1041_ = 10;
v___x_1042_ = lean_string_push(v_s_1039_, v___x_1041_);
v___x_1043_ = l_IO_eprint___at___00IO_eprintln___at___00main_spec__8_spec__13(v___x_1042_);
return v___x_1043_;
}
}
LEAN_EXPORT lean_object* l_IO_eprintln___at___00main_spec__8___boxed(lean_object* v_s_1044_, lean_object* v_a_1045_){
_start:
{
lean_object* v_res_1046_; 
v_res_1046_ = l_IO_eprintln___at___00main_spec__8(v_s_1044_);
return v_res_1046_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__19(lean_object* v_as_1047_, size_t v_i_1048_, size_t v_stop_1049_, lean_object* v_b_1050_){
_start:
{
uint8_t v___x_1051_; 
v___x_1051_ = lean_usize_dec_eq(v_i_1048_, v_stop_1049_);
if (v___x_1051_ == 0)
{
lean_object* v___x_1052_; lean_object* v_name_1053_; lean_object* v___x_1054_; size_t v___x_1055_; size_t v___x_1056_; 
v___x_1052_ = lean_array_uget_borrowed(v_as_1047_, v_i_1048_);
v_name_1053_ = lean_ctor_get(v___x_1052_, 0);
lean_inc(v_name_1053_);
v___x_1054_ = l_Lean_Compiler_LCNF_setDeclPublic(v_b_1050_, v_name_1053_);
v___x_1055_ = ((size_t)1ULL);
v___x_1056_ = lean_usize_add(v_i_1048_, v___x_1055_);
v_i_1048_ = v___x_1056_;
v_b_1050_ = v___x_1054_;
goto _start;
}
else
{
return v_b_1050_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__19___boxed(lean_object* v_as_1058_, lean_object* v_i_1059_, lean_object* v_stop_1060_, lean_object* v_b_1061_){
_start:
{
size_t v_i_boxed_1062_; size_t v_stop_boxed_1063_; lean_object* v_res_1064_; 
v_i_boxed_1062_ = lean_unbox_usize(v_i_1059_);
lean_dec(v_i_1059_);
v_stop_boxed_1063_ = lean_unbox_usize(v_stop_1060_);
lean_dec(v_stop_1060_);
v_res_1064_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__19(v_as_1058_, v_i_boxed_1062_, v_stop_boxed_1063_, v_b_1061_);
lean_dec_ref(v_as_1058_);
return v_res_1064_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0(uint8_t v_suppressElabErrors_1072_, lean_object* v_x_1073_){
_start:
{
if (lean_obj_tag(v_x_1073_) == 1)
{
lean_object* v_pre_1074_; 
v_pre_1074_ = lean_ctor_get(v_x_1073_, 0);
switch(lean_obj_tag(v_pre_1074_))
{
case 1:
{
lean_object* v_pre_1075_; 
v_pre_1075_ = lean_ctor_get(v_pre_1074_, 0);
switch(lean_obj_tag(v_pre_1075_))
{
case 0:
{
lean_object* v_str_1076_; lean_object* v_str_1077_; lean_object* v___x_1078_; uint8_t v___x_1079_; 
v_str_1076_ = lean_ctor_get(v_x_1073_, 1);
v_str_1077_ = lean_ctor_get(v_pre_1074_, 1);
v___x_1078_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__0));
v___x_1079_ = lean_string_dec_eq(v_str_1077_, v___x_1078_);
if (v___x_1079_ == 0)
{
lean_object* v___x_1080_; uint8_t v___x_1081_; 
v___x_1080_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__1));
v___x_1081_ = lean_string_dec_eq(v_str_1077_, v___x_1080_);
if (v___x_1081_ == 0)
{
return v___x_1081_;
}
else
{
lean_object* v___x_1082_; uint8_t v___x_1083_; 
v___x_1082_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__2));
v___x_1083_ = lean_string_dec_eq(v_str_1076_, v___x_1082_);
if (v___x_1083_ == 0)
{
return v___x_1083_;
}
else
{
return v_suppressElabErrors_1072_;
}
}
}
else
{
lean_object* v___x_1084_; uint8_t v___x_1085_; 
v___x_1084_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__3));
v___x_1085_ = lean_string_dec_eq(v_str_1076_, v___x_1084_);
if (v___x_1085_ == 0)
{
return v___x_1085_;
}
else
{
return v_suppressElabErrors_1072_;
}
}
}
case 1:
{
lean_object* v_pre_1086_; 
v_pre_1086_ = lean_ctor_get(v_pre_1075_, 0);
if (lean_obj_tag(v_pre_1086_) == 0)
{
lean_object* v_str_1087_; lean_object* v_str_1088_; lean_object* v_str_1089_; lean_object* v___x_1090_; uint8_t v___x_1091_; 
v_str_1087_ = lean_ctor_get(v_x_1073_, 1);
v_str_1088_ = lean_ctor_get(v_pre_1074_, 1);
v_str_1089_ = lean_ctor_get(v_pre_1075_, 1);
v___x_1090_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__4));
v___x_1091_ = lean_string_dec_eq(v_str_1089_, v___x_1090_);
if (v___x_1091_ == 0)
{
return v___x_1091_;
}
else
{
lean_object* v___x_1092_; uint8_t v___x_1093_; 
v___x_1092_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__5));
v___x_1093_ = lean_string_dec_eq(v_str_1088_, v___x_1092_);
if (v___x_1093_ == 0)
{
return v___x_1093_;
}
else
{
lean_object* v___x_1094_; uint8_t v___x_1095_; 
v___x_1094_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__6));
v___x_1095_ = lean_string_dec_eq(v_str_1087_, v___x_1094_);
if (v___x_1095_ == 0)
{
return v___x_1095_;
}
else
{
return v_suppressElabErrors_1072_;
}
}
}
}
else
{
uint8_t v___x_1096_; 
v___x_1096_ = 0;
return v___x_1096_;
}
}
default: 
{
uint8_t v___x_1097_; 
v___x_1097_ = 0;
return v___x_1097_;
}
}
}
case 0:
{
lean_object* v_str_1098_; lean_object* v___x_1099_; uint8_t v___x_1100_; 
v_str_1098_ = lean_ctor_get(v_x_1073_, 1);
v___x_1099_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__3_spec__4___closed__0));
v___x_1100_ = lean_string_dec_eq(v_str_1098_, v___x_1099_);
if (v___x_1100_ == 0)
{
return v___x_1100_;
}
else
{
return v_suppressElabErrors_1072_;
}
}
default: 
{
uint8_t v___x_1101_; 
v___x_1101_ = 0;
return v___x_1101_;
}
}
}
else
{
uint8_t v___x_1102_; 
v___x_1102_ = 0;
return v___x_1102_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___boxed(lean_object* v_suppressElabErrors_1103_, lean_object* v_x_1104_){
_start:
{
uint8_t v_suppressElabErrors_boxed_1105_; uint8_t v_res_1106_; lean_object* v_r_1107_; 
v_suppressElabErrors_boxed_1105_ = lean_unbox(v_suppressElabErrors_1103_);
v_res_1106_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0(v_suppressElabErrors_boxed_1105_, v_x_1104_);
lean_dec(v_x_1104_);
v_r_1107_ = lean_box(v_res_1106_);
return v_r_1107_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__20(lean_object* v_opts_1108_, lean_object* v_opt_1109_){
_start:
{
lean_object* v_name_1110_; lean_object* v_defValue_1111_; lean_object* v_map_1112_; lean_object* v___x_1113_; 
v_name_1110_ = lean_ctor_get(v_opt_1109_, 0);
v_defValue_1111_ = lean_ctor_get(v_opt_1109_, 1);
v_map_1112_ = lean_ctor_get(v_opts_1108_, 0);
v___x_1113_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1112_, v_name_1110_);
if (lean_obj_tag(v___x_1113_) == 0)
{
uint8_t v___x_1114_; 
v___x_1114_ = lean_unbox(v_defValue_1111_);
return v___x_1114_;
}
else
{
lean_object* v_val_1115_; 
v_val_1115_ = lean_ctor_get(v___x_1113_, 0);
lean_inc(v_val_1115_);
lean_dec_ref_known(v___x_1113_, 1);
if (lean_obj_tag(v_val_1115_) == 1)
{
uint8_t v_v_1116_; 
v_v_1116_ = lean_ctor_get_uint8(v_val_1115_, 0);
lean_dec_ref_known(v_val_1115_, 0);
return v_v_1116_;
}
else
{
uint8_t v___x_1117_; 
lean_dec(v_val_1115_);
v___x_1117_ = lean_unbox(v_defValue_1111_);
return v___x_1117_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__20___boxed(lean_object* v_opts_1118_, lean_object* v_opt_1119_){
_start:
{
uint8_t v_res_1120_; lean_object* v_r_1121_; 
v_res_1120_ = l_Lean_Option_get___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__20(v_opts_1118_, v_opt_1119_);
lean_dec_ref(v_opt_1119_);
lean_dec_ref(v_opts_1118_);
v_r_1121_ = lean_box(v_res_1120_);
return v_r_1121_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__0(void){
_start:
{
lean_object* v___x_1122_; 
v___x_1122_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1122_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__1(void){
_start:
{
lean_object* v___x_1123_; lean_object* v___x_1124_; 
v___x_1123_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__0);
v___x_1124_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1124_, 0, v___x_1123_);
return v___x_1124_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__2(void){
_start:
{
lean_object* v___x_1125_; lean_object* v___x_1126_; lean_object* v___x_1127_; 
v___x_1125_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__1);
v___x_1126_ = lean_unsigned_to_nat(0u);
v___x_1127_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_1127_, 0, v___x_1126_);
lean_ctor_set(v___x_1127_, 1, v___x_1126_);
lean_ctor_set(v___x_1127_, 2, v___x_1126_);
lean_ctor_set(v___x_1127_, 3, v___x_1126_);
lean_ctor_set(v___x_1127_, 4, v___x_1125_);
lean_ctor_set(v___x_1127_, 5, v___x_1125_);
lean_ctor_set(v___x_1127_, 6, v___x_1125_);
lean_ctor_set(v___x_1127_, 7, v___x_1125_);
lean_ctor_set(v___x_1127_, 8, v___x_1125_);
lean_ctor_set(v___x_1127_, 9, v___x_1125_);
lean_ctor_set(v___x_1127_, 10, v___x_1125_);
return v___x_1127_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__3(void){
_start:
{
lean_object* v___x_1128_; lean_object* v___x_1129_; lean_object* v___x_1130_; 
v___x_1128_ = lean_unsigned_to_nat(32u);
v___x_1129_ = lean_mk_empty_array_with_capacity(v___x_1128_);
v___x_1130_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1130_, 0, v___x_1129_);
return v___x_1130_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__4(void){
_start:
{
size_t v___x_1131_; lean_object* v___x_1132_; lean_object* v___x_1133_; lean_object* v___x_1134_; lean_object* v___x_1135_; lean_object* v___x_1136_; 
v___x_1131_ = ((size_t)5ULL);
v___x_1132_ = lean_unsigned_to_nat(0u);
v___x_1133_ = lean_unsigned_to_nat(32u);
v___x_1134_ = lean_mk_empty_array_with_capacity(v___x_1133_);
v___x_1135_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__3);
v___x_1136_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1136_, 0, v___x_1135_);
lean_ctor_set(v___x_1136_, 1, v___x_1134_);
lean_ctor_set(v___x_1136_, 2, v___x_1132_);
lean_ctor_set(v___x_1136_, 3, v___x_1132_);
lean_ctor_set_usize(v___x_1136_, 4, v___x_1131_);
return v___x_1136_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__5(void){
_start:
{
lean_object* v___x_1137_; lean_object* v___x_1138_; lean_object* v___x_1139_; lean_object* v___x_1140_; 
v___x_1137_ = lean_box(1);
v___x_1138_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__4);
v___x_1139_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__1);
v___x_1140_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1140_, 0, v___x_1139_);
lean_ctor_set(v___x_1140_, 1, v___x_1138_);
lean_ctor_set(v___x_1140_, 2, v___x_1137_);
return v___x_1140_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62(lean_object* v_msgData_1141_, lean_object* v___y_1142_, lean_object* v___y_1143_){
_start:
{
lean_object* v___x_1145_; lean_object* v_toCold_1146_; lean_object* v_env_1147_; lean_object* v_options_1148_; uint8_t v___x_1149_; lean_object* v_env_1150_; lean_object* v___x_1151_; lean_object* v___x_1152_; lean_object* v___x_1153_; lean_object* v___x_1154_; lean_object* v___x_1155_; 
v___x_1145_ = lean_st_ref_get(v___y_1143_);
v_toCold_1146_ = lean_ctor_get(v___y_1142_, 0);
v_env_1147_ = lean_ctor_get(v___x_1145_, 0);
lean_inc_ref(v_env_1147_);
lean_dec(v___x_1145_);
v_options_1148_ = lean_ctor_get(v_toCold_1146_, 2);
v___x_1149_ = 0;
v_env_1150_ = l_Lean_Environment_setRecordingDeps(v_env_1147_, v___x_1149_);
v___x_1151_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__2);
v___x_1152_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__5, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__5);
lean_inc_ref(v_options_1148_);
v___x_1153_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1153_, 0, v_env_1150_);
lean_ctor_set(v___x_1153_, 1, v___x_1151_);
lean_ctor_set(v___x_1153_, 2, v___x_1152_);
lean_ctor_set(v___x_1153_, 3, v_options_1148_);
v___x_1154_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1154_, 0, v___x_1153_);
lean_ctor_set(v___x_1154_, 1, v_msgData_1141_);
v___x_1155_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1155_, 0, v___x_1154_);
return v___x_1155_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___boxed(lean_object* v_msgData_1156_, lean_object* v___y_1157_, lean_object* v___y_1158_, lean_object* v___y_1159_){
_start:
{
lean_object* v_res_1160_; 
v_res_1160_ = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62(v_msgData_1156_, v___y_1157_, v___y_1158_);
lean_dec(v___y_1158_);
lean_dec_ref(v___y_1157_);
return v_res_1160_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49(lean_object* v_ref_1162_, lean_object* v_msgData_1163_, uint8_t v_severity_1164_, uint8_t v_isSilent_1165_, lean_object* v___y_1166_, lean_object* v___y_1167_){
_start:
{
lean_object* v___y_1170_; uint8_t v___y_1171_; uint8_t v___y_1172_; lean_object* v___y_1173_; lean_object* v___y_1174_; lean_object* v___y_1175_; lean_object* v___y_1176_; lean_object* v_toCold_1177_; lean_object* v___y_1178_; lean_object* v___y_1207_; lean_object* v___y_1208_; lean_object* v___y_1209_; uint8_t v___y_1210_; uint8_t v___y_1211_; uint8_t v___y_1212_; lean_object* v___y_1213_; lean_object* v___y_1214_; lean_object* v___y_1234_; lean_object* v___y_1235_; uint8_t v___y_1236_; uint8_t v___y_1237_; lean_object* v___y_1238_; uint8_t v___y_1239_; lean_object* v___y_1240_; uint8_t v___y_1244_; uint8_t v___y_1245_; uint8_t v___x_1255_; uint8_t v___y_1257_; uint8_t v___x_1263_; 
v___x_1255_ = 2;
v___x_1263_ = l_Lean_instBEqMessageSeverity_beq(v_severity_1164_, v___x_1255_);
if (v___x_1263_ == 0)
{
v___y_1257_ = v___x_1263_;
goto v___jp_1256_;
}
else
{
uint8_t v___x_1264_; 
lean_inc_ref(v_msgData_1163_);
v___x_1264_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_1163_);
if (v___x_1264_ == 0)
{
v___y_1257_ = v___x_1264_;
goto v___jp_1256_;
}
else
{
lean_object* v___x_1265_; lean_object* v___x_1266_; 
lean_dec_ref(v_msgData_1163_);
v___x_1265_ = lean_box(0);
v___x_1266_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1266_, 0, v___x_1265_);
return v___x_1266_;
}
}
v___jp_1169_:
{
lean_object* v_currNamespace_1179_; lean_object* v_openDecls_1180_; lean_object* v___x_1181_; lean_object* v___x_1182_; lean_object* v___x_1183_; lean_object* v___x_1184_; lean_object* v_env_1185_; lean_object* v_nextMacroScope_1186_; lean_object* v_ngen_1187_; lean_object* v_auxDeclNGen_1188_; lean_object* v_traceState_1189_; lean_object* v_cache_1190_; lean_object* v_recordedDeps_1191_; lean_object* v_messages_1192_; lean_object* v_infoState_1193_; lean_object* v_snapshotTasks_1194_; lean_object* v___x_1196_; uint8_t v_isShared_1197_; uint8_t v_isSharedCheck_1205_; 
v_currNamespace_1179_ = lean_ctor_get(v_toCold_1177_, 4);
v_openDecls_1180_ = lean_ctor_get(v_toCold_1177_, 5);
lean_inc(v_openDecls_1180_);
lean_inc(v_currNamespace_1179_);
v___x_1181_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1181_, 0, v_currNamespace_1179_);
lean_ctor_set(v___x_1181_, 1, v_openDecls_1180_);
v___x_1182_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1182_, 0, v___x_1181_);
lean_ctor_set(v___x_1182_, 1, v___y_1176_);
lean_inc_ref(v___y_1175_);
lean_inc_ref(v___y_1170_);
v___x_1183_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_1183_, 0, v___y_1170_);
lean_ctor_set(v___x_1183_, 1, v___y_1174_);
lean_ctor_set(v___x_1183_, 2, v___y_1173_);
lean_ctor_set(v___x_1183_, 3, v___y_1175_);
lean_ctor_set(v___x_1183_, 4, v___x_1182_);
lean_ctor_set_uint8(v___x_1183_, sizeof(void*)*5, v___y_1172_);
lean_ctor_set_uint8(v___x_1183_, sizeof(void*)*5 + 1, v___y_1171_);
lean_ctor_set_uint8(v___x_1183_, sizeof(void*)*5 + 2, v_isSilent_1165_);
v___x_1184_ = lean_st_ref_take(v___y_1178_);
v_env_1185_ = lean_ctor_get(v___x_1184_, 0);
v_nextMacroScope_1186_ = lean_ctor_get(v___x_1184_, 1);
v_ngen_1187_ = lean_ctor_get(v___x_1184_, 2);
v_auxDeclNGen_1188_ = lean_ctor_get(v___x_1184_, 3);
v_traceState_1189_ = lean_ctor_get(v___x_1184_, 4);
v_cache_1190_ = lean_ctor_get(v___x_1184_, 5);
v_recordedDeps_1191_ = lean_ctor_get(v___x_1184_, 6);
v_messages_1192_ = lean_ctor_get(v___x_1184_, 7);
v_infoState_1193_ = lean_ctor_get(v___x_1184_, 8);
v_snapshotTasks_1194_ = lean_ctor_get(v___x_1184_, 9);
v_isSharedCheck_1205_ = !lean_is_exclusive(v___x_1184_);
if (v_isSharedCheck_1205_ == 0)
{
v___x_1196_ = v___x_1184_;
v_isShared_1197_ = v_isSharedCheck_1205_;
goto v_resetjp_1195_;
}
else
{
lean_inc(v_snapshotTasks_1194_);
lean_inc(v_infoState_1193_);
lean_inc(v_messages_1192_);
lean_inc(v_recordedDeps_1191_);
lean_inc(v_cache_1190_);
lean_inc(v_traceState_1189_);
lean_inc(v_auxDeclNGen_1188_);
lean_inc(v_ngen_1187_);
lean_inc(v_nextMacroScope_1186_);
lean_inc(v_env_1185_);
lean_dec(v___x_1184_);
v___x_1196_ = lean_box(0);
v_isShared_1197_ = v_isSharedCheck_1205_;
goto v_resetjp_1195_;
}
v_resetjp_1195_:
{
lean_object* v___x_1198_; lean_object* v___x_1199_; lean_object* v___x_1201_; 
v___x_1198_ = lean_box(0);
v___x_1199_ = l_Lean_MessageLog_add(v___x_1183_, v_messages_1192_);
if (v_isShared_1197_ == 0)
{
lean_ctor_set(v___x_1196_, 7, v___x_1199_);
v___x_1201_ = v___x_1196_;
goto v_reusejp_1200_;
}
else
{
lean_object* v_reuseFailAlloc_1204_; 
v_reuseFailAlloc_1204_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1204_, 0, v_env_1185_);
lean_ctor_set(v_reuseFailAlloc_1204_, 1, v_nextMacroScope_1186_);
lean_ctor_set(v_reuseFailAlloc_1204_, 2, v_ngen_1187_);
lean_ctor_set(v_reuseFailAlloc_1204_, 3, v_auxDeclNGen_1188_);
lean_ctor_set(v_reuseFailAlloc_1204_, 4, v_traceState_1189_);
lean_ctor_set(v_reuseFailAlloc_1204_, 5, v_cache_1190_);
lean_ctor_set(v_reuseFailAlloc_1204_, 6, v_recordedDeps_1191_);
lean_ctor_set(v_reuseFailAlloc_1204_, 7, v___x_1199_);
lean_ctor_set(v_reuseFailAlloc_1204_, 8, v_infoState_1193_);
lean_ctor_set(v_reuseFailAlloc_1204_, 9, v_snapshotTasks_1194_);
v___x_1201_ = v_reuseFailAlloc_1204_;
goto v_reusejp_1200_;
}
v_reusejp_1200_:
{
lean_object* v___x_1202_; lean_object* v___x_1203_; 
v___x_1202_ = lean_st_ref_put(v___y_1178_, v___x_1201_);
v___x_1203_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1203_, 0, v___x_1198_);
return v___x_1203_;
}
}
}
v___jp_1206_:
{
lean_object* v_fileName_1215_; lean_object* v_fileMap_1216_; lean_object* v___x_1217_; lean_object* v___x_1218_; lean_object* v_a_1219_; lean_object* v___x_1221_; uint8_t v_isShared_1222_; uint8_t v_isSharedCheck_1232_; 
v_fileName_1215_ = lean_ctor_get(v___y_1209_, 0);
v_fileMap_1216_ = lean_ctor_get(v___y_1209_, 1);
v___x_1217_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_1163_);
v___x_1218_ = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62(v___x_1217_, v___y_1166_, v___y_1167_);
v_a_1219_ = lean_ctor_get(v___x_1218_, 0);
v_isSharedCheck_1232_ = !lean_is_exclusive(v___x_1218_);
if (v_isSharedCheck_1232_ == 0)
{
v___x_1221_ = v___x_1218_;
v_isShared_1222_ = v_isSharedCheck_1232_;
goto v_resetjp_1220_;
}
else
{
lean_inc(v_a_1219_);
lean_dec(v___x_1218_);
v___x_1221_ = lean_box(0);
v_isShared_1222_ = v_isSharedCheck_1232_;
goto v_resetjp_1220_;
}
v_resetjp_1220_:
{
lean_object* v___x_1223_; lean_object* v___x_1224_; lean_object* v___x_1225_; lean_object* v___x_1226_; 
lean_inc_ref_n(v_fileMap_1216_, 2);
v___x_1223_ = l_Lean_FileMap_toPosition(v_fileMap_1216_, v___y_1213_);
lean_dec(v___y_1213_);
v___x_1224_ = l_Lean_FileMap_toPosition(v_fileMap_1216_, v___y_1214_);
lean_dec(v___y_1214_);
v___x_1225_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1225_, 0, v___x_1224_);
v___x_1226_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___closed__0));
if (v___y_1212_ == 0)
{
lean_del_object(v___x_1221_);
lean_dec_ref(v___y_1208_);
v___y_1170_ = v_fileName_1215_;
v___y_1171_ = v___y_1210_;
v___y_1172_ = v___y_1211_;
v___y_1173_ = v___x_1225_;
v___y_1174_ = v___x_1223_;
v___y_1175_ = v___x_1226_;
v___y_1176_ = v_a_1219_;
v_toCold_1177_ = v___y_1207_;
v___y_1178_ = v___y_1167_;
goto v___jp_1169_;
}
else
{
uint8_t v___x_1227_; 
lean_inc(v_a_1219_);
v___x_1227_ = l_Lean_MessageData_hasTag(v___y_1208_, v_a_1219_);
if (v___x_1227_ == 0)
{
lean_object* v___x_1228_; lean_object* v___x_1230_; 
lean_dec_ref_known(v___x_1225_, 1);
lean_dec_ref(v___x_1223_);
lean_dec(v_a_1219_);
v___x_1228_ = lean_box(0);
if (v_isShared_1222_ == 0)
{
lean_ctor_set(v___x_1221_, 0, v___x_1228_);
v___x_1230_ = v___x_1221_;
goto v_reusejp_1229_;
}
else
{
lean_object* v_reuseFailAlloc_1231_; 
v_reuseFailAlloc_1231_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1231_, 0, v___x_1228_);
v___x_1230_ = v_reuseFailAlloc_1231_;
goto v_reusejp_1229_;
}
v_reusejp_1229_:
{
return v___x_1230_;
}
}
else
{
lean_del_object(v___x_1221_);
v___y_1170_ = v_fileName_1215_;
v___y_1171_ = v___y_1210_;
v___y_1172_ = v___y_1211_;
v___y_1173_ = v___x_1225_;
v___y_1174_ = v___x_1223_;
v___y_1175_ = v___x_1226_;
v___y_1176_ = v_a_1219_;
v_toCold_1177_ = v___y_1207_;
v___y_1178_ = v___y_1167_;
goto v___jp_1169_;
}
}
}
}
v___jp_1233_:
{
lean_object* v___x_1241_; 
v___x_1241_ = l_Lean_Syntax_getTailPos_x3f(v___y_1238_, v___y_1239_);
lean_dec(v___y_1238_);
if (lean_obj_tag(v___x_1241_) == 0)
{
lean_inc(v___y_1240_);
v___y_1207_ = v___y_1234_;
v___y_1208_ = v___y_1235_;
v___y_1209_ = v___y_1234_;
v___y_1210_ = v___y_1237_;
v___y_1211_ = v___y_1239_;
v___y_1212_ = v___y_1236_;
v___y_1213_ = v___y_1240_;
v___y_1214_ = v___y_1240_;
goto v___jp_1206_;
}
else
{
lean_object* v_val_1242_; 
v_val_1242_ = lean_ctor_get(v___x_1241_, 0);
lean_inc(v_val_1242_);
lean_dec_ref_known(v___x_1241_, 1);
v___y_1207_ = v___y_1234_;
v___y_1208_ = v___y_1235_;
v___y_1209_ = v___y_1234_;
v___y_1210_ = v___y_1237_;
v___y_1211_ = v___y_1239_;
v___y_1212_ = v___y_1236_;
v___y_1213_ = v___y_1240_;
v___y_1214_ = v_val_1242_;
goto v___jp_1206_;
}
}
v___jp_1243_:
{
lean_object* v_toCold_1246_; lean_object* v_ref_1247_; uint8_t v_suppressElabErrors_1248_; lean_object* v___x_1249_; lean_object* v___f_1250_; lean_object* v_ref_1251_; lean_object* v___x_1252_; 
v_toCold_1246_ = lean_ctor_get(v___y_1166_, 0);
v_ref_1247_ = lean_ctor_get(v___y_1166_, 2);
v_suppressElabErrors_1248_ = lean_ctor_get_uint8(v___y_1166_, sizeof(void*)*3 + 2);
v___x_1249_ = lean_box(v_suppressElabErrors_1248_);
v___f_1250_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1250_, 0, v___x_1249_);
v_ref_1251_ = l_Lean_replaceRef(v_ref_1162_, v_ref_1247_);
v___x_1252_ = l_Lean_Syntax_getPos_x3f(v_ref_1251_, v___y_1244_);
if (lean_obj_tag(v___x_1252_) == 0)
{
lean_object* v___x_1253_; 
v___x_1253_ = lean_unsigned_to_nat(0u);
v___y_1234_ = v_toCold_1246_;
v___y_1235_ = v___f_1250_;
v___y_1236_ = v_suppressElabErrors_1248_;
v___y_1237_ = v___y_1245_;
v___y_1238_ = v_ref_1251_;
v___y_1239_ = v___y_1244_;
v___y_1240_ = v___x_1253_;
goto v___jp_1233_;
}
else
{
lean_object* v_val_1254_; 
v_val_1254_ = lean_ctor_get(v___x_1252_, 0);
lean_inc(v_val_1254_);
lean_dec_ref_known(v___x_1252_, 1);
v___y_1234_ = v_toCold_1246_;
v___y_1235_ = v___f_1250_;
v___y_1236_ = v_suppressElabErrors_1248_;
v___y_1237_ = v___y_1245_;
v___y_1238_ = v_ref_1251_;
v___y_1239_ = v___y_1244_;
v___y_1240_ = v_val_1254_;
goto v___jp_1233_;
}
}
v___jp_1256_:
{
uint8_t v___x_1258_; uint8_t v___x_1259_; 
v___x_1258_ = 1;
v___x_1259_ = l_Lean_instBEqMessageSeverity_beq(v_severity_1164_, v___x_1258_);
if (v___x_1259_ == 0)
{
v___y_1244_ = v___y_1257_;
v___y_1245_ = v_severity_1164_;
goto v___jp_1243_;
}
else
{
lean_object* v___x_1260_; lean_object* v___x_1261_; uint8_t v___x_1262_; 
v___x_1260_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1166_);
v___x_1261_ = l_Lean_warningAsError;
v___x_1262_ = l_Lean_Option_get___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__20(v___x_1260_, v___x_1261_);
lean_dec_ref(v___x_1260_);
if (v___x_1262_ == 0)
{
v___y_1244_ = v___y_1257_;
v___y_1245_ = v_severity_1164_;
goto v___jp_1243_;
}
else
{
v___y_1244_ = v___y_1257_;
v___y_1245_ = v___x_1255_;
goto v___jp_1243_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___boxed(lean_object* v_ref_1267_, lean_object* v_msgData_1268_, lean_object* v_severity_1269_, lean_object* v_isSilent_1270_, lean_object* v___y_1271_, lean_object* v___y_1272_, lean_object* v___y_1273_){
_start:
{
uint8_t v_severity_boxed_1274_; uint8_t v_isSilent_boxed_1275_; lean_object* v_res_1276_; 
v_severity_boxed_1274_ = lean_unbox(v_severity_1269_);
v_isSilent_boxed_1275_ = lean_unbox(v_isSilent_1270_);
v_res_1276_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49(v_ref_1267_, v_msgData_1268_, v_severity_boxed_1274_, v_isSilent_boxed_1275_, v___y_1271_, v___y_1272_);
lean_dec(v___y_1272_);
lean_dec_ref(v___y_1271_);
lean_dec(v_ref_1267_);
return v_res_1276_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35(lean_object* v_msgData_1277_, uint8_t v_severity_1278_, uint8_t v_isSilent_1279_, lean_object* v___y_1280_, lean_object* v___y_1281_){
_start:
{
lean_object* v_ref_1283_; lean_object* v___x_1284_; 
v_ref_1283_ = lean_ctor_get(v___y_1280_, 2);
v___x_1284_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49(v_ref_1283_, v_msgData_1277_, v_severity_1278_, v_isSilent_1279_, v___y_1280_, v___y_1281_);
return v___x_1284_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35___boxed(lean_object* v_msgData_1285_, lean_object* v_severity_1286_, lean_object* v_isSilent_1287_, lean_object* v___y_1288_, lean_object* v___y_1289_, lean_object* v___y_1290_){
_start:
{
uint8_t v_severity_boxed_1291_; uint8_t v_isSilent_boxed_1292_; lean_object* v_res_1293_; 
v_severity_boxed_1291_ = lean_unbox(v_severity_1286_);
v_isSilent_boxed_1292_ = lean_unbox(v_isSilent_1287_);
v_res_1293_ = l_Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35(v_msgData_1285_, v_severity_boxed_1291_, v_isSilent_boxed_1292_, v___y_1288_, v___y_1289_);
lean_dec(v___y_1289_);
lean_dec_ref(v___y_1288_);
return v_res_1293_;
}
}
LEAN_EXPORT lean_object* l_Lean_logError___at___00main_spec__15(lean_object* v_msgData_1294_, lean_object* v___y_1295_, lean_object* v___y_1296_){
_start:
{
uint8_t v___x_1298_; uint8_t v___x_1299_; lean_object* v___x_1300_; 
v___x_1298_ = 2;
v___x_1299_ = 0;
v___x_1300_ = l_Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35(v_msgData_1294_, v___x_1298_, v___x_1299_, v___y_1295_, v___y_1296_);
return v___x_1300_;
}
}
LEAN_EXPORT lean_object* l_Lean_logError___at___00main_spec__15___boxed(lean_object* v_msgData_1301_, lean_object* v___y_1302_, lean_object* v___y_1303_, lean_object* v___y_1304_){
_start:
{
lean_object* v_res_1305_; 
v_res_1305_ = l_Lean_logError___at___00main_spec__15(v_msgData_1301_, v___y_1302_, v___y_1303_);
lean_dec(v___y_1303_);
lean_dec_ref(v___y_1302_);
return v_res_1305_;
}
}
LEAN_EXPORT lean_object* l_IO_print___at___00IO_println___at___00main_spec__1_spec__1(lean_object* v_s_1306_){
_start:
{
lean_object* v___x_1308_; lean_object* v_putStr_1309_; lean_object* v___x_1310_; 
v___x_1308_ = lean_get_stdout();
v_putStr_1309_ = lean_ctor_get(v___x_1308_, 4);
lean_inc_ref(v_putStr_1309_);
lean_dec_ref(v___x_1308_);
v___x_1310_ = lean_apply_2(v_putStr_1309_, v_s_1306_, lean_box(0));
return v___x_1310_;
}
}
LEAN_EXPORT lean_object* l_IO_print___at___00IO_println___at___00main_spec__1_spec__1___boxed(lean_object* v_s_1311_, lean_object* v_a_1312_){
_start:
{
lean_object* v_res_1313_; 
v_res_1313_ = l_IO_print___at___00IO_println___at___00main_spec__1_spec__1(v_s_1311_);
return v_res_1313_;
}
}
LEAN_EXPORT lean_object* l_IO_println___at___00main_spec__1(lean_object* v_s_1314_){
_start:
{
uint32_t v___x_1316_; lean_object* v___x_1317_; lean_object* v___x_1318_; 
v___x_1316_ = 10;
v___x_1317_ = lean_string_push(v_s_1314_, v___x_1316_);
v___x_1318_ = l_IO_print___at___00IO_println___at___00main_spec__1_spec__1(v___x_1317_);
return v___x_1318_;
}
}
LEAN_EXPORT lean_object* l_IO_println___at___00main_spec__1___boxed(lean_object* v_s_1319_, lean_object* v_a_1320_){
_start:
{
lean_object* v_res_1321_; 
v_res_1321_ = l_IO_println___at___00main_spec__1(v_s_1319_);
return v_res_1321_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18_spec__33(lean_object* v_as_1325_, size_t v_sz_1326_, size_t v_i_1327_, lean_object* v_b_1328_){
_start:
{
uint8_t v___x_1330_; 
v___x_1330_ = lean_usize_dec_lt(v_i_1327_, v_sz_1326_);
if (v___x_1330_ == 0)
{
lean_object* v___x_1331_; 
v___x_1331_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1331_, 0, v_b_1328_);
return v___x_1331_;
}
else
{
uint8_t v___x_1332_; lean_object* v_a_1333_; lean_object* v___x_1334_; lean_object* v___x_1335_; 
lean_dec_ref(v_b_1328_);
v___x_1332_ = 0;
v_a_1333_ = lean_array_uget_borrowed(v_as_1325_, v_i_1327_);
lean_inc(v_a_1333_);
v___x_1334_ = l_Lean_Message_toString(v_a_1333_, v___x_1332_);
v___x_1335_ = l_IO_eprintln___at___00main_spec__8(v___x_1334_);
if (lean_obj_tag(v___x_1335_) == 0)
{
lean_object* v___x_1336_; size_t v___x_1337_; size_t v___x_1338_; 
lean_dec_ref_known(v___x_1335_, 1);
v___x_1336_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18_spec__33___closed__0));
v___x_1337_ = ((size_t)1ULL);
v___x_1338_ = lean_usize_add(v_i_1327_, v___x_1337_);
v_i_1327_ = v___x_1338_;
v_b_1328_ = v___x_1336_;
goto _start;
}
else
{
lean_object* v_a_1340_; lean_object* v___x_1342_; uint8_t v_isShared_1343_; uint8_t v_isSharedCheck_1347_; 
v_a_1340_ = lean_ctor_get(v___x_1335_, 0);
v_isSharedCheck_1347_ = !lean_is_exclusive(v___x_1335_);
if (v_isSharedCheck_1347_ == 0)
{
v___x_1342_ = v___x_1335_;
v_isShared_1343_ = v_isSharedCheck_1347_;
goto v_resetjp_1341_;
}
else
{
lean_inc(v_a_1340_);
lean_dec(v___x_1335_);
v___x_1342_ = lean_box(0);
v_isShared_1343_ = v_isSharedCheck_1347_;
goto v_resetjp_1341_;
}
v_resetjp_1341_:
{
lean_object* v___x_1345_; 
if (v_isShared_1343_ == 0)
{
v___x_1345_ = v___x_1342_;
goto v_reusejp_1344_;
}
else
{
lean_object* v_reuseFailAlloc_1346_; 
v_reuseFailAlloc_1346_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1346_, 0, v_a_1340_);
v___x_1345_ = v_reuseFailAlloc_1346_;
goto v_reusejp_1344_;
}
v_reusejp_1344_:
{
return v___x_1345_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18_spec__33___boxed(lean_object* v_as_1348_, lean_object* v_sz_1349_, lean_object* v_i_1350_, lean_object* v_b_1351_, lean_object* v___y_1352_){
_start:
{
size_t v_sz_boxed_1353_; size_t v_i_boxed_1354_; lean_object* v_res_1355_; 
v_sz_boxed_1353_ = lean_unbox_usize(v_sz_1349_);
lean_dec(v_sz_1349_);
v_i_boxed_1354_ = lean_unbox_usize(v_i_1350_);
lean_dec(v_i_1350_);
v_res_1355_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18_spec__33(v_as_1348_, v_sz_boxed_1353_, v_i_boxed_1354_, v_b_1351_);
lean_dec_ref(v_as_1348_);
return v_res_1355_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18(lean_object* v_as_1356_, size_t v_sz_1357_, size_t v_i_1358_, lean_object* v_b_1359_){
_start:
{
uint8_t v___x_1361_; 
v___x_1361_ = lean_usize_dec_lt(v_i_1358_, v_sz_1357_);
if (v___x_1361_ == 0)
{
lean_object* v___x_1362_; 
v___x_1362_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1362_, 0, v_b_1359_);
return v___x_1362_;
}
else
{
uint8_t v___x_1363_; lean_object* v_a_1364_; lean_object* v___x_1365_; lean_object* v___x_1366_; 
lean_dec_ref(v_b_1359_);
v___x_1363_ = 0;
v_a_1364_ = lean_array_uget_borrowed(v_as_1356_, v_i_1358_);
lean_inc(v_a_1364_);
v___x_1365_ = l_Lean_Message_toString(v_a_1364_, v___x_1363_);
v___x_1366_ = l_IO_eprintln___at___00main_spec__8(v___x_1365_);
if (lean_obj_tag(v___x_1366_) == 0)
{
lean_object* v___x_1367_; size_t v___x_1368_; size_t v___x_1369_; lean_object* v___x_1370_; 
lean_dec_ref_known(v___x_1366_, 1);
v___x_1367_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18_spec__33___closed__0));
v___x_1368_ = ((size_t)1ULL);
v___x_1369_ = lean_usize_add(v_i_1358_, v___x_1368_);
v___x_1370_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18_spec__33(v_as_1356_, v_sz_1357_, v___x_1369_, v___x_1367_);
return v___x_1370_;
}
else
{
lean_object* v_a_1371_; lean_object* v___x_1373_; uint8_t v_isShared_1374_; uint8_t v_isSharedCheck_1378_; 
v_a_1371_ = lean_ctor_get(v___x_1366_, 0);
v_isSharedCheck_1378_ = !lean_is_exclusive(v___x_1366_);
if (v_isSharedCheck_1378_ == 0)
{
v___x_1373_ = v___x_1366_;
v_isShared_1374_ = v_isSharedCheck_1378_;
goto v_resetjp_1372_;
}
else
{
lean_inc(v_a_1371_);
lean_dec(v___x_1366_);
v___x_1373_ = lean_box(0);
v_isShared_1374_ = v_isSharedCheck_1378_;
goto v_resetjp_1372_;
}
v_resetjp_1372_:
{
lean_object* v___x_1376_; 
if (v_isShared_1374_ == 0)
{
v___x_1376_ = v___x_1373_;
goto v_reusejp_1375_;
}
else
{
lean_object* v_reuseFailAlloc_1377_; 
v_reuseFailAlloc_1377_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1377_, 0, v_a_1371_);
v___x_1376_ = v_reuseFailAlloc_1377_;
goto v_reusejp_1375_;
}
v_reusejp_1375_:
{
return v___x_1376_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18___boxed(lean_object* v_as_1379_, lean_object* v_sz_1380_, lean_object* v_i_1381_, lean_object* v_b_1382_, lean_object* v___y_1383_){
_start:
{
size_t v_sz_boxed_1384_; size_t v_i_boxed_1385_; lean_object* v_res_1386_; 
v_sz_boxed_1384_ = lean_unbox_usize(v_sz_1380_);
lean_dec(v_sz_1380_);
v_i_boxed_1385_ = lean_unbox_usize(v_i_1381_);
lean_dec(v_i_1381_);
v_res_1386_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18(v_as_1379_, v_sz_boxed_1384_, v_i_boxed_1385_, v_b_1382_);
lean_dec_ref(v_as_1379_);
return v_res_1386_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15(lean_object* v_init_1387_, lean_object* v_n_1388_, lean_object* v_b_1389_){
_start:
{
if (lean_obj_tag(v_n_1388_) == 0)
{
lean_object* v_cs_1391_; lean_object* v___x_1392_; lean_object* v___x_1393_; size_t v_sz_1394_; size_t v___x_1395_; lean_object* v___x_1396_; 
v_cs_1391_ = lean_ctor_get(v_n_1388_, 0);
v___x_1392_ = lean_box(0);
v___x_1393_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1393_, 0, v___x_1392_);
lean_ctor_set(v___x_1393_, 1, v_b_1389_);
v_sz_1394_ = lean_array_size(v_cs_1391_);
v___x_1395_ = ((size_t)0ULL);
v___x_1396_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__17(v_init_1387_, v_cs_1391_, v_sz_1394_, v___x_1395_, v___x_1393_);
if (lean_obj_tag(v___x_1396_) == 0)
{
lean_object* v_a_1397_; lean_object* v___x_1399_; uint8_t v_isShared_1400_; uint8_t v_isSharedCheck_1411_; 
v_a_1397_ = lean_ctor_get(v___x_1396_, 0);
v_isSharedCheck_1411_ = !lean_is_exclusive(v___x_1396_);
if (v_isSharedCheck_1411_ == 0)
{
v___x_1399_ = v___x_1396_;
v_isShared_1400_ = v_isSharedCheck_1411_;
goto v_resetjp_1398_;
}
else
{
lean_inc(v_a_1397_);
lean_dec(v___x_1396_);
v___x_1399_ = lean_box(0);
v_isShared_1400_ = v_isSharedCheck_1411_;
goto v_resetjp_1398_;
}
v_resetjp_1398_:
{
lean_object* v_fst_1401_; 
v_fst_1401_ = lean_ctor_get(v_a_1397_, 0);
if (lean_obj_tag(v_fst_1401_) == 0)
{
lean_object* v_snd_1402_; lean_object* v___x_1403_; lean_object* v___x_1405_; 
v_snd_1402_ = lean_ctor_get(v_a_1397_, 1);
lean_inc(v_snd_1402_);
lean_dec(v_a_1397_);
v___x_1403_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1403_, 0, v_snd_1402_);
if (v_isShared_1400_ == 0)
{
lean_ctor_set(v___x_1399_, 0, v___x_1403_);
v___x_1405_ = v___x_1399_;
goto v_reusejp_1404_;
}
else
{
lean_object* v_reuseFailAlloc_1406_; 
v_reuseFailAlloc_1406_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1406_, 0, v___x_1403_);
v___x_1405_ = v_reuseFailAlloc_1406_;
goto v_reusejp_1404_;
}
v_reusejp_1404_:
{
return v___x_1405_;
}
}
else
{
lean_object* v_val_1407_; lean_object* v___x_1409_; 
lean_inc_ref(v_fst_1401_);
lean_dec(v_a_1397_);
v_val_1407_ = lean_ctor_get(v_fst_1401_, 0);
lean_inc(v_val_1407_);
lean_dec_ref_known(v_fst_1401_, 1);
if (v_isShared_1400_ == 0)
{
lean_ctor_set(v___x_1399_, 0, v_val_1407_);
v___x_1409_ = v___x_1399_;
goto v_reusejp_1408_;
}
else
{
lean_object* v_reuseFailAlloc_1410_; 
v_reuseFailAlloc_1410_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1410_, 0, v_val_1407_);
v___x_1409_ = v_reuseFailAlloc_1410_;
goto v_reusejp_1408_;
}
v_reusejp_1408_:
{
return v___x_1409_;
}
}
}
}
else
{
lean_object* v_a_1412_; lean_object* v___x_1414_; uint8_t v_isShared_1415_; uint8_t v_isSharedCheck_1419_; 
v_a_1412_ = lean_ctor_get(v___x_1396_, 0);
v_isSharedCheck_1419_ = !lean_is_exclusive(v___x_1396_);
if (v_isSharedCheck_1419_ == 0)
{
v___x_1414_ = v___x_1396_;
v_isShared_1415_ = v_isSharedCheck_1419_;
goto v_resetjp_1413_;
}
else
{
lean_inc(v_a_1412_);
lean_dec(v___x_1396_);
v___x_1414_ = lean_box(0);
v_isShared_1415_ = v_isSharedCheck_1419_;
goto v_resetjp_1413_;
}
v_resetjp_1413_:
{
lean_object* v___x_1417_; 
if (v_isShared_1415_ == 0)
{
v___x_1417_ = v___x_1414_;
goto v_reusejp_1416_;
}
else
{
lean_object* v_reuseFailAlloc_1418_; 
v_reuseFailAlloc_1418_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1418_, 0, v_a_1412_);
v___x_1417_ = v_reuseFailAlloc_1418_;
goto v_reusejp_1416_;
}
v_reusejp_1416_:
{
return v___x_1417_;
}
}
}
}
else
{
lean_object* v_vs_1420_; lean_object* v___x_1421_; lean_object* v___x_1422_; size_t v_sz_1423_; size_t v___x_1424_; lean_object* v___x_1425_; 
v_vs_1420_ = lean_ctor_get(v_n_1388_, 0);
v___x_1421_ = lean_box(0);
v___x_1422_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1422_, 0, v___x_1421_);
lean_ctor_set(v___x_1422_, 1, v_b_1389_);
v_sz_1423_ = lean_array_size(v_vs_1420_);
v___x_1424_ = ((size_t)0ULL);
v___x_1425_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18(v_vs_1420_, v_sz_1423_, v___x_1424_, v___x_1422_);
if (lean_obj_tag(v___x_1425_) == 0)
{
lean_object* v_a_1426_; lean_object* v___x_1428_; uint8_t v_isShared_1429_; uint8_t v_isSharedCheck_1440_; 
v_a_1426_ = lean_ctor_get(v___x_1425_, 0);
v_isSharedCheck_1440_ = !lean_is_exclusive(v___x_1425_);
if (v_isSharedCheck_1440_ == 0)
{
v___x_1428_ = v___x_1425_;
v_isShared_1429_ = v_isSharedCheck_1440_;
goto v_resetjp_1427_;
}
else
{
lean_inc(v_a_1426_);
lean_dec(v___x_1425_);
v___x_1428_ = lean_box(0);
v_isShared_1429_ = v_isSharedCheck_1440_;
goto v_resetjp_1427_;
}
v_resetjp_1427_:
{
lean_object* v_fst_1430_; 
v_fst_1430_ = lean_ctor_get(v_a_1426_, 0);
if (lean_obj_tag(v_fst_1430_) == 0)
{
lean_object* v_snd_1431_; lean_object* v___x_1432_; lean_object* v___x_1434_; 
v_snd_1431_ = lean_ctor_get(v_a_1426_, 1);
lean_inc(v_snd_1431_);
lean_dec(v_a_1426_);
v___x_1432_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1432_, 0, v_snd_1431_);
if (v_isShared_1429_ == 0)
{
lean_ctor_set(v___x_1428_, 0, v___x_1432_);
v___x_1434_ = v___x_1428_;
goto v_reusejp_1433_;
}
else
{
lean_object* v_reuseFailAlloc_1435_; 
v_reuseFailAlloc_1435_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1435_, 0, v___x_1432_);
v___x_1434_ = v_reuseFailAlloc_1435_;
goto v_reusejp_1433_;
}
v_reusejp_1433_:
{
return v___x_1434_;
}
}
else
{
lean_object* v_val_1436_; lean_object* v___x_1438_; 
lean_inc_ref(v_fst_1430_);
lean_dec(v_a_1426_);
v_val_1436_ = lean_ctor_get(v_fst_1430_, 0);
lean_inc(v_val_1436_);
lean_dec_ref_known(v_fst_1430_, 1);
if (v_isShared_1429_ == 0)
{
lean_ctor_set(v___x_1428_, 0, v_val_1436_);
v___x_1438_ = v___x_1428_;
goto v_reusejp_1437_;
}
else
{
lean_object* v_reuseFailAlloc_1439_; 
v_reuseFailAlloc_1439_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1439_, 0, v_val_1436_);
v___x_1438_ = v_reuseFailAlloc_1439_;
goto v_reusejp_1437_;
}
v_reusejp_1437_:
{
return v___x_1438_;
}
}
}
}
else
{
lean_object* v_a_1441_; lean_object* v___x_1443_; uint8_t v_isShared_1444_; uint8_t v_isSharedCheck_1448_; 
v_a_1441_ = lean_ctor_get(v___x_1425_, 0);
v_isSharedCheck_1448_ = !lean_is_exclusive(v___x_1425_);
if (v_isSharedCheck_1448_ == 0)
{
v___x_1443_ = v___x_1425_;
v_isShared_1444_ = v_isSharedCheck_1448_;
goto v_resetjp_1442_;
}
else
{
lean_inc(v_a_1441_);
lean_dec(v___x_1425_);
v___x_1443_ = lean_box(0);
v_isShared_1444_ = v_isSharedCheck_1448_;
goto v_resetjp_1442_;
}
v_resetjp_1442_:
{
lean_object* v___x_1446_; 
if (v_isShared_1444_ == 0)
{
v___x_1446_ = v___x_1443_;
goto v_reusejp_1445_;
}
else
{
lean_object* v_reuseFailAlloc_1447_; 
v_reuseFailAlloc_1447_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1447_, 0, v_a_1441_);
v___x_1446_ = v_reuseFailAlloc_1447_;
goto v_reusejp_1445_;
}
v_reusejp_1445_:
{
return v___x_1446_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__17(lean_object* v_init_1449_, lean_object* v_as_1450_, size_t v_sz_1451_, size_t v_i_1452_, lean_object* v_b_1453_){
_start:
{
uint8_t v___x_1455_; 
v___x_1455_ = lean_usize_dec_lt(v_i_1452_, v_sz_1451_);
if (v___x_1455_ == 0)
{
lean_object* v___x_1456_; 
v___x_1456_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1456_, 0, v_b_1453_);
return v___x_1456_;
}
else
{
lean_object* v_snd_1457_; lean_object* v___x_1459_; uint8_t v_isShared_1460_; uint8_t v_isSharedCheck_1491_; 
v_snd_1457_ = lean_ctor_get(v_b_1453_, 1);
v_isSharedCheck_1491_ = !lean_is_exclusive(v_b_1453_);
if (v_isSharedCheck_1491_ == 0)
{
lean_object* v_unused_1492_; 
v_unused_1492_ = lean_ctor_get(v_b_1453_, 0);
lean_dec(v_unused_1492_);
v___x_1459_ = v_b_1453_;
v_isShared_1460_ = v_isSharedCheck_1491_;
goto v_resetjp_1458_;
}
else
{
lean_inc(v_snd_1457_);
lean_dec(v_b_1453_);
v___x_1459_ = lean_box(0);
v_isShared_1460_ = v_isSharedCheck_1491_;
goto v_resetjp_1458_;
}
v_resetjp_1458_:
{
lean_object* v___x_1461_; lean_object* v_a_1462_; lean_object* v___x_1463_; 
v___x_1461_ = lean_box(0);
v_a_1462_ = lean_array_uget_borrowed(v_as_1450_, v_i_1452_);
lean_inc(v_snd_1457_);
v___x_1463_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15(v_init_1449_, v_a_1462_, v_snd_1457_);
if (lean_obj_tag(v___x_1463_) == 0)
{
lean_object* v_a_1464_; lean_object* v___x_1466_; uint8_t v_isShared_1467_; uint8_t v_isSharedCheck_1482_; 
v_a_1464_ = lean_ctor_get(v___x_1463_, 0);
v_isSharedCheck_1482_ = !lean_is_exclusive(v___x_1463_);
if (v_isSharedCheck_1482_ == 0)
{
v___x_1466_ = v___x_1463_;
v_isShared_1467_ = v_isSharedCheck_1482_;
goto v_resetjp_1465_;
}
else
{
lean_inc(v_a_1464_);
lean_dec(v___x_1463_);
v___x_1466_ = lean_box(0);
v_isShared_1467_ = v_isSharedCheck_1482_;
goto v_resetjp_1465_;
}
v_resetjp_1465_:
{
if (lean_obj_tag(v_a_1464_) == 0)
{
lean_object* v___x_1468_; lean_object* v___x_1470_; 
v___x_1468_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1468_, 0, v_a_1464_);
if (v_isShared_1460_ == 0)
{
lean_ctor_set(v___x_1459_, 0, v___x_1468_);
v___x_1470_ = v___x_1459_;
goto v_reusejp_1469_;
}
else
{
lean_object* v_reuseFailAlloc_1474_; 
v_reuseFailAlloc_1474_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1474_, 0, v___x_1468_);
lean_ctor_set(v_reuseFailAlloc_1474_, 1, v_snd_1457_);
v___x_1470_ = v_reuseFailAlloc_1474_;
goto v_reusejp_1469_;
}
v_reusejp_1469_:
{
lean_object* v___x_1472_; 
if (v_isShared_1467_ == 0)
{
lean_ctor_set(v___x_1466_, 0, v___x_1470_);
v___x_1472_ = v___x_1466_;
goto v_reusejp_1471_;
}
else
{
lean_object* v_reuseFailAlloc_1473_; 
v_reuseFailAlloc_1473_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1473_, 0, v___x_1470_);
v___x_1472_ = v_reuseFailAlloc_1473_;
goto v_reusejp_1471_;
}
v_reusejp_1471_:
{
return v___x_1472_;
}
}
}
else
{
lean_object* v_a_1475_; lean_object* v___x_1477_; 
lean_del_object(v___x_1466_);
lean_dec(v_snd_1457_);
v_a_1475_ = lean_ctor_get(v_a_1464_, 0);
lean_inc(v_a_1475_);
lean_dec_ref_known(v_a_1464_, 1);
if (v_isShared_1460_ == 0)
{
lean_ctor_set(v___x_1459_, 1, v_a_1475_);
lean_ctor_set(v___x_1459_, 0, v___x_1461_);
v___x_1477_ = v___x_1459_;
goto v_reusejp_1476_;
}
else
{
lean_object* v_reuseFailAlloc_1481_; 
v_reuseFailAlloc_1481_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1481_, 0, v___x_1461_);
lean_ctor_set(v_reuseFailAlloc_1481_, 1, v_a_1475_);
v___x_1477_ = v_reuseFailAlloc_1481_;
goto v_reusejp_1476_;
}
v_reusejp_1476_:
{
size_t v___x_1478_; size_t v___x_1479_; 
v___x_1478_ = ((size_t)1ULL);
v___x_1479_ = lean_usize_add(v_i_1452_, v___x_1478_);
v_i_1452_ = v___x_1479_;
v_b_1453_ = v___x_1477_;
goto _start;
}
}
}
}
else
{
lean_object* v_a_1483_; lean_object* v___x_1485_; uint8_t v_isShared_1486_; uint8_t v_isSharedCheck_1490_; 
lean_del_object(v___x_1459_);
lean_dec(v_snd_1457_);
v_a_1483_ = lean_ctor_get(v___x_1463_, 0);
v_isSharedCheck_1490_ = !lean_is_exclusive(v___x_1463_);
if (v_isSharedCheck_1490_ == 0)
{
v___x_1485_ = v___x_1463_;
v_isShared_1486_ = v_isSharedCheck_1490_;
goto v_resetjp_1484_;
}
else
{
lean_inc(v_a_1483_);
lean_dec(v___x_1463_);
v___x_1485_ = lean_box(0);
v_isShared_1486_ = v_isSharedCheck_1490_;
goto v_resetjp_1484_;
}
v_resetjp_1484_:
{
lean_object* v___x_1488_; 
if (v_isShared_1486_ == 0)
{
v___x_1488_ = v___x_1485_;
goto v_reusejp_1487_;
}
else
{
lean_object* v_reuseFailAlloc_1489_; 
v_reuseFailAlloc_1489_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1489_, 0, v_a_1483_);
v___x_1488_ = v_reuseFailAlloc_1489_;
goto v_reusejp_1487_;
}
v_reusejp_1487_:
{
return v___x_1488_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__17___boxed(lean_object* v_init_1493_, lean_object* v_as_1494_, lean_object* v_sz_1495_, lean_object* v_i_1496_, lean_object* v_b_1497_, lean_object* v___y_1498_){
_start:
{
size_t v_sz_boxed_1499_; size_t v_i_boxed_1500_; lean_object* v_res_1501_; 
v_sz_boxed_1499_ = lean_unbox_usize(v_sz_1495_);
lean_dec(v_sz_1495_);
v_i_boxed_1500_ = lean_unbox_usize(v_i_1496_);
lean_dec(v_i_1496_);
v_res_1501_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__17(v_init_1493_, v_as_1494_, v_sz_boxed_1499_, v_i_boxed_1500_, v_b_1497_);
lean_dec_ref(v_as_1494_);
return v_res_1501_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15___boxed(lean_object* v_init_1502_, lean_object* v_n_1503_, lean_object* v_b_1504_, lean_object* v___y_1505_){
_start:
{
lean_object* v_res_1506_; 
v_res_1506_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15(v_init_1502_, v_n_1503_, v_b_1504_);
lean_dec_ref(v_n_1503_);
return v_res_1506_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16_spec__20(lean_object* v_as_1510_, size_t v_sz_1511_, size_t v_i_1512_, lean_object* v_b_1513_){
_start:
{
uint8_t v___x_1515_; 
v___x_1515_ = lean_usize_dec_lt(v_i_1512_, v_sz_1511_);
if (v___x_1515_ == 0)
{
lean_object* v___x_1516_; 
v___x_1516_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1516_, 0, v_b_1513_);
return v___x_1516_;
}
else
{
uint8_t v___x_1517_; lean_object* v_a_1518_; lean_object* v___x_1519_; lean_object* v___x_1520_; 
lean_dec_ref(v_b_1513_);
v___x_1517_ = 0;
v_a_1518_ = lean_array_uget_borrowed(v_as_1510_, v_i_1512_);
lean_inc(v_a_1518_);
v___x_1519_ = l_Lean_Message_toString(v_a_1518_, v___x_1517_);
v___x_1520_ = l_IO_eprintln___at___00main_spec__8(v___x_1519_);
if (lean_obj_tag(v___x_1520_) == 0)
{
lean_object* v___x_1521_; size_t v___x_1522_; size_t v___x_1523_; 
lean_dec_ref_known(v___x_1520_, 1);
v___x_1521_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16_spec__20___closed__0));
v___x_1522_ = ((size_t)1ULL);
v___x_1523_ = lean_usize_add(v_i_1512_, v___x_1522_);
v_i_1512_ = v___x_1523_;
v_b_1513_ = v___x_1521_;
goto _start;
}
else
{
lean_object* v_a_1525_; lean_object* v___x_1527_; uint8_t v_isShared_1528_; uint8_t v_isSharedCheck_1532_; 
v_a_1525_ = lean_ctor_get(v___x_1520_, 0);
v_isSharedCheck_1532_ = !lean_is_exclusive(v___x_1520_);
if (v_isSharedCheck_1532_ == 0)
{
v___x_1527_ = v___x_1520_;
v_isShared_1528_ = v_isSharedCheck_1532_;
goto v_resetjp_1526_;
}
else
{
lean_inc(v_a_1525_);
lean_dec(v___x_1520_);
v___x_1527_ = lean_box(0);
v_isShared_1528_ = v_isSharedCheck_1532_;
goto v_resetjp_1526_;
}
v_resetjp_1526_:
{
lean_object* v___x_1530_; 
if (v_isShared_1528_ == 0)
{
v___x_1530_ = v___x_1527_;
goto v_reusejp_1529_;
}
else
{
lean_object* v_reuseFailAlloc_1531_; 
v_reuseFailAlloc_1531_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1531_, 0, v_a_1525_);
v___x_1530_ = v_reuseFailAlloc_1531_;
goto v_reusejp_1529_;
}
v_reusejp_1529_:
{
return v___x_1530_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16_spec__20___boxed(lean_object* v_as_1533_, lean_object* v_sz_1534_, lean_object* v_i_1535_, lean_object* v_b_1536_, lean_object* v___y_1537_){
_start:
{
size_t v_sz_boxed_1538_; size_t v_i_boxed_1539_; lean_object* v_res_1540_; 
v_sz_boxed_1538_ = lean_unbox_usize(v_sz_1534_);
lean_dec(v_sz_1534_);
v_i_boxed_1539_ = lean_unbox_usize(v_i_1535_);
lean_dec(v_i_1535_);
v_res_1540_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16_spec__20(v_as_1533_, v_sz_boxed_1538_, v_i_boxed_1539_, v_b_1536_);
lean_dec_ref(v_as_1533_);
return v_res_1540_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16(lean_object* v_as_1541_, size_t v_sz_1542_, size_t v_i_1543_, lean_object* v_b_1544_){
_start:
{
uint8_t v___x_1546_; 
v___x_1546_ = lean_usize_dec_lt(v_i_1543_, v_sz_1542_);
if (v___x_1546_ == 0)
{
lean_object* v___x_1547_; 
v___x_1547_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1547_, 0, v_b_1544_);
return v___x_1547_;
}
else
{
uint8_t v___x_1548_; lean_object* v_a_1549_; lean_object* v___x_1550_; lean_object* v___x_1551_; 
lean_dec_ref(v_b_1544_);
v___x_1548_ = 0;
v_a_1549_ = lean_array_uget_borrowed(v_as_1541_, v_i_1543_);
lean_inc(v_a_1549_);
v___x_1550_ = l_Lean_Message_toString(v_a_1549_, v___x_1548_);
v___x_1551_ = l_IO_eprintln___at___00main_spec__8(v___x_1550_);
if (lean_obj_tag(v___x_1551_) == 0)
{
lean_object* v___x_1552_; size_t v___x_1553_; size_t v___x_1554_; lean_object* v___x_1555_; 
lean_dec_ref_known(v___x_1551_, 1);
v___x_1552_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16_spec__20___closed__0));
v___x_1553_ = ((size_t)1ULL);
v___x_1554_ = lean_usize_add(v_i_1543_, v___x_1553_);
v___x_1555_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16_spec__20(v_as_1541_, v_sz_1542_, v___x_1554_, v___x_1552_);
return v___x_1555_;
}
else
{
lean_object* v_a_1556_; lean_object* v___x_1558_; uint8_t v_isShared_1559_; uint8_t v_isSharedCheck_1563_; 
v_a_1556_ = lean_ctor_get(v___x_1551_, 0);
v_isSharedCheck_1563_ = !lean_is_exclusive(v___x_1551_);
if (v_isSharedCheck_1563_ == 0)
{
v___x_1558_ = v___x_1551_;
v_isShared_1559_ = v_isSharedCheck_1563_;
goto v_resetjp_1557_;
}
else
{
lean_inc(v_a_1556_);
lean_dec(v___x_1551_);
v___x_1558_ = lean_box(0);
v_isShared_1559_ = v_isSharedCheck_1563_;
goto v_resetjp_1557_;
}
v_resetjp_1557_:
{
lean_object* v___x_1561_; 
if (v_isShared_1559_ == 0)
{
v___x_1561_ = v___x_1558_;
goto v_reusejp_1560_;
}
else
{
lean_object* v_reuseFailAlloc_1562_; 
v_reuseFailAlloc_1562_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1562_, 0, v_a_1556_);
v___x_1561_ = v_reuseFailAlloc_1562_;
goto v_reusejp_1560_;
}
v_reusejp_1560_:
{
return v___x_1561_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16___boxed(lean_object* v_as_1564_, lean_object* v_sz_1565_, lean_object* v_i_1566_, lean_object* v_b_1567_, lean_object* v___y_1568_){
_start:
{
size_t v_sz_boxed_1569_; size_t v_i_boxed_1570_; lean_object* v_res_1571_; 
v_sz_boxed_1569_ = lean_unbox_usize(v_sz_1565_);
lean_dec(v_sz_1565_);
v_i_boxed_1570_ = lean_unbox_usize(v_i_1566_);
lean_dec(v_i_1566_);
v_res_1571_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16(v_as_1564_, v_sz_boxed_1569_, v_i_boxed_1570_, v_b_1567_);
lean_dec_ref(v_as_1564_);
return v_res_1571_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00main_spec__9(lean_object* v_t_1572_, lean_object* v_init_1573_){
_start:
{
lean_object* v_root_1575_; lean_object* v_tail_1576_; lean_object* v___x_1577_; 
v_root_1575_ = lean_ctor_get(v_t_1572_, 0);
v_tail_1576_ = lean_ctor_get(v_t_1572_, 1);
v___x_1577_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15(v_init_1573_, v_root_1575_, v_init_1573_);
if (lean_obj_tag(v___x_1577_) == 0)
{
lean_object* v_a_1578_; lean_object* v___x_1580_; uint8_t v_isShared_1581_; uint8_t v_isSharedCheck_1614_; 
v_a_1578_ = lean_ctor_get(v___x_1577_, 0);
v_isSharedCheck_1614_ = !lean_is_exclusive(v___x_1577_);
if (v_isSharedCheck_1614_ == 0)
{
v___x_1580_ = v___x_1577_;
v_isShared_1581_ = v_isSharedCheck_1614_;
goto v_resetjp_1579_;
}
else
{
lean_inc(v_a_1578_);
lean_dec(v___x_1577_);
v___x_1580_ = lean_box(0);
v_isShared_1581_ = v_isSharedCheck_1614_;
goto v_resetjp_1579_;
}
v_resetjp_1579_:
{
if (lean_obj_tag(v_a_1578_) == 0)
{
lean_object* v_a_1582_; lean_object* v___x_1584_; 
v_a_1582_ = lean_ctor_get(v_a_1578_, 0);
lean_inc(v_a_1582_);
lean_dec_ref_known(v_a_1578_, 1);
if (v_isShared_1581_ == 0)
{
lean_ctor_set(v___x_1580_, 0, v_a_1582_);
v___x_1584_ = v___x_1580_;
goto v_reusejp_1583_;
}
else
{
lean_object* v_reuseFailAlloc_1585_; 
v_reuseFailAlloc_1585_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1585_, 0, v_a_1582_);
v___x_1584_ = v_reuseFailAlloc_1585_;
goto v_reusejp_1583_;
}
v_reusejp_1583_:
{
return v___x_1584_;
}
}
else
{
lean_object* v_a_1586_; lean_object* v___x_1587_; lean_object* v___x_1588_; size_t v_sz_1589_; size_t v___x_1590_; lean_object* v___x_1591_; 
lean_del_object(v___x_1580_);
v_a_1586_ = lean_ctor_get(v_a_1578_, 0);
lean_inc(v_a_1586_);
lean_dec_ref_known(v_a_1578_, 1);
v___x_1587_ = lean_box(0);
v___x_1588_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1588_, 0, v___x_1587_);
lean_ctor_set(v___x_1588_, 1, v_a_1586_);
v_sz_1589_ = lean_array_size(v_tail_1576_);
v___x_1590_ = ((size_t)0ULL);
v___x_1591_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16(v_tail_1576_, v_sz_1589_, v___x_1590_, v___x_1588_);
if (lean_obj_tag(v___x_1591_) == 0)
{
lean_object* v_a_1592_; lean_object* v___x_1594_; uint8_t v_isShared_1595_; uint8_t v_isSharedCheck_1605_; 
v_a_1592_ = lean_ctor_get(v___x_1591_, 0);
v_isSharedCheck_1605_ = !lean_is_exclusive(v___x_1591_);
if (v_isSharedCheck_1605_ == 0)
{
v___x_1594_ = v___x_1591_;
v_isShared_1595_ = v_isSharedCheck_1605_;
goto v_resetjp_1593_;
}
else
{
lean_inc(v_a_1592_);
lean_dec(v___x_1591_);
v___x_1594_ = lean_box(0);
v_isShared_1595_ = v_isSharedCheck_1605_;
goto v_resetjp_1593_;
}
v_resetjp_1593_:
{
lean_object* v_fst_1596_; 
v_fst_1596_ = lean_ctor_get(v_a_1592_, 0);
if (lean_obj_tag(v_fst_1596_) == 0)
{
lean_object* v_snd_1597_; lean_object* v___x_1599_; 
v_snd_1597_ = lean_ctor_get(v_a_1592_, 1);
lean_inc(v_snd_1597_);
lean_dec(v_a_1592_);
if (v_isShared_1595_ == 0)
{
lean_ctor_set(v___x_1594_, 0, v_snd_1597_);
v___x_1599_ = v___x_1594_;
goto v_reusejp_1598_;
}
else
{
lean_object* v_reuseFailAlloc_1600_; 
v_reuseFailAlloc_1600_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1600_, 0, v_snd_1597_);
v___x_1599_ = v_reuseFailAlloc_1600_;
goto v_reusejp_1598_;
}
v_reusejp_1598_:
{
return v___x_1599_;
}
}
else
{
lean_object* v_val_1601_; lean_object* v___x_1603_; 
lean_inc_ref(v_fst_1596_);
lean_dec(v_a_1592_);
v_val_1601_ = lean_ctor_get(v_fst_1596_, 0);
lean_inc(v_val_1601_);
lean_dec_ref_known(v_fst_1596_, 1);
if (v_isShared_1595_ == 0)
{
lean_ctor_set(v___x_1594_, 0, v_val_1601_);
v___x_1603_ = v___x_1594_;
goto v_reusejp_1602_;
}
else
{
lean_object* v_reuseFailAlloc_1604_; 
v_reuseFailAlloc_1604_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1604_, 0, v_val_1601_);
v___x_1603_ = v_reuseFailAlloc_1604_;
goto v_reusejp_1602_;
}
v_reusejp_1602_:
{
return v___x_1603_;
}
}
}
}
else
{
lean_object* v_a_1606_; lean_object* v___x_1608_; uint8_t v_isShared_1609_; uint8_t v_isSharedCheck_1613_; 
v_a_1606_ = lean_ctor_get(v___x_1591_, 0);
v_isSharedCheck_1613_ = !lean_is_exclusive(v___x_1591_);
if (v_isSharedCheck_1613_ == 0)
{
v___x_1608_ = v___x_1591_;
v_isShared_1609_ = v_isSharedCheck_1613_;
goto v_resetjp_1607_;
}
else
{
lean_inc(v_a_1606_);
lean_dec(v___x_1591_);
v___x_1608_ = lean_box(0);
v_isShared_1609_ = v_isSharedCheck_1613_;
goto v_resetjp_1607_;
}
v_resetjp_1607_:
{
lean_object* v___x_1611_; 
if (v_isShared_1609_ == 0)
{
v___x_1611_ = v___x_1608_;
goto v_reusejp_1610_;
}
else
{
lean_object* v_reuseFailAlloc_1612_; 
v_reuseFailAlloc_1612_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1612_, 0, v_a_1606_);
v___x_1611_ = v_reuseFailAlloc_1612_;
goto v_reusejp_1610_;
}
v_reusejp_1610_:
{
return v___x_1611_;
}
}
}
}
}
}
else
{
lean_object* v_a_1615_; lean_object* v___x_1617_; uint8_t v_isShared_1618_; uint8_t v_isSharedCheck_1622_; 
v_a_1615_ = lean_ctor_get(v___x_1577_, 0);
v_isSharedCheck_1622_ = !lean_is_exclusive(v___x_1577_);
if (v_isSharedCheck_1622_ == 0)
{
v___x_1617_ = v___x_1577_;
v_isShared_1618_ = v_isSharedCheck_1622_;
goto v_resetjp_1616_;
}
else
{
lean_inc(v_a_1615_);
lean_dec(v___x_1577_);
v___x_1617_ = lean_box(0);
v_isShared_1618_ = v_isSharedCheck_1622_;
goto v_resetjp_1616_;
}
v_resetjp_1616_:
{
lean_object* v___x_1620_; 
if (v_isShared_1618_ == 0)
{
v___x_1620_ = v___x_1617_;
goto v_reusejp_1619_;
}
else
{
lean_object* v_reuseFailAlloc_1621_; 
v_reuseFailAlloc_1621_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1621_, 0, v_a_1615_);
v___x_1620_ = v_reuseFailAlloc_1621_;
goto v_reusejp_1619_;
}
v_reusejp_1619_:
{
return v___x_1620_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00main_spec__9___boxed(lean_object* v_t_1623_, lean_object* v_init_1624_, lean_object* v___y_1625_){
_start:
{
lean_object* v_res_1626_; 
v_res_1626_ = l_Lean_PersistentArray_forIn___at___00main_spec__9(v_t_1623_, v_init_1624_);
lean_dec_ref(v_t_1623_);
return v_res_1626_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32_spec__45___redArg(lean_object* v_as_1627_, size_t v_sz_1628_, size_t v_i_1629_, lean_object* v_b_1630_, lean_object* v___y_1631_){
_start:
{
uint8_t v___x_1633_; 
v___x_1633_ = lean_usize_dec_lt(v_i_1629_, v_sz_1628_);
if (v___x_1633_ == 0)
{
lean_object* v___x_1634_; 
v___x_1634_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1634_, 0, v_b_1630_);
return v___x_1634_;
}
else
{
uint8_t v___x_1635_; lean_object* v_a_1636_; lean_object* v___x_1637_; lean_object* v_ref_1638_; lean_object* v___x_1639_; 
lean_dec_ref(v_b_1630_);
v___x_1635_ = 0;
v_a_1636_ = lean_array_uget_borrowed(v_as_1627_, v_i_1629_);
lean_inc(v_a_1636_);
v___x_1637_ = l_Lean_Message_toString(v_a_1636_, v___x_1635_);
v_ref_1638_ = lean_ctor_get(v___y_1631_, 2);
v___x_1639_ = l_IO_eprintln___at___00main_spec__8(v___x_1637_);
if (lean_obj_tag(v___x_1639_) == 0)
{
lean_object* v___x_1640_; size_t v___x_1641_; size_t v___x_1642_; 
lean_dec_ref_known(v___x_1639_, 1);
v___x_1640_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16_spec__20___closed__0));
v___x_1641_ = ((size_t)1ULL);
v___x_1642_ = lean_usize_add(v_i_1629_, v___x_1641_);
v_i_1629_ = v___x_1642_;
v_b_1630_ = v___x_1640_;
goto _start;
}
else
{
lean_object* v_a_1644_; lean_object* v___x_1646_; uint8_t v_isShared_1647_; uint8_t v_isSharedCheck_1655_; 
v_a_1644_ = lean_ctor_get(v___x_1639_, 0);
v_isSharedCheck_1655_ = !lean_is_exclusive(v___x_1639_);
if (v_isSharedCheck_1655_ == 0)
{
v___x_1646_ = v___x_1639_;
v_isShared_1647_ = v_isSharedCheck_1655_;
goto v_resetjp_1645_;
}
else
{
lean_inc(v_a_1644_);
lean_dec(v___x_1639_);
v___x_1646_ = lean_box(0);
v_isShared_1647_ = v_isSharedCheck_1655_;
goto v_resetjp_1645_;
}
v_resetjp_1645_:
{
lean_object* v___x_1648_; lean_object* v___x_1649_; lean_object* v___x_1650_; lean_object* v___x_1651_; lean_object* v___x_1653_; 
v___x_1648_ = lean_io_error_to_string(v_a_1644_);
v___x_1649_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1649_, 0, v___x_1648_);
v___x_1650_ = l_Lean_MessageData_ofFormat(v___x_1649_);
lean_inc(v_ref_1638_);
v___x_1651_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1651_, 0, v_ref_1638_);
lean_ctor_set(v___x_1651_, 1, v___x_1650_);
if (v_isShared_1647_ == 0)
{
lean_ctor_set(v___x_1646_, 0, v___x_1651_);
v___x_1653_ = v___x_1646_;
goto v_reusejp_1652_;
}
else
{
lean_object* v_reuseFailAlloc_1654_; 
v_reuseFailAlloc_1654_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1654_, 0, v___x_1651_);
v___x_1653_ = v_reuseFailAlloc_1654_;
goto v_reusejp_1652_;
}
v_reusejp_1652_:
{
return v___x_1653_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32_spec__45___redArg___boxed(lean_object* v_as_1656_, lean_object* v_sz_1657_, lean_object* v_i_1658_, lean_object* v_b_1659_, lean_object* v___y_1660_, lean_object* v___y_1661_){
_start:
{
size_t v_sz_boxed_1662_; size_t v_i_boxed_1663_; lean_object* v_res_1664_; 
v_sz_boxed_1662_ = lean_unbox_usize(v_sz_1657_);
lean_dec(v_sz_1657_);
v_i_boxed_1663_ = lean_unbox_usize(v_i_1658_);
lean_dec(v_i_1658_);
v_res_1664_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32_spec__45___redArg(v_as_1656_, v_sz_boxed_1662_, v_i_boxed_1663_, v_b_1659_, v___y_1660_);
lean_dec_ref(v___y_1660_);
lean_dec_ref(v_as_1656_);
return v_res_1664_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32(lean_object* v_as_1665_, size_t v_sz_1666_, size_t v_i_1667_, lean_object* v_b_1668_, lean_object* v___y_1669_, lean_object* v___y_1670_){
_start:
{
uint8_t v___x_1672_; 
v___x_1672_ = lean_usize_dec_lt(v_i_1667_, v_sz_1666_);
if (v___x_1672_ == 0)
{
lean_object* v___x_1673_; 
v___x_1673_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1673_, 0, v_b_1668_);
return v___x_1673_;
}
else
{
uint8_t v___x_1674_; lean_object* v_a_1675_; lean_object* v___x_1676_; lean_object* v_ref_1677_; lean_object* v___x_1678_; 
lean_dec_ref(v_b_1668_);
v___x_1674_ = 0;
v_a_1675_ = lean_array_uget_borrowed(v_as_1665_, v_i_1667_);
lean_inc(v_a_1675_);
v___x_1676_ = l_Lean_Message_toString(v_a_1675_, v___x_1674_);
v_ref_1677_ = lean_ctor_get(v___y_1669_, 2);
v___x_1678_ = l_IO_eprintln___at___00main_spec__8(v___x_1676_);
if (lean_obj_tag(v___x_1678_) == 0)
{
lean_object* v___x_1679_; size_t v___x_1680_; size_t v___x_1681_; lean_object* v___x_1682_; 
lean_dec_ref_known(v___x_1678_, 1);
v___x_1679_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16_spec__20___closed__0));
v___x_1680_ = ((size_t)1ULL);
v___x_1681_ = lean_usize_add(v_i_1667_, v___x_1680_);
v___x_1682_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32_spec__45___redArg(v_as_1665_, v_sz_1666_, v___x_1681_, v___x_1679_, v___y_1669_);
return v___x_1682_;
}
else
{
lean_object* v_a_1683_; lean_object* v___x_1685_; uint8_t v_isShared_1686_; uint8_t v_isSharedCheck_1694_; 
v_a_1683_ = lean_ctor_get(v___x_1678_, 0);
v_isSharedCheck_1694_ = !lean_is_exclusive(v___x_1678_);
if (v_isSharedCheck_1694_ == 0)
{
v___x_1685_ = v___x_1678_;
v_isShared_1686_ = v_isSharedCheck_1694_;
goto v_resetjp_1684_;
}
else
{
lean_inc(v_a_1683_);
lean_dec(v___x_1678_);
v___x_1685_ = lean_box(0);
v_isShared_1686_ = v_isSharedCheck_1694_;
goto v_resetjp_1684_;
}
v_resetjp_1684_:
{
lean_object* v___x_1687_; lean_object* v___x_1688_; lean_object* v___x_1689_; lean_object* v___x_1690_; lean_object* v___x_1692_; 
v___x_1687_ = lean_io_error_to_string(v_a_1683_);
v___x_1688_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1688_, 0, v___x_1687_);
v___x_1689_ = l_Lean_MessageData_ofFormat(v___x_1688_);
lean_inc(v_ref_1677_);
v___x_1690_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1690_, 0, v_ref_1677_);
lean_ctor_set(v___x_1690_, 1, v___x_1689_);
if (v_isShared_1686_ == 0)
{
lean_ctor_set(v___x_1685_, 0, v___x_1690_);
v___x_1692_ = v___x_1685_;
goto v_reusejp_1691_;
}
else
{
lean_object* v_reuseFailAlloc_1693_; 
v_reuseFailAlloc_1693_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1693_, 0, v___x_1690_);
v___x_1692_ = v_reuseFailAlloc_1693_;
goto v_reusejp_1691_;
}
v_reusejp_1691_:
{
return v___x_1692_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32___boxed(lean_object* v_as_1695_, lean_object* v_sz_1696_, lean_object* v_i_1697_, lean_object* v_b_1698_, lean_object* v___y_1699_, lean_object* v___y_1700_, lean_object* v___y_1701_){
_start:
{
size_t v_sz_boxed_1702_; size_t v_i_boxed_1703_; lean_object* v_res_1704_; 
v_sz_boxed_1702_ = lean_unbox_usize(v_sz_1696_);
lean_dec(v_sz_1696_);
v_i_boxed_1703_ = lean_unbox_usize(v_i_1697_);
lean_dec(v_i_1697_);
v_res_1704_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32(v_as_1695_, v_sz_boxed_1702_, v_i_boxed_1703_, v_b_1698_, v___y_1699_, v___y_1700_);
lean_dec(v___y_1700_);
lean_dec_ref(v___y_1699_);
lean_dec_ref(v_as_1695_);
return v_res_1704_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__43_spec__57___redArg(lean_object* v_as_1705_, size_t v_sz_1706_, size_t v_i_1707_, lean_object* v_b_1708_, lean_object* v___y_1709_){
_start:
{
uint8_t v___x_1711_; 
v___x_1711_ = lean_usize_dec_lt(v_i_1707_, v_sz_1706_);
if (v___x_1711_ == 0)
{
lean_object* v___x_1712_; 
v___x_1712_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1712_, 0, v_b_1708_);
return v___x_1712_;
}
else
{
uint8_t v___x_1713_; lean_object* v_a_1714_; lean_object* v___x_1715_; lean_object* v_ref_1716_; lean_object* v___x_1717_; 
lean_dec_ref(v_b_1708_);
v___x_1713_ = 0;
v_a_1714_ = lean_array_uget_borrowed(v_as_1705_, v_i_1707_);
lean_inc(v_a_1714_);
v___x_1715_ = l_Lean_Message_toString(v_a_1714_, v___x_1713_);
v_ref_1716_ = lean_ctor_get(v___y_1709_, 2);
v___x_1717_ = l_IO_eprintln___at___00main_spec__8(v___x_1715_);
if (lean_obj_tag(v___x_1717_) == 0)
{
lean_object* v___x_1718_; size_t v___x_1719_; size_t v___x_1720_; 
lean_dec_ref_known(v___x_1717_, 1);
v___x_1718_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18_spec__33___closed__0));
v___x_1719_ = ((size_t)1ULL);
v___x_1720_ = lean_usize_add(v_i_1707_, v___x_1719_);
v_i_1707_ = v___x_1720_;
v_b_1708_ = v___x_1718_;
goto _start;
}
else
{
lean_object* v_a_1722_; lean_object* v___x_1724_; uint8_t v_isShared_1725_; uint8_t v_isSharedCheck_1733_; 
v_a_1722_ = lean_ctor_get(v___x_1717_, 0);
v_isSharedCheck_1733_ = !lean_is_exclusive(v___x_1717_);
if (v_isSharedCheck_1733_ == 0)
{
v___x_1724_ = v___x_1717_;
v_isShared_1725_ = v_isSharedCheck_1733_;
goto v_resetjp_1723_;
}
else
{
lean_inc(v_a_1722_);
lean_dec(v___x_1717_);
v___x_1724_ = lean_box(0);
v_isShared_1725_ = v_isSharedCheck_1733_;
goto v_resetjp_1723_;
}
v_resetjp_1723_:
{
lean_object* v___x_1726_; lean_object* v___x_1727_; lean_object* v___x_1728_; lean_object* v___x_1729_; lean_object* v___x_1731_; 
v___x_1726_ = lean_io_error_to_string(v_a_1722_);
v___x_1727_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1727_, 0, v___x_1726_);
v___x_1728_ = l_Lean_MessageData_ofFormat(v___x_1727_);
lean_inc(v_ref_1716_);
v___x_1729_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1729_, 0, v_ref_1716_);
lean_ctor_set(v___x_1729_, 1, v___x_1728_);
if (v_isShared_1725_ == 0)
{
lean_ctor_set(v___x_1724_, 0, v___x_1729_);
v___x_1731_ = v___x_1724_;
goto v_reusejp_1730_;
}
else
{
lean_object* v_reuseFailAlloc_1732_; 
v_reuseFailAlloc_1732_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1732_, 0, v___x_1729_);
v___x_1731_ = v_reuseFailAlloc_1732_;
goto v_reusejp_1730_;
}
v_reusejp_1730_:
{
return v___x_1731_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__43_spec__57___redArg___boxed(lean_object* v_as_1734_, lean_object* v_sz_1735_, lean_object* v_i_1736_, lean_object* v_b_1737_, lean_object* v___y_1738_, lean_object* v___y_1739_){
_start:
{
size_t v_sz_boxed_1740_; size_t v_i_boxed_1741_; lean_object* v_res_1742_; 
v_sz_boxed_1740_ = lean_unbox_usize(v_sz_1735_);
lean_dec(v_sz_1735_);
v_i_boxed_1741_ = lean_unbox_usize(v_i_1736_);
lean_dec(v_i_1736_);
v_res_1742_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__43_spec__57___redArg(v_as_1734_, v_sz_boxed_1740_, v_i_boxed_1741_, v_b_1737_, v___y_1738_);
lean_dec_ref(v___y_1738_);
lean_dec_ref(v_as_1734_);
return v_res_1742_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__43(lean_object* v_as_1743_, size_t v_sz_1744_, size_t v_i_1745_, lean_object* v_b_1746_, lean_object* v___y_1747_, lean_object* v___y_1748_){
_start:
{
uint8_t v___x_1750_; 
v___x_1750_ = lean_usize_dec_lt(v_i_1745_, v_sz_1744_);
if (v___x_1750_ == 0)
{
lean_object* v___x_1751_; 
v___x_1751_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1751_, 0, v_b_1746_);
return v___x_1751_;
}
else
{
uint8_t v___x_1752_; lean_object* v_a_1753_; lean_object* v___x_1754_; lean_object* v_ref_1755_; lean_object* v___x_1756_; 
lean_dec_ref(v_b_1746_);
v___x_1752_ = 0;
v_a_1753_ = lean_array_uget_borrowed(v_as_1743_, v_i_1745_);
lean_inc(v_a_1753_);
v___x_1754_ = l_Lean_Message_toString(v_a_1753_, v___x_1752_);
v_ref_1755_ = lean_ctor_get(v___y_1747_, 2);
v___x_1756_ = l_IO_eprintln___at___00main_spec__8(v___x_1754_);
if (lean_obj_tag(v___x_1756_) == 0)
{
lean_object* v___x_1757_; size_t v___x_1758_; size_t v___x_1759_; lean_object* v___x_1760_; 
lean_dec_ref_known(v___x_1756_, 1);
v___x_1757_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18_spec__33___closed__0));
v___x_1758_ = ((size_t)1ULL);
v___x_1759_ = lean_usize_add(v_i_1745_, v___x_1758_);
v___x_1760_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__43_spec__57___redArg(v_as_1743_, v_sz_1744_, v___x_1759_, v___x_1757_, v___y_1747_);
return v___x_1760_;
}
else
{
lean_object* v_a_1761_; lean_object* v___x_1763_; uint8_t v_isShared_1764_; uint8_t v_isSharedCheck_1772_; 
v_a_1761_ = lean_ctor_get(v___x_1756_, 0);
v_isSharedCheck_1772_ = !lean_is_exclusive(v___x_1756_);
if (v_isSharedCheck_1772_ == 0)
{
v___x_1763_ = v___x_1756_;
v_isShared_1764_ = v_isSharedCheck_1772_;
goto v_resetjp_1762_;
}
else
{
lean_inc(v_a_1761_);
lean_dec(v___x_1756_);
v___x_1763_ = lean_box(0);
v_isShared_1764_ = v_isSharedCheck_1772_;
goto v_resetjp_1762_;
}
v_resetjp_1762_:
{
lean_object* v___x_1765_; lean_object* v___x_1766_; lean_object* v___x_1767_; lean_object* v___x_1768_; lean_object* v___x_1770_; 
v___x_1765_ = lean_io_error_to_string(v_a_1761_);
v___x_1766_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1766_, 0, v___x_1765_);
v___x_1767_ = l_Lean_MessageData_ofFormat(v___x_1766_);
lean_inc(v_ref_1755_);
v___x_1768_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1768_, 0, v_ref_1755_);
lean_ctor_set(v___x_1768_, 1, v___x_1767_);
if (v_isShared_1764_ == 0)
{
lean_ctor_set(v___x_1763_, 0, v___x_1768_);
v___x_1770_ = v___x_1763_;
goto v_reusejp_1769_;
}
else
{
lean_object* v_reuseFailAlloc_1771_; 
v_reuseFailAlloc_1771_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1771_, 0, v___x_1768_);
v___x_1770_ = v_reuseFailAlloc_1771_;
goto v_reusejp_1769_;
}
v_reusejp_1769_:
{
return v___x_1770_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__43___boxed(lean_object* v_as_1773_, lean_object* v_sz_1774_, lean_object* v_i_1775_, lean_object* v_b_1776_, lean_object* v___y_1777_, lean_object* v___y_1778_, lean_object* v___y_1779_){
_start:
{
size_t v_sz_boxed_1780_; size_t v_i_boxed_1781_; lean_object* v_res_1782_; 
v_sz_boxed_1780_ = lean_unbox_usize(v_sz_1774_);
lean_dec(v_sz_1774_);
v_i_boxed_1781_ = lean_unbox_usize(v_i_1775_);
lean_dec(v_i_1775_);
v_res_1782_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__43(v_as_1773_, v_sz_boxed_1780_, v_i_boxed_1781_, v_b_1776_, v___y_1777_, v___y_1778_);
lean_dec(v___y_1778_);
lean_dec_ref(v___y_1777_);
lean_dec_ref(v_as_1773_);
return v_res_1782_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31(lean_object* v_init_1783_, lean_object* v_n_1784_, lean_object* v_b_1785_, lean_object* v___y_1786_, lean_object* v___y_1787_){
_start:
{
if (lean_obj_tag(v_n_1784_) == 0)
{
lean_object* v_cs_1789_; lean_object* v___x_1790_; lean_object* v___x_1791_; size_t v_sz_1792_; size_t v___x_1793_; lean_object* v___x_1794_; 
v_cs_1789_ = lean_ctor_get(v_n_1784_, 0);
v___x_1790_ = lean_box(0);
v___x_1791_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1791_, 0, v___x_1790_);
lean_ctor_set(v___x_1791_, 1, v_b_1785_);
v_sz_1792_ = lean_array_size(v_cs_1789_);
v___x_1793_ = ((size_t)0ULL);
v___x_1794_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__42(v_init_1783_, v_cs_1789_, v_sz_1792_, v___x_1793_, v___x_1791_, v___y_1786_, v___y_1787_);
if (lean_obj_tag(v___x_1794_) == 0)
{
lean_object* v_a_1795_; lean_object* v___x_1797_; uint8_t v_isShared_1798_; uint8_t v_isSharedCheck_1809_; 
v_a_1795_ = lean_ctor_get(v___x_1794_, 0);
v_isSharedCheck_1809_ = !lean_is_exclusive(v___x_1794_);
if (v_isSharedCheck_1809_ == 0)
{
v___x_1797_ = v___x_1794_;
v_isShared_1798_ = v_isSharedCheck_1809_;
goto v_resetjp_1796_;
}
else
{
lean_inc(v_a_1795_);
lean_dec(v___x_1794_);
v___x_1797_ = lean_box(0);
v_isShared_1798_ = v_isSharedCheck_1809_;
goto v_resetjp_1796_;
}
v_resetjp_1796_:
{
lean_object* v_fst_1799_; 
v_fst_1799_ = lean_ctor_get(v_a_1795_, 0);
if (lean_obj_tag(v_fst_1799_) == 0)
{
lean_object* v_snd_1800_; lean_object* v___x_1801_; lean_object* v___x_1803_; 
v_snd_1800_ = lean_ctor_get(v_a_1795_, 1);
lean_inc(v_snd_1800_);
lean_dec(v_a_1795_);
v___x_1801_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1801_, 0, v_snd_1800_);
if (v_isShared_1798_ == 0)
{
lean_ctor_set(v___x_1797_, 0, v___x_1801_);
v___x_1803_ = v___x_1797_;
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
else
{
lean_object* v_val_1805_; lean_object* v___x_1807_; 
lean_inc_ref(v_fst_1799_);
lean_dec(v_a_1795_);
v_val_1805_ = lean_ctor_get(v_fst_1799_, 0);
lean_inc(v_val_1805_);
lean_dec_ref_known(v_fst_1799_, 1);
if (v_isShared_1798_ == 0)
{
lean_ctor_set(v___x_1797_, 0, v_val_1805_);
v___x_1807_ = v___x_1797_;
goto v_reusejp_1806_;
}
else
{
lean_object* v_reuseFailAlloc_1808_; 
v_reuseFailAlloc_1808_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1808_, 0, v_val_1805_);
v___x_1807_ = v_reuseFailAlloc_1808_;
goto v_reusejp_1806_;
}
v_reusejp_1806_:
{
return v___x_1807_;
}
}
}
}
else
{
lean_object* v_a_1810_; lean_object* v___x_1812_; uint8_t v_isShared_1813_; uint8_t v_isSharedCheck_1817_; 
v_a_1810_ = lean_ctor_get(v___x_1794_, 0);
v_isSharedCheck_1817_ = !lean_is_exclusive(v___x_1794_);
if (v_isSharedCheck_1817_ == 0)
{
v___x_1812_ = v___x_1794_;
v_isShared_1813_ = v_isSharedCheck_1817_;
goto v_resetjp_1811_;
}
else
{
lean_inc(v_a_1810_);
lean_dec(v___x_1794_);
v___x_1812_ = lean_box(0);
v_isShared_1813_ = v_isSharedCheck_1817_;
goto v_resetjp_1811_;
}
v_resetjp_1811_:
{
lean_object* v___x_1815_; 
if (v_isShared_1813_ == 0)
{
v___x_1815_ = v___x_1812_;
goto v_reusejp_1814_;
}
else
{
lean_object* v_reuseFailAlloc_1816_; 
v_reuseFailAlloc_1816_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1816_, 0, v_a_1810_);
v___x_1815_ = v_reuseFailAlloc_1816_;
goto v_reusejp_1814_;
}
v_reusejp_1814_:
{
return v___x_1815_;
}
}
}
}
else
{
lean_object* v_vs_1818_; lean_object* v___x_1819_; lean_object* v___x_1820_; size_t v_sz_1821_; size_t v___x_1822_; lean_object* v___x_1823_; 
v_vs_1818_ = lean_ctor_get(v_n_1784_, 0);
v___x_1819_ = lean_box(0);
v___x_1820_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1820_, 0, v___x_1819_);
lean_ctor_set(v___x_1820_, 1, v_b_1785_);
v_sz_1821_ = lean_array_size(v_vs_1818_);
v___x_1822_ = ((size_t)0ULL);
v___x_1823_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__43(v_vs_1818_, v_sz_1821_, v___x_1822_, v___x_1820_, v___y_1786_, v___y_1787_);
if (lean_obj_tag(v___x_1823_) == 0)
{
lean_object* v_a_1824_; lean_object* v___x_1826_; uint8_t v_isShared_1827_; uint8_t v_isSharedCheck_1838_; 
v_a_1824_ = lean_ctor_get(v___x_1823_, 0);
v_isSharedCheck_1838_ = !lean_is_exclusive(v___x_1823_);
if (v_isSharedCheck_1838_ == 0)
{
v___x_1826_ = v___x_1823_;
v_isShared_1827_ = v_isSharedCheck_1838_;
goto v_resetjp_1825_;
}
else
{
lean_inc(v_a_1824_);
lean_dec(v___x_1823_);
v___x_1826_ = lean_box(0);
v_isShared_1827_ = v_isSharedCheck_1838_;
goto v_resetjp_1825_;
}
v_resetjp_1825_:
{
lean_object* v_fst_1828_; 
v_fst_1828_ = lean_ctor_get(v_a_1824_, 0);
if (lean_obj_tag(v_fst_1828_) == 0)
{
lean_object* v_snd_1829_; lean_object* v___x_1830_; lean_object* v___x_1832_; 
v_snd_1829_ = lean_ctor_get(v_a_1824_, 1);
lean_inc(v_snd_1829_);
lean_dec(v_a_1824_);
v___x_1830_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1830_, 0, v_snd_1829_);
if (v_isShared_1827_ == 0)
{
lean_ctor_set(v___x_1826_, 0, v___x_1830_);
v___x_1832_ = v___x_1826_;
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
else
{
lean_object* v_val_1834_; lean_object* v___x_1836_; 
lean_inc_ref(v_fst_1828_);
lean_dec(v_a_1824_);
v_val_1834_ = lean_ctor_get(v_fst_1828_, 0);
lean_inc(v_val_1834_);
lean_dec_ref_known(v_fst_1828_, 1);
if (v_isShared_1827_ == 0)
{
lean_ctor_set(v___x_1826_, 0, v_val_1834_);
v___x_1836_ = v___x_1826_;
goto v_reusejp_1835_;
}
else
{
lean_object* v_reuseFailAlloc_1837_; 
v_reuseFailAlloc_1837_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1837_, 0, v_val_1834_);
v___x_1836_ = v_reuseFailAlloc_1837_;
goto v_reusejp_1835_;
}
v_reusejp_1835_:
{
return v___x_1836_;
}
}
}
}
else
{
lean_object* v_a_1839_; lean_object* v___x_1841_; uint8_t v_isShared_1842_; uint8_t v_isSharedCheck_1846_; 
v_a_1839_ = lean_ctor_get(v___x_1823_, 0);
v_isSharedCheck_1846_ = !lean_is_exclusive(v___x_1823_);
if (v_isSharedCheck_1846_ == 0)
{
v___x_1841_ = v___x_1823_;
v_isShared_1842_ = v_isSharedCheck_1846_;
goto v_resetjp_1840_;
}
else
{
lean_inc(v_a_1839_);
lean_dec(v___x_1823_);
v___x_1841_ = lean_box(0);
v_isShared_1842_ = v_isSharedCheck_1846_;
goto v_resetjp_1840_;
}
v_resetjp_1840_:
{
lean_object* v___x_1844_; 
if (v_isShared_1842_ == 0)
{
v___x_1844_ = v___x_1841_;
goto v_reusejp_1843_;
}
else
{
lean_object* v_reuseFailAlloc_1845_; 
v_reuseFailAlloc_1845_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1845_, 0, v_a_1839_);
v___x_1844_ = v_reuseFailAlloc_1845_;
goto v_reusejp_1843_;
}
v_reusejp_1843_:
{
return v___x_1844_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__42(lean_object* v_init_1847_, lean_object* v_as_1848_, size_t v_sz_1849_, size_t v_i_1850_, lean_object* v_b_1851_, lean_object* v___y_1852_, lean_object* v___y_1853_){
_start:
{
uint8_t v___x_1855_; 
v___x_1855_ = lean_usize_dec_lt(v_i_1850_, v_sz_1849_);
if (v___x_1855_ == 0)
{
lean_object* v___x_1856_; 
v___x_1856_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1856_, 0, v_b_1851_);
return v___x_1856_;
}
else
{
lean_object* v_snd_1857_; lean_object* v___x_1859_; uint8_t v_isShared_1860_; uint8_t v_isSharedCheck_1891_; 
v_snd_1857_ = lean_ctor_get(v_b_1851_, 1);
v_isSharedCheck_1891_ = !lean_is_exclusive(v_b_1851_);
if (v_isSharedCheck_1891_ == 0)
{
lean_object* v_unused_1892_; 
v_unused_1892_ = lean_ctor_get(v_b_1851_, 0);
lean_dec(v_unused_1892_);
v___x_1859_ = v_b_1851_;
v_isShared_1860_ = v_isSharedCheck_1891_;
goto v_resetjp_1858_;
}
else
{
lean_inc(v_snd_1857_);
lean_dec(v_b_1851_);
v___x_1859_ = lean_box(0);
v_isShared_1860_ = v_isSharedCheck_1891_;
goto v_resetjp_1858_;
}
v_resetjp_1858_:
{
lean_object* v___x_1861_; lean_object* v_a_1862_; lean_object* v___x_1863_; 
v___x_1861_ = lean_box(0);
v_a_1862_ = lean_array_uget_borrowed(v_as_1848_, v_i_1850_);
lean_inc(v_snd_1857_);
v___x_1863_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31(v_init_1847_, v_a_1862_, v_snd_1857_, v___y_1852_, v___y_1853_);
if (lean_obj_tag(v___x_1863_) == 0)
{
lean_object* v_a_1864_; lean_object* v___x_1866_; uint8_t v_isShared_1867_; uint8_t v_isSharedCheck_1882_; 
v_a_1864_ = lean_ctor_get(v___x_1863_, 0);
v_isSharedCheck_1882_ = !lean_is_exclusive(v___x_1863_);
if (v_isSharedCheck_1882_ == 0)
{
v___x_1866_ = v___x_1863_;
v_isShared_1867_ = v_isSharedCheck_1882_;
goto v_resetjp_1865_;
}
else
{
lean_inc(v_a_1864_);
lean_dec(v___x_1863_);
v___x_1866_ = lean_box(0);
v_isShared_1867_ = v_isSharedCheck_1882_;
goto v_resetjp_1865_;
}
v_resetjp_1865_:
{
if (lean_obj_tag(v_a_1864_) == 0)
{
lean_object* v___x_1868_; lean_object* v___x_1870_; 
v___x_1868_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1868_, 0, v_a_1864_);
if (v_isShared_1860_ == 0)
{
lean_ctor_set(v___x_1859_, 0, v___x_1868_);
v___x_1870_ = v___x_1859_;
goto v_reusejp_1869_;
}
else
{
lean_object* v_reuseFailAlloc_1874_; 
v_reuseFailAlloc_1874_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1874_, 0, v___x_1868_);
lean_ctor_set(v_reuseFailAlloc_1874_, 1, v_snd_1857_);
v___x_1870_ = v_reuseFailAlloc_1874_;
goto v_reusejp_1869_;
}
v_reusejp_1869_:
{
lean_object* v___x_1872_; 
if (v_isShared_1867_ == 0)
{
lean_ctor_set(v___x_1866_, 0, v___x_1870_);
v___x_1872_ = v___x_1866_;
goto v_reusejp_1871_;
}
else
{
lean_object* v_reuseFailAlloc_1873_; 
v_reuseFailAlloc_1873_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1873_, 0, v___x_1870_);
v___x_1872_ = v_reuseFailAlloc_1873_;
goto v_reusejp_1871_;
}
v_reusejp_1871_:
{
return v___x_1872_;
}
}
}
else
{
lean_object* v_a_1875_; lean_object* v___x_1877_; 
lean_del_object(v___x_1866_);
lean_dec(v_snd_1857_);
v_a_1875_ = lean_ctor_get(v_a_1864_, 0);
lean_inc(v_a_1875_);
lean_dec_ref_known(v_a_1864_, 1);
if (v_isShared_1860_ == 0)
{
lean_ctor_set(v___x_1859_, 1, v_a_1875_);
lean_ctor_set(v___x_1859_, 0, v___x_1861_);
v___x_1877_ = v___x_1859_;
goto v_reusejp_1876_;
}
else
{
lean_object* v_reuseFailAlloc_1881_; 
v_reuseFailAlloc_1881_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1881_, 0, v___x_1861_);
lean_ctor_set(v_reuseFailAlloc_1881_, 1, v_a_1875_);
v___x_1877_ = v_reuseFailAlloc_1881_;
goto v_reusejp_1876_;
}
v_reusejp_1876_:
{
size_t v___x_1878_; size_t v___x_1879_; 
v___x_1878_ = ((size_t)1ULL);
v___x_1879_ = lean_usize_add(v_i_1850_, v___x_1878_);
v_i_1850_ = v___x_1879_;
v_b_1851_ = v___x_1877_;
goto _start;
}
}
}
}
else
{
lean_object* v_a_1883_; lean_object* v___x_1885_; uint8_t v_isShared_1886_; uint8_t v_isSharedCheck_1890_; 
lean_del_object(v___x_1859_);
lean_dec(v_snd_1857_);
v_a_1883_ = lean_ctor_get(v___x_1863_, 0);
v_isSharedCheck_1890_ = !lean_is_exclusive(v___x_1863_);
if (v_isSharedCheck_1890_ == 0)
{
v___x_1885_ = v___x_1863_;
v_isShared_1886_ = v_isSharedCheck_1890_;
goto v_resetjp_1884_;
}
else
{
lean_inc(v_a_1883_);
lean_dec(v___x_1863_);
v___x_1885_ = lean_box(0);
v_isShared_1886_ = v_isSharedCheck_1890_;
goto v_resetjp_1884_;
}
v_resetjp_1884_:
{
lean_object* v___x_1888_; 
if (v_isShared_1886_ == 0)
{
v___x_1888_ = v___x_1885_;
goto v_reusejp_1887_;
}
else
{
lean_object* v_reuseFailAlloc_1889_; 
v_reuseFailAlloc_1889_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1889_, 0, v_a_1883_);
v___x_1888_ = v_reuseFailAlloc_1889_;
goto v_reusejp_1887_;
}
v_reusejp_1887_:
{
return v___x_1888_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__42___boxed(lean_object* v_init_1893_, lean_object* v_as_1894_, lean_object* v_sz_1895_, lean_object* v_i_1896_, lean_object* v_b_1897_, lean_object* v___y_1898_, lean_object* v___y_1899_, lean_object* v___y_1900_){
_start:
{
size_t v_sz_boxed_1901_; size_t v_i_boxed_1902_; lean_object* v_res_1903_; 
v_sz_boxed_1901_ = lean_unbox_usize(v_sz_1895_);
lean_dec(v_sz_1895_);
v_i_boxed_1902_ = lean_unbox_usize(v_i_1896_);
lean_dec(v_i_1896_);
v_res_1903_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__42(v_init_1893_, v_as_1894_, v_sz_boxed_1901_, v_i_boxed_1902_, v_b_1897_, v___y_1898_, v___y_1899_);
lean_dec(v___y_1899_);
lean_dec_ref(v___y_1898_);
lean_dec_ref(v_as_1894_);
return v_res_1903_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31___boxed(lean_object* v_init_1904_, lean_object* v_n_1905_, lean_object* v_b_1906_, lean_object* v___y_1907_, lean_object* v___y_1908_, lean_object* v___y_1909_){
_start:
{
lean_object* v_res_1910_; 
v_res_1910_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31(v_init_1904_, v_n_1905_, v_b_1906_, v___y_1907_, v___y_1908_);
lean_dec(v___y_1908_);
lean_dec_ref(v___y_1907_);
lean_dec_ref(v_n_1905_);
return v_res_1910_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00main_spec__13(lean_object* v_t_1911_, lean_object* v_init_1912_, lean_object* v___y_1913_, lean_object* v___y_1914_){
_start:
{
lean_object* v_root_1916_; lean_object* v_tail_1917_; lean_object* v___x_1918_; 
v_root_1916_ = lean_ctor_get(v_t_1911_, 0);
v_tail_1917_ = lean_ctor_get(v_t_1911_, 1);
v___x_1918_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31(v_init_1912_, v_root_1916_, v_init_1912_, v___y_1913_, v___y_1914_);
if (lean_obj_tag(v___x_1918_) == 0)
{
lean_object* v_a_1919_; lean_object* v___x_1921_; uint8_t v_isShared_1922_; uint8_t v_isSharedCheck_1955_; 
v_a_1919_ = lean_ctor_get(v___x_1918_, 0);
v_isSharedCheck_1955_ = !lean_is_exclusive(v___x_1918_);
if (v_isSharedCheck_1955_ == 0)
{
v___x_1921_ = v___x_1918_;
v_isShared_1922_ = v_isSharedCheck_1955_;
goto v_resetjp_1920_;
}
else
{
lean_inc(v_a_1919_);
lean_dec(v___x_1918_);
v___x_1921_ = lean_box(0);
v_isShared_1922_ = v_isSharedCheck_1955_;
goto v_resetjp_1920_;
}
v_resetjp_1920_:
{
if (lean_obj_tag(v_a_1919_) == 0)
{
lean_object* v_a_1923_; lean_object* v___x_1925_; 
v_a_1923_ = lean_ctor_get(v_a_1919_, 0);
lean_inc(v_a_1923_);
lean_dec_ref_known(v_a_1919_, 1);
if (v_isShared_1922_ == 0)
{
lean_ctor_set(v___x_1921_, 0, v_a_1923_);
v___x_1925_ = v___x_1921_;
goto v_reusejp_1924_;
}
else
{
lean_object* v_reuseFailAlloc_1926_; 
v_reuseFailAlloc_1926_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1926_, 0, v_a_1923_);
v___x_1925_ = v_reuseFailAlloc_1926_;
goto v_reusejp_1924_;
}
v_reusejp_1924_:
{
return v___x_1925_;
}
}
else
{
lean_object* v_a_1927_; lean_object* v___x_1928_; lean_object* v___x_1929_; size_t v_sz_1930_; size_t v___x_1931_; lean_object* v___x_1932_; 
lean_del_object(v___x_1921_);
v_a_1927_ = lean_ctor_get(v_a_1919_, 0);
lean_inc(v_a_1927_);
lean_dec_ref_known(v_a_1919_, 1);
v___x_1928_ = lean_box(0);
v___x_1929_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1929_, 0, v___x_1928_);
lean_ctor_set(v___x_1929_, 1, v_a_1927_);
v_sz_1930_ = lean_array_size(v_tail_1917_);
v___x_1931_ = ((size_t)0ULL);
v___x_1932_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32(v_tail_1917_, v_sz_1930_, v___x_1931_, v___x_1929_, v___y_1913_, v___y_1914_);
if (lean_obj_tag(v___x_1932_) == 0)
{
lean_object* v_a_1933_; lean_object* v___x_1935_; uint8_t v_isShared_1936_; uint8_t v_isSharedCheck_1946_; 
v_a_1933_ = lean_ctor_get(v___x_1932_, 0);
v_isSharedCheck_1946_ = !lean_is_exclusive(v___x_1932_);
if (v_isSharedCheck_1946_ == 0)
{
v___x_1935_ = v___x_1932_;
v_isShared_1936_ = v_isSharedCheck_1946_;
goto v_resetjp_1934_;
}
else
{
lean_inc(v_a_1933_);
lean_dec(v___x_1932_);
v___x_1935_ = lean_box(0);
v_isShared_1936_ = v_isSharedCheck_1946_;
goto v_resetjp_1934_;
}
v_resetjp_1934_:
{
lean_object* v_fst_1937_; 
v_fst_1937_ = lean_ctor_get(v_a_1933_, 0);
if (lean_obj_tag(v_fst_1937_) == 0)
{
lean_object* v_snd_1938_; lean_object* v___x_1940_; 
v_snd_1938_ = lean_ctor_get(v_a_1933_, 1);
lean_inc(v_snd_1938_);
lean_dec(v_a_1933_);
if (v_isShared_1936_ == 0)
{
lean_ctor_set(v___x_1935_, 0, v_snd_1938_);
v___x_1940_ = v___x_1935_;
goto v_reusejp_1939_;
}
else
{
lean_object* v_reuseFailAlloc_1941_; 
v_reuseFailAlloc_1941_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1941_, 0, v_snd_1938_);
v___x_1940_ = v_reuseFailAlloc_1941_;
goto v_reusejp_1939_;
}
v_reusejp_1939_:
{
return v___x_1940_;
}
}
else
{
lean_object* v_val_1942_; lean_object* v___x_1944_; 
lean_inc_ref(v_fst_1937_);
lean_dec(v_a_1933_);
v_val_1942_ = lean_ctor_get(v_fst_1937_, 0);
lean_inc(v_val_1942_);
lean_dec_ref_known(v_fst_1937_, 1);
if (v_isShared_1936_ == 0)
{
lean_ctor_set(v___x_1935_, 0, v_val_1942_);
v___x_1944_ = v___x_1935_;
goto v_reusejp_1943_;
}
else
{
lean_object* v_reuseFailAlloc_1945_; 
v_reuseFailAlloc_1945_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1945_, 0, v_val_1942_);
v___x_1944_ = v_reuseFailAlloc_1945_;
goto v_reusejp_1943_;
}
v_reusejp_1943_:
{
return v___x_1944_;
}
}
}
}
else
{
lean_object* v_a_1947_; lean_object* v___x_1949_; uint8_t v_isShared_1950_; uint8_t v_isSharedCheck_1954_; 
v_a_1947_ = lean_ctor_get(v___x_1932_, 0);
v_isSharedCheck_1954_ = !lean_is_exclusive(v___x_1932_);
if (v_isSharedCheck_1954_ == 0)
{
v___x_1949_ = v___x_1932_;
v_isShared_1950_ = v_isSharedCheck_1954_;
goto v_resetjp_1948_;
}
else
{
lean_inc(v_a_1947_);
lean_dec(v___x_1932_);
v___x_1949_ = lean_box(0);
v_isShared_1950_ = v_isSharedCheck_1954_;
goto v_resetjp_1948_;
}
v_resetjp_1948_:
{
lean_object* v___x_1952_; 
if (v_isShared_1950_ == 0)
{
v___x_1952_ = v___x_1949_;
goto v_reusejp_1951_;
}
else
{
lean_object* v_reuseFailAlloc_1953_; 
v_reuseFailAlloc_1953_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1953_, 0, v_a_1947_);
v___x_1952_ = v_reuseFailAlloc_1953_;
goto v_reusejp_1951_;
}
v_reusejp_1951_:
{
return v___x_1952_;
}
}
}
}
}
}
else
{
lean_object* v_a_1956_; lean_object* v___x_1958_; uint8_t v_isShared_1959_; uint8_t v_isSharedCheck_1963_; 
v_a_1956_ = lean_ctor_get(v___x_1918_, 0);
v_isSharedCheck_1963_ = !lean_is_exclusive(v___x_1918_);
if (v_isSharedCheck_1963_ == 0)
{
v___x_1958_ = v___x_1918_;
v_isShared_1959_ = v_isSharedCheck_1963_;
goto v_resetjp_1957_;
}
else
{
lean_inc(v_a_1956_);
lean_dec(v___x_1918_);
v___x_1958_ = lean_box(0);
v_isShared_1959_ = v_isSharedCheck_1963_;
goto v_resetjp_1957_;
}
v_resetjp_1957_:
{
lean_object* v___x_1961_; 
if (v_isShared_1959_ == 0)
{
v___x_1961_ = v___x_1958_;
goto v_reusejp_1960_;
}
else
{
lean_object* v_reuseFailAlloc_1962_; 
v_reuseFailAlloc_1962_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1962_, 0, v_a_1956_);
v___x_1961_ = v_reuseFailAlloc_1962_;
goto v_reusejp_1960_;
}
v_reusejp_1960_:
{
return v___x_1961_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00main_spec__13___boxed(lean_object* v_t_1964_, lean_object* v_init_1965_, lean_object* v___y_1966_, lean_object* v___y_1967_, lean_object* v___y_1968_){
_start:
{
lean_object* v_res_1969_; 
v_res_1969_ = l_Lean_PersistentArray_forIn___at___00main_spec__13(v_t_1964_, v_init_1965_, v___y_1966_, v___y_1967_);
lean_dec(v___y_1967_);
lean_dec_ref(v___y_1966_);
lean_dec_ref(v_t_1964_);
return v_res_1969_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__25___lam__0(uint8_t v_suppressElabErrors_1970_, uint8_t v___x_1971_, lean_object* v___x_1972_, lean_object* v_x_1973_){
_start:
{
if (lean_obj_tag(v_x_1973_) == 1)
{
lean_object* v_pre_1974_; 
v_pre_1974_ = lean_ctor_get(v_x_1973_, 0);
switch(lean_obj_tag(v_pre_1974_))
{
case 1:
{
lean_object* v_pre_1975_; 
v_pre_1975_ = lean_ctor_get(v_pre_1974_, 0);
switch(lean_obj_tag(v_pre_1975_))
{
case 0:
{
lean_object* v_str_1976_; lean_object* v_str_1977_; lean_object* v___x_1978_; uint8_t v___x_1979_; 
v_str_1976_ = lean_ctor_get(v_x_1973_, 1);
v_str_1977_ = lean_ctor_get(v_pre_1974_, 1);
v___x_1978_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__0));
v___x_1979_ = lean_string_dec_eq(v_str_1977_, v___x_1978_);
if (v___x_1979_ == 0)
{
lean_object* v___x_1980_; uint8_t v___x_1981_; 
v___x_1980_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__1));
v___x_1981_ = lean_string_dec_eq(v_str_1977_, v___x_1980_);
if (v___x_1981_ == 0)
{
return v___x_1981_;
}
else
{
lean_object* v___x_1982_; uint8_t v___x_1983_; 
v___x_1982_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__2));
v___x_1983_ = lean_string_dec_eq(v_str_1976_, v___x_1982_);
if (v___x_1983_ == 0)
{
return v___x_1983_;
}
else
{
return v_suppressElabErrors_1970_;
}
}
}
else
{
lean_object* v___x_1984_; uint8_t v___x_1985_; 
v___x_1984_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__3));
v___x_1985_ = lean_string_dec_eq(v_str_1976_, v___x_1984_);
if (v___x_1985_ == 0)
{
return v___x_1985_;
}
else
{
return v_suppressElabErrors_1970_;
}
}
}
case 1:
{
lean_object* v_pre_1986_; 
v_pre_1986_ = lean_ctor_get(v_pre_1975_, 0);
if (lean_obj_tag(v_pre_1986_) == 0)
{
lean_object* v_str_1987_; lean_object* v_str_1988_; lean_object* v_str_1989_; lean_object* v___x_1990_; uint8_t v___x_1991_; 
v_str_1987_ = lean_ctor_get(v_x_1973_, 1);
v_str_1988_ = lean_ctor_get(v_pre_1974_, 1);
v_str_1989_ = lean_ctor_get(v_pre_1975_, 1);
v___x_1990_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__4));
v___x_1991_ = lean_string_dec_eq(v_str_1989_, v___x_1990_);
if (v___x_1991_ == 0)
{
return v___x_1991_;
}
else
{
lean_object* v___x_1992_; uint8_t v___x_1993_; 
v___x_1992_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__5));
v___x_1993_ = lean_string_dec_eq(v_str_1988_, v___x_1992_);
if (v___x_1993_ == 0)
{
return v___x_1993_;
}
else
{
lean_object* v___x_1994_; uint8_t v___x_1995_; 
v___x_1994_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__6));
v___x_1995_ = lean_string_dec_eq(v_str_1987_, v___x_1994_);
if (v___x_1995_ == 0)
{
return v___x_1995_;
}
else
{
return v_suppressElabErrors_1970_;
}
}
}
}
else
{
return v___x_1971_;
}
}
default: 
{
return v___x_1971_;
}
}
}
case 0:
{
lean_object* v_str_1996_; uint8_t v___x_1997_; 
v_str_1996_ = lean_ctor_get(v_x_1973_, 1);
v___x_1997_ = lean_string_dec_eq(v_str_1996_, v___x_1972_);
if (v___x_1997_ == 0)
{
return v___x_1997_;
}
else
{
return v_suppressElabErrors_1970_;
}
}
default: 
{
return v___x_1971_;
}
}
}
else
{
return v___x_1971_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__25___lam__0___boxed(lean_object* v_suppressElabErrors_1998_, lean_object* v___x_1999_, lean_object* v___x_2000_, lean_object* v_x_2001_){
_start:
{
uint8_t v_suppressElabErrors_boxed_2002_; uint8_t v___x_40399__boxed_2003_; uint8_t v_res_2004_; lean_object* v_r_2005_; 
v_suppressElabErrors_boxed_2002_ = lean_unbox(v_suppressElabErrors_1998_);
v___x_40399__boxed_2003_ = lean_unbox(v___x_1999_);
v_res_2004_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__25___lam__0(v_suppressElabErrors_boxed_2002_, v___x_40399__boxed_2003_, v___x_2000_, v_x_2001_);
lean_dec(v_x_2001_);
lean_dec_ref(v___x_2000_);
v_r_2005_ = lean_box(v_res_2004_);
return v_r_2005_;
}
}
static double _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__25___closed__0(void){
_start:
{
lean_object* v___x_2006_; double v___x_2007_; 
v___x_2006_ = lean_unsigned_to_nat(0u);
v___x_2007_ = lean_float_of_nat(v___x_2006_);
return v___x_2007_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__25(uint8_t v___x_2008_, lean_object* v_as_2009_, size_t v_sz_2010_, size_t v_i_2011_, lean_object* v_b_2012_, lean_object* v___y_2013_, lean_object* v___y_2014_){
_start:
{
lean_object* v_a_2017_; uint8_t v___x_2021_; 
v___x_2021_ = lean_usize_dec_lt(v_i_2011_, v_sz_2010_);
if (v___x_2021_ == 0)
{
lean_object* v___x_2022_; 
v___x_2022_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2022_, 0, v_b_2012_);
return v___x_2022_;
}
else
{
lean_object* v_a_2023_; lean_object* v_fst_2024_; lean_object* v_snd_2025_; lean_object* v___x_2027_; uint8_t v_isShared_2028_; uint8_t v_isSharedCheck_2104_; 
v_a_2023_ = lean_array_uget(v_as_2009_, v_i_2011_);
v_fst_2024_ = lean_ctor_get(v_a_2023_, 0);
v_snd_2025_ = lean_ctor_get(v_a_2023_, 1);
v_isSharedCheck_2104_ = !lean_is_exclusive(v_a_2023_);
if (v_isSharedCheck_2104_ == 0)
{
v___x_2027_ = v_a_2023_;
v_isShared_2028_ = v_isSharedCheck_2104_;
goto v_resetjp_2026_;
}
else
{
lean_inc(v_snd_2025_);
lean_inc(v_fst_2024_);
lean_dec(v_a_2023_);
v___x_2027_ = lean_box(0);
v_isShared_2028_ = v_isSharedCheck_2104_;
goto v_resetjp_2026_;
}
v_resetjp_2026_:
{
lean_object* v_fst_2029_; lean_object* v_snd_2030_; lean_object* v___x_2032_; uint8_t v_isShared_2033_; uint8_t v_isSharedCheck_2103_; 
v_fst_2029_ = lean_ctor_get(v_fst_2024_, 0);
v_snd_2030_ = lean_ctor_get(v_fst_2024_, 1);
v_isSharedCheck_2103_ = !lean_is_exclusive(v_fst_2024_);
if (v_isSharedCheck_2103_ == 0)
{
v___x_2032_ = v_fst_2024_;
v_isShared_2033_ = v_isSharedCheck_2103_;
goto v_resetjp_2031_;
}
else
{
lean_inc(v_snd_2030_);
lean_inc(v_fst_2029_);
lean_dec(v_fst_2024_);
v___x_2032_ = lean_box(0);
v_isShared_2033_ = v_isSharedCheck_2103_;
goto v_resetjp_2031_;
}
v_resetjp_2031_:
{
lean_object* v___x_2034_; lean_object* v___x_2035_; double v___x_2036_; lean_object* v___x_2037_; lean_object* v___x_2038_; lean_object* v_toCold_2039_; uint8_t v_suppressElabErrors_2040_; lean_object* v_fileName_2041_; lean_object* v_fileMap_2042_; lean_object* v___x_2043_; lean_object* v___x_2044_; lean_object* v___x_2045_; lean_object* v___x_2046_; lean_object* v___x_2047_; lean_object* v___x_2049_; 
v___x_2034_ = lean_box(0);
v___x_2035_ = lean_box(0);
v___x_2036_ = lean_float_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__25___closed__0, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__25___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__25___closed__0);
v___x_2037_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___closed__0));
v___x_2038_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_2038_, 0, v___x_2034_);
lean_ctor_set(v___x_2038_, 1, v___x_2035_);
lean_ctor_set(v___x_2038_, 2, v___x_2037_);
lean_ctor_set_float(v___x_2038_, sizeof(void*)*3, v___x_2036_);
lean_ctor_set_float(v___x_2038_, sizeof(void*)*3 + 8, v___x_2036_);
lean_ctor_set_uint8(v___x_2038_, sizeof(void*)*3 + 16, v___x_2021_);
v_toCold_2039_ = lean_ctor_get(v___y_2013_, 0);
v_suppressElabErrors_2040_ = lean_ctor_get_uint8(v___y_2013_, sizeof(void*)*3 + 2);
v_fileName_2041_ = lean_ctor_get(v_toCold_2039_, 0);
v_fileMap_2042_ = lean_ctor_get(v_toCold_2039_, 1);
v___x_2043_ = lean_box(0);
v___x_2044_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__3_spec__4___closed__0));
v___x_2045_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__3_spec__4___closed__1));
v___x_2046_ = l_Lean_MessageData_nil;
v___x_2047_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_2047_, 0, v___x_2038_);
lean_ctor_set(v___x_2047_, 1, v___x_2046_);
lean_ctor_set(v___x_2047_, 2, v_snd_2025_);
if (v_isShared_2033_ == 0)
{
lean_ctor_set_tag(v___x_2032_, 8);
lean_ctor_set(v___x_2032_, 1, v___x_2047_);
lean_ctor_set(v___x_2032_, 0, v___x_2045_);
v___x_2049_ = v___x_2032_;
goto v_reusejp_2048_;
}
else
{
lean_object* v_reuseFailAlloc_2102_; 
v_reuseFailAlloc_2102_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2102_, 0, v___x_2045_);
lean_ctor_set(v_reuseFailAlloc_2102_, 1, v___x_2047_);
v___x_2049_ = v_reuseFailAlloc_2102_;
goto v_reusejp_2048_;
}
v_reusejp_2048_:
{
uint8_t v___x_2050_; lean_object* v___x_2051_; lean_object* v___y_2053_; lean_object* v___y_2054_; 
v___x_2050_ = 0;
lean_inc_ref(v_fileMap_2042_);
lean_inc_ref(v_fileName_2041_);
v___x_2051_ = l_Lean_Elab_mkMessageCore(v_fileName_2041_, v_fileMap_2042_, v___x_2049_, v___x_2050_, v_fst_2029_, v_snd_2030_);
lean_dec(v_snd_2030_);
lean_dec(v_fst_2029_);
if (v_suppressElabErrors_2040_ == 0)
{
v___y_2053_ = v___y_2013_;
v___y_2054_ = v___y_2014_;
goto v___jp_2052_;
}
else
{
lean_object* v_data_2097_; lean_object* v___x_2098_; lean_object* v___x_2099_; lean_object* v___f_2100_; uint8_t v___x_2101_; 
v_data_2097_ = lean_ctor_get(v___x_2051_, 4);
v___x_2098_ = lean_box(v_suppressElabErrors_2040_);
v___x_2099_ = lean_box(v___x_2008_);
v___f_2100_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__25___lam__0___boxed), 4, 3);
lean_closure_set(v___f_2100_, 0, v___x_2098_);
lean_closure_set(v___f_2100_, 1, v___x_2099_);
lean_closure_set(v___f_2100_, 2, v___x_2044_);
lean_inc(v_data_2097_);
v___x_2101_ = l_Lean_MessageData_hasTag(v___f_2100_, v_data_2097_);
if (v___x_2101_ == 0)
{
lean_dec_ref(v___x_2051_);
lean_del_object(v___x_2027_);
v_a_2017_ = v___x_2043_;
goto v___jp_2016_;
}
else
{
v___y_2053_ = v___y_2013_;
v___y_2054_ = v___y_2014_;
goto v___jp_2052_;
}
}
v___jp_2052_:
{
lean_object* v_toCold_2055_; lean_object* v_fileName_2056_; lean_object* v_pos_2057_; lean_object* v_endPos_2058_; uint8_t v_keepFullRange_2059_; uint8_t v_severity_2060_; uint8_t v_isSilent_2061_; lean_object* v_caption_2062_; lean_object* v_data_2063_; lean_object* v___x_2065_; uint8_t v_isShared_2066_; uint8_t v_isSharedCheck_2096_; 
v_toCold_2055_ = lean_ctor_get(v___y_2053_, 0);
v_fileName_2056_ = lean_ctor_get(v___x_2051_, 0);
v_pos_2057_ = lean_ctor_get(v___x_2051_, 1);
v_endPos_2058_ = lean_ctor_get(v___x_2051_, 2);
v_keepFullRange_2059_ = lean_ctor_get_uint8(v___x_2051_, sizeof(void*)*5);
v_severity_2060_ = lean_ctor_get_uint8(v___x_2051_, sizeof(void*)*5 + 1);
v_isSilent_2061_ = lean_ctor_get_uint8(v___x_2051_, sizeof(void*)*5 + 2);
v_caption_2062_ = lean_ctor_get(v___x_2051_, 3);
v_data_2063_ = lean_ctor_get(v___x_2051_, 4);
v_isSharedCheck_2096_ = !lean_is_exclusive(v___x_2051_);
if (v_isSharedCheck_2096_ == 0)
{
v___x_2065_ = v___x_2051_;
v_isShared_2066_ = v_isSharedCheck_2096_;
goto v_resetjp_2064_;
}
else
{
lean_inc(v_data_2063_);
lean_inc(v_caption_2062_);
lean_inc(v_endPos_2058_);
lean_inc(v_pos_2057_);
lean_inc(v_fileName_2056_);
lean_dec(v___x_2051_);
v___x_2065_ = lean_box(0);
v_isShared_2066_ = v_isSharedCheck_2096_;
goto v_resetjp_2064_;
}
v_resetjp_2064_:
{
lean_object* v_currNamespace_2067_; lean_object* v_openDecls_2068_; lean_object* v___x_2070_; 
v_currNamespace_2067_ = lean_ctor_get(v_toCold_2055_, 4);
v_openDecls_2068_ = lean_ctor_get(v_toCold_2055_, 5);
lean_inc(v_openDecls_2068_);
lean_inc(v_currNamespace_2067_);
if (v_isShared_2028_ == 0)
{
lean_ctor_set(v___x_2027_, 1, v_openDecls_2068_);
lean_ctor_set(v___x_2027_, 0, v_currNamespace_2067_);
v___x_2070_ = v___x_2027_;
goto v_reusejp_2069_;
}
else
{
lean_object* v_reuseFailAlloc_2095_; 
v_reuseFailAlloc_2095_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2095_, 0, v_currNamespace_2067_);
lean_ctor_set(v_reuseFailAlloc_2095_, 1, v_openDecls_2068_);
v___x_2070_ = v_reuseFailAlloc_2095_;
goto v_reusejp_2069_;
}
v_reusejp_2069_:
{
lean_object* v___x_2071_; lean_object* v___x_2073_; 
v___x_2071_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2071_, 0, v___x_2070_);
lean_ctor_set(v___x_2071_, 1, v_data_2063_);
if (v_isShared_2066_ == 0)
{
lean_ctor_set(v___x_2065_, 4, v___x_2071_);
v___x_2073_ = v___x_2065_;
goto v_reusejp_2072_;
}
else
{
lean_object* v_reuseFailAlloc_2094_; 
v_reuseFailAlloc_2094_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v_reuseFailAlloc_2094_, 0, v_fileName_2056_);
lean_ctor_set(v_reuseFailAlloc_2094_, 1, v_pos_2057_);
lean_ctor_set(v_reuseFailAlloc_2094_, 2, v_endPos_2058_);
lean_ctor_set(v_reuseFailAlloc_2094_, 3, v_caption_2062_);
lean_ctor_set(v_reuseFailAlloc_2094_, 4, v___x_2071_);
lean_ctor_set_uint8(v_reuseFailAlloc_2094_, sizeof(void*)*5, v_keepFullRange_2059_);
lean_ctor_set_uint8(v_reuseFailAlloc_2094_, sizeof(void*)*5 + 1, v_severity_2060_);
lean_ctor_set_uint8(v_reuseFailAlloc_2094_, sizeof(void*)*5 + 2, v_isSilent_2061_);
v___x_2073_ = v_reuseFailAlloc_2094_;
goto v_reusejp_2072_;
}
v_reusejp_2072_:
{
lean_object* v___x_2074_; lean_object* v_env_2075_; lean_object* v_nextMacroScope_2076_; lean_object* v_ngen_2077_; lean_object* v_auxDeclNGen_2078_; lean_object* v_traceState_2079_; lean_object* v_cache_2080_; lean_object* v_recordedDeps_2081_; lean_object* v_messages_2082_; lean_object* v_infoState_2083_; lean_object* v_snapshotTasks_2084_; lean_object* v___x_2086_; uint8_t v_isShared_2087_; uint8_t v_isSharedCheck_2093_; 
v___x_2074_ = lean_st_ref_take(v___y_2054_);
v_env_2075_ = lean_ctor_get(v___x_2074_, 0);
v_nextMacroScope_2076_ = lean_ctor_get(v___x_2074_, 1);
v_ngen_2077_ = lean_ctor_get(v___x_2074_, 2);
v_auxDeclNGen_2078_ = lean_ctor_get(v___x_2074_, 3);
v_traceState_2079_ = lean_ctor_get(v___x_2074_, 4);
v_cache_2080_ = lean_ctor_get(v___x_2074_, 5);
v_recordedDeps_2081_ = lean_ctor_get(v___x_2074_, 6);
v_messages_2082_ = lean_ctor_get(v___x_2074_, 7);
v_infoState_2083_ = lean_ctor_get(v___x_2074_, 8);
v_snapshotTasks_2084_ = lean_ctor_get(v___x_2074_, 9);
v_isSharedCheck_2093_ = !lean_is_exclusive(v___x_2074_);
if (v_isSharedCheck_2093_ == 0)
{
v___x_2086_ = v___x_2074_;
v_isShared_2087_ = v_isSharedCheck_2093_;
goto v_resetjp_2085_;
}
else
{
lean_inc(v_snapshotTasks_2084_);
lean_inc(v_infoState_2083_);
lean_inc(v_messages_2082_);
lean_inc(v_recordedDeps_2081_);
lean_inc(v_cache_2080_);
lean_inc(v_traceState_2079_);
lean_inc(v_auxDeclNGen_2078_);
lean_inc(v_ngen_2077_);
lean_inc(v_nextMacroScope_2076_);
lean_inc(v_env_2075_);
lean_dec(v___x_2074_);
v___x_2086_ = lean_box(0);
v_isShared_2087_ = v_isSharedCheck_2093_;
goto v_resetjp_2085_;
}
v_resetjp_2085_:
{
lean_object* v___x_2088_; lean_object* v___x_2090_; 
v___x_2088_ = l_Lean_MessageLog_add(v___x_2073_, v_messages_2082_);
if (v_isShared_2087_ == 0)
{
lean_ctor_set(v___x_2086_, 7, v___x_2088_);
v___x_2090_ = v___x_2086_;
goto v_reusejp_2089_;
}
else
{
lean_object* v_reuseFailAlloc_2092_; 
v_reuseFailAlloc_2092_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2092_, 0, v_env_2075_);
lean_ctor_set(v_reuseFailAlloc_2092_, 1, v_nextMacroScope_2076_);
lean_ctor_set(v_reuseFailAlloc_2092_, 2, v_ngen_2077_);
lean_ctor_set(v_reuseFailAlloc_2092_, 3, v_auxDeclNGen_2078_);
lean_ctor_set(v_reuseFailAlloc_2092_, 4, v_traceState_2079_);
lean_ctor_set(v_reuseFailAlloc_2092_, 5, v_cache_2080_);
lean_ctor_set(v_reuseFailAlloc_2092_, 6, v_recordedDeps_2081_);
lean_ctor_set(v_reuseFailAlloc_2092_, 7, v___x_2088_);
lean_ctor_set(v_reuseFailAlloc_2092_, 8, v_infoState_2083_);
lean_ctor_set(v_reuseFailAlloc_2092_, 9, v_snapshotTasks_2084_);
v___x_2090_ = v_reuseFailAlloc_2092_;
goto v_reusejp_2089_;
}
v_reusejp_2089_:
{
lean_object* v___x_2091_; 
v___x_2091_ = lean_st_ref_put(v___y_2054_, v___x_2090_);
v_a_2017_ = v___x_2043_;
goto v___jp_2016_;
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
v___jp_2016_:
{
size_t v___x_2018_; size_t v___x_2019_; 
v___x_2018_ = ((size_t)1ULL);
v___x_2019_ = lean_usize_add(v_i_2011_, v___x_2018_);
v_i_2011_ = v___x_2019_;
v_b_2012_ = v_a_2017_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__25___boxed(lean_object* v___x_2105_, lean_object* v_as_2106_, lean_object* v_sz_2107_, lean_object* v_i_2108_, lean_object* v_b_2109_, lean_object* v___y_2110_, lean_object* v___y_2111_, lean_object* v___y_2112_){
_start:
{
uint8_t v___x_40464__boxed_2113_; size_t v_sz_boxed_2114_; size_t v_i_boxed_2115_; lean_object* v_res_2116_; 
v___x_40464__boxed_2113_ = lean_unbox(v___x_2105_);
v_sz_boxed_2114_ = lean_unbox_usize(v_sz_2107_);
lean_dec(v_sz_2107_);
v_i_boxed_2115_ = lean_unbox_usize(v_i_2108_);
lean_dec(v_i_2108_);
v_res_2116_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__25(v___x_40464__boxed_2113_, v_as_2106_, v_sz_boxed_2114_, v_i_boxed_2115_, v_b_2109_, v___y_2110_, v___y_2111_);
lean_dec(v___y_2111_);
lean_dec_ref(v___y_2110_);
lean_dec_ref(v_as_2106_);
return v_res_2116_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22_spec__26___redArg(lean_object* v_a_2117_, lean_object* v_fallback_2118_, lean_object* v_x_2119_){
_start:
{
if (lean_obj_tag(v_x_2119_) == 0)
{
lean_inc(v_fallback_2118_);
return v_fallback_2118_;
}
else
{
lean_object* v_key_2120_; lean_object* v_value_2121_; lean_object* v_tail_2122_; lean_object* v_fst_2123_; lean_object* v_snd_2124_; lean_object* v_fst_2125_; lean_object* v_snd_2126_; uint8_t v_decide_2127_; 
v_key_2120_ = lean_ctor_get(v_x_2119_, 0);
v_value_2121_ = lean_ctor_get(v_x_2119_, 1);
v_tail_2122_ = lean_ctor_get(v_x_2119_, 2);
v_fst_2123_ = lean_ctor_get(v_key_2120_, 0);
v_snd_2124_ = lean_ctor_get(v_key_2120_, 1);
v_fst_2125_ = lean_ctor_get(v_a_2117_, 0);
v_snd_2126_ = lean_ctor_get(v_a_2117_, 1);
v_decide_2127_ = lean_nat_dec_eq(v_fst_2123_, v_fst_2125_);
if (v_decide_2127_ == 0)
{
v_x_2119_ = v_tail_2122_;
goto _start;
}
else
{
uint8_t v_decide_2129_; 
v_decide_2129_ = lean_nat_dec_eq(v_snd_2124_, v_snd_2126_);
if (v_decide_2129_ == 0)
{
v_x_2119_ = v_tail_2122_;
goto _start;
}
else
{
lean_inc(v_value_2121_);
return v_value_2121_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22_spec__26___redArg___boxed(lean_object* v_a_2131_, lean_object* v_fallback_2132_, lean_object* v_x_2133_){
_start:
{
lean_object* v_res_2134_; 
v_res_2134_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22_spec__26___redArg(v_a_2131_, v_fallback_2132_, v_x_2133_);
lean_dec(v_x_2133_);
lean_dec(v_fallback_2132_);
lean_dec_ref(v_a_2131_);
return v_res_2134_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22___redArg(lean_object* v_m_2135_, lean_object* v_a_2136_, lean_object* v_fallback_2137_){
_start:
{
lean_object* v_buckets_2138_; lean_object* v_fst_2139_; lean_object* v_snd_2140_; lean_object* v___x_2141_; uint64_t v___x_2142_; uint64_t v___x_2143_; uint64_t v___x_2144_; uint64_t v___x_2145_; uint64_t v___x_2146_; uint64_t v_fold_2147_; uint64_t v___x_2148_; uint64_t v___x_2149_; uint64_t v___x_2150_; size_t v___x_2151_; size_t v___x_2152_; size_t v___x_2153_; size_t v___x_2154_; size_t v___x_2155_; lean_object* v___x_2156_; lean_object* v___x_2157_; 
v_buckets_2138_ = lean_ctor_get(v_m_2135_, 1);
v_fst_2139_ = lean_ctor_get(v_a_2136_, 0);
v_snd_2140_ = lean_ctor_get(v_a_2136_, 1);
v___x_2141_ = lean_array_get_size(v_buckets_2138_);
v___x_2142_ = l_String_instHashableRaw_hash(v_fst_2139_);
v___x_2143_ = l_String_instHashableRaw_hash(v_snd_2140_);
v___x_2144_ = lean_uint64_mix_hash(v___x_2142_, v___x_2143_);
v___x_2145_ = 32ULL;
v___x_2146_ = lean_uint64_shift_right(v___x_2144_, v___x_2145_);
v_fold_2147_ = lean_uint64_xor(v___x_2144_, v___x_2146_);
v___x_2148_ = 16ULL;
v___x_2149_ = lean_uint64_shift_right(v_fold_2147_, v___x_2148_);
v___x_2150_ = lean_uint64_xor(v_fold_2147_, v___x_2149_);
v___x_2151_ = lean_uint64_to_usize(v___x_2150_);
v___x_2152_ = lean_usize_of_nat(v___x_2141_);
v___x_2153_ = ((size_t)1ULL);
v___x_2154_ = lean_usize_sub(v___x_2152_, v___x_2153_);
v___x_2155_ = lean_usize_land(v___x_2151_, v___x_2154_);
v___x_2156_ = lean_array_uget_borrowed(v_buckets_2138_, v___x_2155_);
v___x_2157_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22_spec__26___redArg(v_a_2136_, v_fallback_2137_, v___x_2156_);
return v___x_2157_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22___redArg___boxed(lean_object* v_m_2158_, lean_object* v_a_2159_, lean_object* v_fallback_2160_){
_start:
{
lean_object* v_res_2161_; 
v_res_2161_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22___redArg(v_m_2158_, v_a_2159_, v_fallback_2160_);
lean_dec(v_fallback_2160_);
lean_dec_ref(v_a_2159_);
lean_dec_ref(v_m_2158_);
return v_res_2161_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__28___redArg(lean_object* v_a_2162_, lean_object* v_x_2163_){
_start:
{
if (lean_obj_tag(v_x_2163_) == 0)
{
uint8_t v___x_2164_; 
v___x_2164_ = 0;
return v___x_2164_;
}
else
{
lean_object* v_key_2165_; lean_object* v_tail_2166_; lean_object* v_fst_2167_; lean_object* v_snd_2168_; lean_object* v_fst_2169_; lean_object* v_snd_2170_; uint8_t v_decide_2171_; 
v_key_2165_ = lean_ctor_get(v_x_2163_, 0);
v_tail_2166_ = lean_ctor_get(v_x_2163_, 2);
v_fst_2167_ = lean_ctor_get(v_key_2165_, 0);
v_snd_2168_ = lean_ctor_get(v_key_2165_, 1);
v_fst_2169_ = lean_ctor_get(v_a_2162_, 0);
v_snd_2170_ = lean_ctor_get(v_a_2162_, 1);
v_decide_2171_ = lean_nat_dec_eq(v_fst_2167_, v_fst_2169_);
if (v_decide_2171_ == 0)
{
v_x_2163_ = v_tail_2166_;
goto _start;
}
else
{
uint8_t v_decide_2173_; 
v_decide_2173_ = lean_nat_dec_eq(v_snd_2168_, v_snd_2170_);
if (v_decide_2173_ == 0)
{
v_x_2163_ = v_tail_2166_;
goto _start;
}
else
{
return v_decide_2173_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__28___redArg___boxed(lean_object* v_a_2175_, lean_object* v_x_2176_){
_start:
{
uint8_t v_res_2177_; lean_object* v_r_2178_; 
v_res_2177_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__28___redArg(v_a_2175_, v_x_2176_);
lean_dec(v_x_2176_);
lean_dec_ref(v_a_2175_);
v_r_2178_ = lean_box(v_res_2177_);
return v_r_2178_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29_spec__41_spec__51___redArg(lean_object* v_x_2179_, lean_object* v_x_2180_){
_start:
{
if (lean_obj_tag(v_x_2180_) == 0)
{
return v_x_2179_;
}
else
{
lean_object* v_key_2181_; lean_object* v_value_2182_; lean_object* v_tail_2183_; lean_object* v___x_2185_; uint8_t v_isShared_2186_; uint8_t v_isSharedCheck_2210_; 
v_key_2181_ = lean_ctor_get(v_x_2180_, 0);
v_value_2182_ = lean_ctor_get(v_x_2180_, 1);
v_tail_2183_ = lean_ctor_get(v_x_2180_, 2);
v_isSharedCheck_2210_ = !lean_is_exclusive(v_x_2180_);
if (v_isSharedCheck_2210_ == 0)
{
v___x_2185_ = v_x_2180_;
v_isShared_2186_ = v_isSharedCheck_2210_;
goto v_resetjp_2184_;
}
else
{
lean_inc(v_tail_2183_);
lean_inc(v_value_2182_);
lean_inc(v_key_2181_);
lean_dec(v_x_2180_);
v___x_2185_ = lean_box(0);
v_isShared_2186_ = v_isSharedCheck_2210_;
goto v_resetjp_2184_;
}
v_resetjp_2184_:
{
lean_object* v_fst_2187_; lean_object* v_snd_2188_; lean_object* v___x_2189_; uint64_t v___x_2190_; uint64_t v___x_2191_; uint64_t v___x_2192_; uint64_t v___x_2193_; uint64_t v___x_2194_; uint64_t v_fold_2195_; uint64_t v___x_2196_; uint64_t v___x_2197_; uint64_t v___x_2198_; size_t v___x_2199_; size_t v___x_2200_; size_t v___x_2201_; size_t v___x_2202_; size_t v___x_2203_; lean_object* v___x_2204_; lean_object* v___x_2206_; 
v_fst_2187_ = lean_ctor_get(v_key_2181_, 0);
v_snd_2188_ = lean_ctor_get(v_key_2181_, 1);
v___x_2189_ = lean_array_get_size(v_x_2179_);
v___x_2190_ = l_String_instHashableRaw_hash(v_fst_2187_);
v___x_2191_ = l_String_instHashableRaw_hash(v_snd_2188_);
v___x_2192_ = lean_uint64_mix_hash(v___x_2190_, v___x_2191_);
v___x_2193_ = 32ULL;
v___x_2194_ = lean_uint64_shift_right(v___x_2192_, v___x_2193_);
v_fold_2195_ = lean_uint64_xor(v___x_2192_, v___x_2194_);
v___x_2196_ = 16ULL;
v___x_2197_ = lean_uint64_shift_right(v_fold_2195_, v___x_2196_);
v___x_2198_ = lean_uint64_xor(v_fold_2195_, v___x_2197_);
v___x_2199_ = lean_uint64_to_usize(v___x_2198_);
v___x_2200_ = lean_usize_of_nat(v___x_2189_);
v___x_2201_ = ((size_t)1ULL);
v___x_2202_ = lean_usize_sub(v___x_2200_, v___x_2201_);
v___x_2203_ = lean_usize_land(v___x_2199_, v___x_2202_);
v___x_2204_ = lean_array_uget_borrowed(v_x_2179_, v___x_2203_);
lean_inc(v___x_2204_);
if (v_isShared_2186_ == 0)
{
lean_ctor_set(v___x_2185_, 2, v___x_2204_);
v___x_2206_ = v___x_2185_;
goto v_reusejp_2205_;
}
else
{
lean_object* v_reuseFailAlloc_2209_; 
v_reuseFailAlloc_2209_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2209_, 0, v_key_2181_);
lean_ctor_set(v_reuseFailAlloc_2209_, 1, v_value_2182_);
lean_ctor_set(v_reuseFailAlloc_2209_, 2, v___x_2204_);
v___x_2206_ = v_reuseFailAlloc_2209_;
goto v_reusejp_2205_;
}
v_reusejp_2205_:
{
lean_object* v___x_2207_; 
v___x_2207_ = lean_array_uset(v_x_2179_, v___x_2203_, v___x_2206_);
v_x_2179_ = v___x_2207_;
v_x_2180_ = v_tail_2183_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29_spec__41___redArg(lean_object* v_i_2211_, lean_object* v_source_2212_, lean_object* v_target_2213_){
_start:
{
lean_object* v___x_2214_; uint8_t v___x_2215_; 
v___x_2214_ = lean_array_get_size(v_source_2212_);
v___x_2215_ = lean_nat_dec_lt(v_i_2211_, v___x_2214_);
if (v___x_2215_ == 0)
{
lean_dec_ref(v_source_2212_);
lean_dec(v_i_2211_);
return v_target_2213_;
}
else
{
lean_object* v_es_2216_; lean_object* v___x_2217_; lean_object* v_source_2218_; lean_object* v_target_2219_; lean_object* v___x_2220_; lean_object* v___x_2221_; 
v_es_2216_ = lean_array_fget(v_source_2212_, v_i_2211_);
v___x_2217_ = lean_box(0);
v_source_2218_ = lean_array_fset(v_source_2212_, v_i_2211_, v___x_2217_);
v_target_2219_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29_spec__41_spec__51___redArg(v_target_2213_, v_es_2216_);
v___x_2220_ = lean_unsigned_to_nat(1u);
v___x_2221_ = lean_nat_add(v_i_2211_, v___x_2220_);
lean_dec(v_i_2211_);
v_i_2211_ = v___x_2221_;
v_source_2212_ = v_source_2218_;
v_target_2213_ = v_target_2219_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29___redArg(lean_object* v_data_2223_){
_start:
{
lean_object* v___x_2224_; lean_object* v___x_2225_; lean_object* v_nbuckets_2226_; lean_object* v___x_2227_; lean_object* v___x_2228_; lean_object* v___x_2229_; lean_object* v___x_2230_; lean_object* v___x_2231_; 
v___x_2224_ = lean_array_get_size(v_data_2223_);
v___x_2225_ = lean_unsigned_to_nat(2u);
v_nbuckets_2226_ = lean_nat_mul(v___x_2224_, v___x_2225_);
v___x_2227_ = lean_unsigned_to_nat(0u);
v___x_2228_ = lean_box(0);
v___x_2229_ = lean_mk_array(v_nbuckets_2226_, v___x_2228_);
v___x_2230_ = lean_array_propagate_mark(v_data_2223_, v___x_2229_);
v___x_2231_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29_spec__41___redArg(v___x_2227_, v_data_2223_, v___x_2230_);
return v___x_2231_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__30___redArg(lean_object* v_a_2232_, lean_object* v_b_2233_, lean_object* v_x_2234_){
_start:
{
if (lean_obj_tag(v_x_2234_) == 0)
{
lean_dec(v_b_2233_);
lean_dec_ref(v_a_2232_);
return v_x_2234_;
}
else
{
lean_object* v_key_2235_; lean_object* v_value_2236_; lean_object* v_tail_2237_; lean_object* v___x_2239_; uint8_t v_isShared_2240_; uint8_t v_isSharedCheck_2253_; 
v_key_2235_ = lean_ctor_get(v_x_2234_, 0);
v_value_2236_ = lean_ctor_get(v_x_2234_, 1);
v_tail_2237_ = lean_ctor_get(v_x_2234_, 2);
v_isSharedCheck_2253_ = !lean_is_exclusive(v_x_2234_);
if (v_isSharedCheck_2253_ == 0)
{
v___x_2239_ = v_x_2234_;
v_isShared_2240_ = v_isSharedCheck_2253_;
goto v_resetjp_2238_;
}
else
{
lean_inc(v_tail_2237_);
lean_inc(v_value_2236_);
lean_inc(v_key_2235_);
lean_dec(v_x_2234_);
v___x_2239_ = lean_box(0);
v_isShared_2240_ = v_isSharedCheck_2253_;
goto v_resetjp_2238_;
}
v_resetjp_2238_:
{
lean_object* v_fst_2246_; lean_object* v_snd_2247_; lean_object* v_fst_2248_; lean_object* v_snd_2249_; uint8_t v_decide_2250_; 
v_fst_2246_ = lean_ctor_get(v_key_2235_, 0);
v_snd_2247_ = lean_ctor_get(v_key_2235_, 1);
v_fst_2248_ = lean_ctor_get(v_a_2232_, 0);
v_snd_2249_ = lean_ctor_get(v_a_2232_, 1);
v_decide_2250_ = lean_nat_dec_eq(v_fst_2246_, v_fst_2248_);
if (v_decide_2250_ == 0)
{
goto v___jp_2241_;
}
else
{
uint8_t v_decide_2251_; 
v_decide_2251_ = lean_nat_dec_eq(v_snd_2247_, v_snd_2249_);
if (v_decide_2251_ == 0)
{
goto v___jp_2241_;
}
else
{
lean_object* v___x_2252_; 
lean_del_object(v___x_2239_);
lean_dec(v_value_2236_);
lean_dec(v_key_2235_);
v___x_2252_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2252_, 0, v_a_2232_);
lean_ctor_set(v___x_2252_, 1, v_b_2233_);
lean_ctor_set(v___x_2252_, 2, v_tail_2237_);
return v___x_2252_;
}
}
v___jp_2241_:
{
lean_object* v___x_2242_; lean_object* v___x_2244_; 
v___x_2242_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__30___redArg(v_a_2232_, v_b_2233_, v_tail_2237_);
if (v_isShared_2240_ == 0)
{
lean_ctor_set(v___x_2239_, 2, v___x_2242_);
v___x_2244_ = v___x_2239_;
goto v_reusejp_2243_;
}
else
{
lean_object* v_reuseFailAlloc_2245_; 
v_reuseFailAlloc_2245_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2245_, 0, v_key_2235_);
lean_ctor_set(v_reuseFailAlloc_2245_, 1, v_value_2236_);
lean_ctor_set(v_reuseFailAlloc_2245_, 2, v___x_2242_);
v___x_2244_ = v_reuseFailAlloc_2245_;
goto v_reusejp_2243_;
}
v_reusejp_2243_:
{
return v___x_2244_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23___redArg(lean_object* v_m_2254_, lean_object* v_a_2255_, lean_object* v_b_2256_){
_start:
{
lean_object* v_size_2257_; lean_object* v_buckets_2258_; lean_object* v___x_2260_; uint8_t v_isShared_2261_; uint8_t v_isSharedCheck_2305_; 
v_size_2257_ = lean_ctor_get(v_m_2254_, 0);
v_buckets_2258_ = lean_ctor_get(v_m_2254_, 1);
v_isSharedCheck_2305_ = !lean_is_exclusive(v_m_2254_);
if (v_isSharedCheck_2305_ == 0)
{
v___x_2260_ = v_m_2254_;
v_isShared_2261_ = v_isSharedCheck_2305_;
goto v_resetjp_2259_;
}
else
{
lean_inc(v_buckets_2258_);
lean_inc(v_size_2257_);
lean_dec(v_m_2254_);
v___x_2260_ = lean_box(0);
v_isShared_2261_ = v_isSharedCheck_2305_;
goto v_resetjp_2259_;
}
v_resetjp_2259_:
{
lean_object* v_fst_2262_; lean_object* v_snd_2263_; lean_object* v___x_2264_; uint64_t v___x_2265_; uint64_t v___x_2266_; uint64_t v___x_2267_; uint64_t v___x_2268_; uint64_t v___x_2269_; uint64_t v_fold_2270_; uint64_t v___x_2271_; uint64_t v___x_2272_; uint64_t v___x_2273_; size_t v___x_2274_; size_t v___x_2275_; size_t v___x_2276_; size_t v___x_2277_; size_t v___x_2278_; lean_object* v_bkt_2279_; uint8_t v___x_2280_; 
v_fst_2262_ = lean_ctor_get(v_a_2255_, 0);
v_snd_2263_ = lean_ctor_get(v_a_2255_, 1);
v___x_2264_ = lean_array_get_size(v_buckets_2258_);
v___x_2265_ = l_String_instHashableRaw_hash(v_fst_2262_);
v___x_2266_ = l_String_instHashableRaw_hash(v_snd_2263_);
v___x_2267_ = lean_uint64_mix_hash(v___x_2265_, v___x_2266_);
v___x_2268_ = 32ULL;
v___x_2269_ = lean_uint64_shift_right(v___x_2267_, v___x_2268_);
v_fold_2270_ = lean_uint64_xor(v___x_2267_, v___x_2269_);
v___x_2271_ = 16ULL;
v___x_2272_ = lean_uint64_shift_right(v_fold_2270_, v___x_2271_);
v___x_2273_ = lean_uint64_xor(v_fold_2270_, v___x_2272_);
v___x_2274_ = lean_uint64_to_usize(v___x_2273_);
v___x_2275_ = lean_usize_of_nat(v___x_2264_);
v___x_2276_ = ((size_t)1ULL);
v___x_2277_ = lean_usize_sub(v___x_2275_, v___x_2276_);
v___x_2278_ = lean_usize_land(v___x_2274_, v___x_2277_);
v_bkt_2279_ = lean_array_uget_borrowed(v_buckets_2258_, v___x_2278_);
v___x_2280_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__28___redArg(v_a_2255_, v_bkt_2279_);
if (v___x_2280_ == 0)
{
lean_object* v___x_2281_; lean_object* v_size_x27_2282_; lean_object* v___x_2283_; lean_object* v_buckets_x27_2284_; lean_object* v___x_2285_; lean_object* v___x_2286_; lean_object* v___x_2287_; lean_object* v___x_2288_; lean_object* v___x_2289_; uint8_t v___x_2290_; 
v___x_2281_ = lean_unsigned_to_nat(1u);
v_size_x27_2282_ = lean_nat_add(v_size_2257_, v___x_2281_);
lean_dec(v_size_2257_);
lean_inc(v_bkt_2279_);
v___x_2283_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2283_, 0, v_a_2255_);
lean_ctor_set(v___x_2283_, 1, v_b_2256_);
lean_ctor_set(v___x_2283_, 2, v_bkt_2279_);
v_buckets_x27_2284_ = lean_array_uset(v_buckets_2258_, v___x_2278_, v___x_2283_);
v___x_2285_ = lean_unsigned_to_nat(4u);
v___x_2286_ = lean_nat_mul(v_size_x27_2282_, v___x_2285_);
v___x_2287_ = lean_unsigned_to_nat(3u);
v___x_2288_ = lean_nat_div(v___x_2286_, v___x_2287_);
lean_dec(v___x_2286_);
v___x_2289_ = lean_array_get_size(v_buckets_x27_2284_);
v___x_2290_ = lean_nat_dec_le(v___x_2288_, v___x_2289_);
lean_dec(v___x_2288_);
if (v___x_2290_ == 0)
{
lean_object* v_val_2291_; lean_object* v___x_2293_; 
v_val_2291_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29___redArg(v_buckets_x27_2284_);
if (v_isShared_2261_ == 0)
{
lean_ctor_set(v___x_2260_, 1, v_val_2291_);
lean_ctor_set(v___x_2260_, 0, v_size_x27_2282_);
v___x_2293_ = v___x_2260_;
goto v_reusejp_2292_;
}
else
{
lean_object* v_reuseFailAlloc_2294_; 
v_reuseFailAlloc_2294_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2294_, 0, v_size_x27_2282_);
lean_ctor_set(v_reuseFailAlloc_2294_, 1, v_val_2291_);
v___x_2293_ = v_reuseFailAlloc_2294_;
goto v_reusejp_2292_;
}
v_reusejp_2292_:
{
return v___x_2293_;
}
}
else
{
lean_object* v___x_2296_; 
if (v_isShared_2261_ == 0)
{
lean_ctor_set(v___x_2260_, 1, v_buckets_x27_2284_);
lean_ctor_set(v___x_2260_, 0, v_size_x27_2282_);
v___x_2296_ = v___x_2260_;
goto v_reusejp_2295_;
}
else
{
lean_object* v_reuseFailAlloc_2297_; 
v_reuseFailAlloc_2297_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2297_, 0, v_size_x27_2282_);
lean_ctor_set(v_reuseFailAlloc_2297_, 1, v_buckets_x27_2284_);
v___x_2296_ = v_reuseFailAlloc_2297_;
goto v_reusejp_2295_;
}
v_reusejp_2295_:
{
return v___x_2296_;
}
}
}
else
{
lean_object* v___x_2298_; lean_object* v_buckets_x27_2299_; lean_object* v___x_2300_; lean_object* v___x_2301_; lean_object* v___x_2303_; 
lean_inc(v_bkt_2279_);
v___x_2298_ = lean_box(0);
v_buckets_x27_2299_ = lean_array_uset(v_buckets_2258_, v___x_2278_, v___x_2298_);
v___x_2300_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__30___redArg(v_a_2255_, v_b_2256_, v_bkt_2279_);
v___x_2301_ = lean_array_uset(v_buckets_x27_2299_, v___x_2278_, v___x_2300_);
if (v_isShared_2261_ == 0)
{
lean_ctor_set(v___x_2260_, 1, v___x_2301_);
v___x_2303_ = v___x_2260_;
goto v_reusejp_2302_;
}
else
{
lean_object* v_reuseFailAlloc_2304_; 
v_reuseFailAlloc_2304_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2304_, 0, v_size_2257_);
lean_ctor_set(v_reuseFailAlloc_2304_, 1, v___x_2301_);
v___x_2303_ = v_reuseFailAlloc_2304_;
goto v_reusejp_2302_;
}
v_reusejp_2302_:
{
return v___x_2303_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56___redArg(uint8_t v___x_2308_, lean_object* v_as_2309_, size_t v_sz_2310_, size_t v_i_2311_, lean_object* v_b_2312_, lean_object* v___y_2313_){
_start:
{
uint8_t v___x_2315_; 
v___x_2315_ = lean_usize_dec_lt(v_i_2311_, v_sz_2310_);
if (v___x_2315_ == 0)
{
lean_object* v___x_2316_; 
v___x_2316_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2316_, 0, v_b_2312_);
return v___x_2316_;
}
else
{
lean_object* v_snd_2317_; lean_object* v___x_2319_; uint8_t v_isShared_2320_; uint8_t v_isSharedCheck_2354_; 
v_snd_2317_ = lean_ctor_get(v_b_2312_, 1);
v_isSharedCheck_2354_ = !lean_is_exclusive(v_b_2312_);
if (v_isSharedCheck_2354_ == 0)
{
lean_object* v_unused_2355_; 
v_unused_2355_ = lean_ctor_get(v_b_2312_, 0);
lean_dec(v_unused_2355_);
v___x_2319_ = v_b_2312_;
v_isShared_2320_ = v_isSharedCheck_2354_;
goto v_resetjp_2318_;
}
else
{
lean_inc(v_snd_2317_);
lean_dec(v_b_2312_);
v___x_2319_ = lean_box(0);
v_isShared_2320_ = v_isSharedCheck_2354_;
goto v_resetjp_2318_;
}
v_resetjp_2318_:
{
lean_object* v_ref_2321_; lean_object* v_a_2322_; lean_object* v_ref_2323_; lean_object* v_msg_2324_; lean_object* v___x_2326_; uint8_t v_isShared_2327_; uint8_t v_isSharedCheck_2353_; 
v_ref_2321_ = lean_ctor_get(v___y_2313_, 2);
v_a_2322_ = lean_array_uget(v_as_2309_, v_i_2311_);
v_ref_2323_ = lean_ctor_get(v_a_2322_, 0);
v_msg_2324_ = lean_ctor_get(v_a_2322_, 1);
v_isSharedCheck_2353_ = !lean_is_exclusive(v_a_2322_);
if (v_isSharedCheck_2353_ == 0)
{
v___x_2326_ = v_a_2322_;
v_isShared_2327_ = v_isSharedCheck_2353_;
goto v_resetjp_2325_;
}
else
{
lean_inc(v_msg_2324_);
lean_inc(v_ref_2323_);
lean_dec(v_a_2322_);
v___x_2326_ = lean_box(0);
v_isShared_2327_ = v_isSharedCheck_2353_;
goto v_resetjp_2325_;
}
v_resetjp_2325_:
{
lean_object* v___x_2328_; lean_object* v___y_2330_; lean_object* v___y_2331_; lean_object* v_ref_2345_; lean_object* v___y_2347_; lean_object* v___x_2350_; 
v___x_2328_ = lean_box(0);
v_ref_2345_ = l_Lean_replaceRef(v_ref_2323_, v_ref_2321_);
lean_dec(v_ref_2323_);
v___x_2350_ = l_Lean_Syntax_getPos_x3f(v_ref_2345_, v___x_2308_);
if (lean_obj_tag(v___x_2350_) == 0)
{
lean_object* v___x_2351_; 
v___x_2351_ = lean_unsigned_to_nat(0u);
v___y_2347_ = v___x_2351_;
goto v___jp_2346_;
}
else
{
lean_object* v_val_2352_; 
v_val_2352_ = lean_ctor_get(v___x_2350_, 0);
lean_inc(v_val_2352_);
lean_dec_ref_known(v___x_2350_, 1);
v___y_2347_ = v_val_2352_;
goto v___jp_2346_;
}
v___jp_2329_:
{
lean_object* v___x_2333_; 
if (v_isShared_2320_ == 0)
{
lean_ctor_set(v___x_2319_, 1, v___y_2331_);
lean_ctor_set(v___x_2319_, 0, v___y_2330_);
v___x_2333_ = v___x_2319_;
goto v_reusejp_2332_;
}
else
{
lean_object* v_reuseFailAlloc_2344_; 
v_reuseFailAlloc_2344_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2344_, 0, v___y_2330_);
lean_ctor_set(v_reuseFailAlloc_2344_, 1, v___y_2331_);
v___x_2333_ = v_reuseFailAlloc_2344_;
goto v_reusejp_2332_;
}
v_reusejp_2332_:
{
lean_object* v___x_2334_; lean_object* v___x_2335_; lean_object* v___x_2336_; lean_object* v_pos2traces_2337_; lean_object* v___x_2339_; 
v___x_2334_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56___redArg___closed__0));
v___x_2335_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22___redArg(v_snd_2317_, v___x_2333_, v___x_2334_);
v___x_2336_ = lean_array_push(v___x_2335_, v_msg_2324_);
v_pos2traces_2337_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23___redArg(v_snd_2317_, v___x_2333_, v___x_2336_);
if (v_isShared_2327_ == 0)
{
lean_ctor_set(v___x_2326_, 1, v_pos2traces_2337_);
lean_ctor_set(v___x_2326_, 0, v___x_2328_);
v___x_2339_ = v___x_2326_;
goto v_reusejp_2338_;
}
else
{
lean_object* v_reuseFailAlloc_2343_; 
v_reuseFailAlloc_2343_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2343_, 0, v___x_2328_);
lean_ctor_set(v_reuseFailAlloc_2343_, 1, v_pos2traces_2337_);
v___x_2339_ = v_reuseFailAlloc_2343_;
goto v_reusejp_2338_;
}
v_reusejp_2338_:
{
size_t v___x_2340_; size_t v___x_2341_; 
v___x_2340_ = ((size_t)1ULL);
v___x_2341_ = lean_usize_add(v_i_2311_, v___x_2340_);
v_i_2311_ = v___x_2341_;
v_b_2312_ = v___x_2339_;
goto _start;
}
}
}
v___jp_2346_:
{
lean_object* v___x_2348_; 
v___x_2348_ = l_Lean_Syntax_getTailPos_x3f(v_ref_2345_, v___x_2308_);
lean_dec(v_ref_2345_);
if (lean_obj_tag(v___x_2348_) == 0)
{
lean_inc(v___y_2347_);
v___y_2330_ = v___y_2347_;
v___y_2331_ = v___y_2347_;
goto v___jp_2329_;
}
else
{
lean_object* v_val_2349_; 
v_val_2349_ = lean_ctor_get(v___x_2348_, 0);
lean_inc(v_val_2349_);
lean_dec_ref_known(v___x_2348_, 1);
v___y_2330_ = v___y_2347_;
v___y_2331_ = v_val_2349_;
goto v___jp_2329_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56___redArg___boxed(lean_object* v___x_2356_, lean_object* v_as_2357_, lean_object* v_sz_2358_, lean_object* v_i_2359_, lean_object* v_b_2360_, lean_object* v___y_2361_, lean_object* v___y_2362_){
_start:
{
uint8_t v___x_40910__boxed_2363_; size_t v_sz_boxed_2364_; size_t v_i_boxed_2365_; lean_object* v_res_2366_; 
v___x_40910__boxed_2363_ = lean_unbox(v___x_2356_);
v_sz_boxed_2364_ = lean_unbox_usize(v_sz_2358_);
lean_dec(v_sz_2358_);
v_i_boxed_2365_ = lean_unbox_usize(v_i_2359_);
lean_dec(v_i_2359_);
v_res_2366_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56___redArg(v___x_40910__boxed_2363_, v_as_2357_, v_sz_boxed_2364_, v_i_boxed_2365_, v_b_2360_, v___y_2361_);
lean_dec_ref(v___y_2361_);
lean_dec_ref(v_as_2357_);
return v_res_2366_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46(uint8_t v___x_2367_, lean_object* v_as_2368_, size_t v_sz_2369_, size_t v_i_2370_, lean_object* v_b_2371_, lean_object* v___y_2372_, lean_object* v___y_2373_){
_start:
{
uint8_t v___x_2375_; 
v___x_2375_ = lean_usize_dec_lt(v_i_2370_, v_sz_2369_);
if (v___x_2375_ == 0)
{
lean_object* v___x_2376_; 
v___x_2376_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2376_, 0, v_b_2371_);
return v___x_2376_;
}
else
{
lean_object* v_snd_2377_; lean_object* v___x_2379_; uint8_t v_isShared_2380_; uint8_t v_isSharedCheck_2414_; 
v_snd_2377_ = lean_ctor_get(v_b_2371_, 1);
v_isSharedCheck_2414_ = !lean_is_exclusive(v_b_2371_);
if (v_isSharedCheck_2414_ == 0)
{
lean_object* v_unused_2415_; 
v_unused_2415_ = lean_ctor_get(v_b_2371_, 0);
lean_dec(v_unused_2415_);
v___x_2379_ = v_b_2371_;
v_isShared_2380_ = v_isSharedCheck_2414_;
goto v_resetjp_2378_;
}
else
{
lean_inc(v_snd_2377_);
lean_dec(v_b_2371_);
v___x_2379_ = lean_box(0);
v_isShared_2380_ = v_isSharedCheck_2414_;
goto v_resetjp_2378_;
}
v_resetjp_2378_:
{
lean_object* v_ref_2381_; lean_object* v_a_2382_; lean_object* v_ref_2383_; lean_object* v_msg_2384_; lean_object* v___x_2386_; uint8_t v_isShared_2387_; uint8_t v_isSharedCheck_2413_; 
v_ref_2381_ = lean_ctor_get(v___y_2372_, 2);
v_a_2382_ = lean_array_uget(v_as_2368_, v_i_2370_);
v_ref_2383_ = lean_ctor_get(v_a_2382_, 0);
v_msg_2384_ = lean_ctor_get(v_a_2382_, 1);
v_isSharedCheck_2413_ = !lean_is_exclusive(v_a_2382_);
if (v_isSharedCheck_2413_ == 0)
{
v___x_2386_ = v_a_2382_;
v_isShared_2387_ = v_isSharedCheck_2413_;
goto v_resetjp_2385_;
}
else
{
lean_inc(v_msg_2384_);
lean_inc(v_ref_2383_);
lean_dec(v_a_2382_);
v___x_2386_ = lean_box(0);
v_isShared_2387_ = v_isSharedCheck_2413_;
goto v_resetjp_2385_;
}
v_resetjp_2385_:
{
lean_object* v___x_2388_; lean_object* v___y_2390_; lean_object* v___y_2391_; lean_object* v_ref_2405_; lean_object* v___y_2407_; lean_object* v___x_2410_; 
v___x_2388_ = lean_box(0);
v_ref_2405_ = l_Lean_replaceRef(v_ref_2383_, v_ref_2381_);
lean_dec(v_ref_2383_);
v___x_2410_ = l_Lean_Syntax_getPos_x3f(v_ref_2405_, v___x_2367_);
if (lean_obj_tag(v___x_2410_) == 0)
{
lean_object* v___x_2411_; 
v___x_2411_ = lean_unsigned_to_nat(0u);
v___y_2407_ = v___x_2411_;
goto v___jp_2406_;
}
else
{
lean_object* v_val_2412_; 
v_val_2412_ = lean_ctor_get(v___x_2410_, 0);
lean_inc(v_val_2412_);
lean_dec_ref_known(v___x_2410_, 1);
v___y_2407_ = v_val_2412_;
goto v___jp_2406_;
}
v___jp_2389_:
{
lean_object* v___x_2393_; 
if (v_isShared_2380_ == 0)
{
lean_ctor_set(v___x_2379_, 1, v___y_2391_);
lean_ctor_set(v___x_2379_, 0, v___y_2390_);
v___x_2393_ = v___x_2379_;
goto v_reusejp_2392_;
}
else
{
lean_object* v_reuseFailAlloc_2404_; 
v_reuseFailAlloc_2404_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2404_, 0, v___y_2390_);
lean_ctor_set(v_reuseFailAlloc_2404_, 1, v___y_2391_);
v___x_2393_ = v_reuseFailAlloc_2404_;
goto v_reusejp_2392_;
}
v_reusejp_2392_:
{
lean_object* v___x_2394_; lean_object* v___x_2395_; lean_object* v___x_2396_; lean_object* v_pos2traces_2397_; lean_object* v___x_2399_; 
v___x_2394_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56___redArg___closed__0));
v___x_2395_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22___redArg(v_snd_2377_, v___x_2393_, v___x_2394_);
v___x_2396_ = lean_array_push(v___x_2395_, v_msg_2384_);
v_pos2traces_2397_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23___redArg(v_snd_2377_, v___x_2393_, v___x_2396_);
if (v_isShared_2387_ == 0)
{
lean_ctor_set(v___x_2386_, 1, v_pos2traces_2397_);
lean_ctor_set(v___x_2386_, 0, v___x_2388_);
v___x_2399_ = v___x_2386_;
goto v_reusejp_2398_;
}
else
{
lean_object* v_reuseFailAlloc_2403_; 
v_reuseFailAlloc_2403_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2403_, 0, v___x_2388_);
lean_ctor_set(v_reuseFailAlloc_2403_, 1, v_pos2traces_2397_);
v___x_2399_ = v_reuseFailAlloc_2403_;
goto v_reusejp_2398_;
}
v_reusejp_2398_:
{
size_t v___x_2400_; size_t v___x_2401_; lean_object* v___x_2402_; 
v___x_2400_ = ((size_t)1ULL);
v___x_2401_ = lean_usize_add(v_i_2370_, v___x_2400_);
v___x_2402_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56___redArg(v___x_2367_, v_as_2368_, v_sz_2369_, v___x_2401_, v___x_2399_, v___y_2372_);
return v___x_2402_;
}
}
}
v___jp_2406_:
{
lean_object* v___x_2408_; 
v___x_2408_ = l_Lean_Syntax_getTailPos_x3f(v_ref_2405_, v___x_2367_);
lean_dec(v_ref_2405_);
if (lean_obj_tag(v___x_2408_) == 0)
{
lean_inc(v___y_2407_);
v___y_2390_ = v___y_2407_;
v___y_2391_ = v___y_2407_;
goto v___jp_2389_;
}
else
{
lean_object* v_val_2409_; 
v_val_2409_ = lean_ctor_get(v___x_2408_, 0);
lean_inc(v_val_2409_);
lean_dec_ref_known(v___x_2408_, 1);
v___y_2390_ = v___y_2407_;
v___y_2391_ = v_val_2409_;
goto v___jp_2389_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46___boxed(lean_object* v___x_2416_, lean_object* v_as_2417_, lean_object* v_sz_2418_, lean_object* v_i_2419_, lean_object* v_b_2420_, lean_object* v___y_2421_, lean_object* v___y_2422_, lean_object* v___y_2423_){
_start:
{
uint8_t v___x_40991__boxed_2424_; size_t v_sz_boxed_2425_; size_t v_i_boxed_2426_; lean_object* v_res_2427_; 
v___x_40991__boxed_2424_ = lean_unbox(v___x_2416_);
v_sz_boxed_2425_ = lean_unbox_usize(v_sz_2418_);
lean_dec(v_sz_2418_);
v_i_boxed_2426_ = lean_unbox_usize(v_i_2419_);
lean_dec(v_i_2419_);
v_res_2427_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46(v___x_40991__boxed_2424_, v_as_2417_, v_sz_boxed_2425_, v_i_boxed_2426_, v_b_2420_, v___y_2421_, v___y_2422_);
lean_dec(v___y_2422_);
lean_dec_ref(v___y_2421_);
lean_dec_ref(v_as_2417_);
return v_res_2427_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32(lean_object* v_init_2428_, uint8_t v___x_2429_, lean_object* v_n_2430_, lean_object* v_b_2431_, lean_object* v___y_2432_, lean_object* v___y_2433_){
_start:
{
if (lean_obj_tag(v_n_2430_) == 0)
{
lean_object* v_cs_2435_; lean_object* v___x_2436_; lean_object* v___x_2437_; size_t v_sz_2438_; size_t v___x_2439_; lean_object* v___x_2440_; 
v_cs_2435_ = lean_ctor_get(v_n_2430_, 0);
v___x_2436_ = lean_box(0);
v___x_2437_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2437_, 0, v___x_2436_);
lean_ctor_set(v___x_2437_, 1, v_b_2431_);
v_sz_2438_ = lean_array_size(v_cs_2435_);
v___x_2439_ = ((size_t)0ULL);
v___x_2440_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__45(v_init_2428_, v___x_2429_, v_cs_2435_, v_sz_2438_, v___x_2439_, v___x_2437_, v___y_2432_, v___y_2433_);
if (lean_obj_tag(v___x_2440_) == 0)
{
lean_object* v_a_2441_; lean_object* v___x_2443_; uint8_t v_isShared_2444_; uint8_t v_isSharedCheck_2455_; 
v_a_2441_ = lean_ctor_get(v___x_2440_, 0);
v_isSharedCheck_2455_ = !lean_is_exclusive(v___x_2440_);
if (v_isSharedCheck_2455_ == 0)
{
v___x_2443_ = v___x_2440_;
v_isShared_2444_ = v_isSharedCheck_2455_;
goto v_resetjp_2442_;
}
else
{
lean_inc(v_a_2441_);
lean_dec(v___x_2440_);
v___x_2443_ = lean_box(0);
v_isShared_2444_ = v_isSharedCheck_2455_;
goto v_resetjp_2442_;
}
v_resetjp_2442_:
{
lean_object* v_fst_2445_; 
v_fst_2445_ = lean_ctor_get(v_a_2441_, 0);
if (lean_obj_tag(v_fst_2445_) == 0)
{
lean_object* v_snd_2446_; lean_object* v___x_2447_; lean_object* v___x_2449_; 
v_snd_2446_ = lean_ctor_get(v_a_2441_, 1);
lean_inc(v_snd_2446_);
lean_dec(v_a_2441_);
v___x_2447_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2447_, 0, v_snd_2446_);
if (v_isShared_2444_ == 0)
{
lean_ctor_set(v___x_2443_, 0, v___x_2447_);
v___x_2449_ = v___x_2443_;
goto v_reusejp_2448_;
}
else
{
lean_object* v_reuseFailAlloc_2450_; 
v_reuseFailAlloc_2450_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2450_, 0, v___x_2447_);
v___x_2449_ = v_reuseFailAlloc_2450_;
goto v_reusejp_2448_;
}
v_reusejp_2448_:
{
return v___x_2449_;
}
}
else
{
lean_object* v_val_2451_; lean_object* v___x_2453_; 
lean_inc_ref(v_fst_2445_);
lean_dec(v_a_2441_);
v_val_2451_ = lean_ctor_get(v_fst_2445_, 0);
lean_inc(v_val_2451_);
lean_dec_ref_known(v_fst_2445_, 1);
if (v_isShared_2444_ == 0)
{
lean_ctor_set(v___x_2443_, 0, v_val_2451_);
v___x_2453_ = v___x_2443_;
goto v_reusejp_2452_;
}
else
{
lean_object* v_reuseFailAlloc_2454_; 
v_reuseFailAlloc_2454_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2454_, 0, v_val_2451_);
v___x_2453_ = v_reuseFailAlloc_2454_;
goto v_reusejp_2452_;
}
v_reusejp_2452_:
{
return v___x_2453_;
}
}
}
}
else
{
lean_object* v_a_2456_; lean_object* v___x_2458_; uint8_t v_isShared_2459_; uint8_t v_isSharedCheck_2463_; 
v_a_2456_ = lean_ctor_get(v___x_2440_, 0);
v_isSharedCheck_2463_ = !lean_is_exclusive(v___x_2440_);
if (v_isSharedCheck_2463_ == 0)
{
v___x_2458_ = v___x_2440_;
v_isShared_2459_ = v_isSharedCheck_2463_;
goto v_resetjp_2457_;
}
else
{
lean_inc(v_a_2456_);
lean_dec(v___x_2440_);
v___x_2458_ = lean_box(0);
v_isShared_2459_ = v_isSharedCheck_2463_;
goto v_resetjp_2457_;
}
v_resetjp_2457_:
{
lean_object* v___x_2461_; 
if (v_isShared_2459_ == 0)
{
v___x_2461_ = v___x_2458_;
goto v_reusejp_2460_;
}
else
{
lean_object* v_reuseFailAlloc_2462_; 
v_reuseFailAlloc_2462_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2462_, 0, v_a_2456_);
v___x_2461_ = v_reuseFailAlloc_2462_;
goto v_reusejp_2460_;
}
v_reusejp_2460_:
{
return v___x_2461_;
}
}
}
}
else
{
lean_object* v_vs_2464_; lean_object* v___x_2465_; lean_object* v___x_2466_; size_t v_sz_2467_; size_t v___x_2468_; lean_object* v___x_2469_; 
v_vs_2464_ = lean_ctor_get(v_n_2430_, 0);
v___x_2465_ = lean_box(0);
v___x_2466_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2466_, 0, v___x_2465_);
lean_ctor_set(v___x_2466_, 1, v_b_2431_);
v_sz_2467_ = lean_array_size(v_vs_2464_);
v___x_2468_ = ((size_t)0ULL);
v___x_2469_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46(v___x_2429_, v_vs_2464_, v_sz_2467_, v___x_2468_, v___x_2466_, v___y_2432_, v___y_2433_);
if (lean_obj_tag(v___x_2469_) == 0)
{
lean_object* v_a_2470_; lean_object* v___x_2472_; uint8_t v_isShared_2473_; uint8_t v_isSharedCheck_2484_; 
v_a_2470_ = lean_ctor_get(v___x_2469_, 0);
v_isSharedCheck_2484_ = !lean_is_exclusive(v___x_2469_);
if (v_isSharedCheck_2484_ == 0)
{
v___x_2472_ = v___x_2469_;
v_isShared_2473_ = v_isSharedCheck_2484_;
goto v_resetjp_2471_;
}
else
{
lean_inc(v_a_2470_);
lean_dec(v___x_2469_);
v___x_2472_ = lean_box(0);
v_isShared_2473_ = v_isSharedCheck_2484_;
goto v_resetjp_2471_;
}
v_resetjp_2471_:
{
lean_object* v_fst_2474_; 
v_fst_2474_ = lean_ctor_get(v_a_2470_, 0);
if (lean_obj_tag(v_fst_2474_) == 0)
{
lean_object* v_snd_2475_; lean_object* v___x_2476_; lean_object* v___x_2478_; 
v_snd_2475_ = lean_ctor_get(v_a_2470_, 1);
lean_inc(v_snd_2475_);
lean_dec(v_a_2470_);
v___x_2476_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2476_, 0, v_snd_2475_);
if (v_isShared_2473_ == 0)
{
lean_ctor_set(v___x_2472_, 0, v___x_2476_);
v___x_2478_ = v___x_2472_;
goto v_reusejp_2477_;
}
else
{
lean_object* v_reuseFailAlloc_2479_; 
v_reuseFailAlloc_2479_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2479_, 0, v___x_2476_);
v___x_2478_ = v_reuseFailAlloc_2479_;
goto v_reusejp_2477_;
}
v_reusejp_2477_:
{
return v___x_2478_;
}
}
else
{
lean_object* v_val_2480_; lean_object* v___x_2482_; 
lean_inc_ref(v_fst_2474_);
lean_dec(v_a_2470_);
v_val_2480_ = lean_ctor_get(v_fst_2474_, 0);
lean_inc(v_val_2480_);
lean_dec_ref_known(v_fst_2474_, 1);
if (v_isShared_2473_ == 0)
{
lean_ctor_set(v___x_2472_, 0, v_val_2480_);
v___x_2482_ = v___x_2472_;
goto v_reusejp_2481_;
}
else
{
lean_object* v_reuseFailAlloc_2483_; 
v_reuseFailAlloc_2483_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2483_, 0, v_val_2480_);
v___x_2482_ = v_reuseFailAlloc_2483_;
goto v_reusejp_2481_;
}
v_reusejp_2481_:
{
return v___x_2482_;
}
}
}
}
else
{
lean_object* v_a_2485_; lean_object* v___x_2487_; uint8_t v_isShared_2488_; uint8_t v_isSharedCheck_2492_; 
v_a_2485_ = lean_ctor_get(v___x_2469_, 0);
v_isSharedCheck_2492_ = !lean_is_exclusive(v___x_2469_);
if (v_isSharedCheck_2492_ == 0)
{
v___x_2487_ = v___x_2469_;
v_isShared_2488_ = v_isSharedCheck_2492_;
goto v_resetjp_2486_;
}
else
{
lean_inc(v_a_2485_);
lean_dec(v___x_2469_);
v___x_2487_ = lean_box(0);
v_isShared_2488_ = v_isSharedCheck_2492_;
goto v_resetjp_2486_;
}
v_resetjp_2486_:
{
lean_object* v___x_2490_; 
if (v_isShared_2488_ == 0)
{
v___x_2490_ = v___x_2487_;
goto v_reusejp_2489_;
}
else
{
lean_object* v_reuseFailAlloc_2491_; 
v_reuseFailAlloc_2491_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2491_, 0, v_a_2485_);
v___x_2490_ = v_reuseFailAlloc_2491_;
goto v_reusejp_2489_;
}
v_reusejp_2489_:
{
return v___x_2490_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__45(lean_object* v_init_2493_, uint8_t v___x_2494_, lean_object* v_as_2495_, size_t v_sz_2496_, size_t v_i_2497_, lean_object* v_b_2498_, lean_object* v___y_2499_, lean_object* v___y_2500_){
_start:
{
uint8_t v___x_2502_; 
v___x_2502_ = lean_usize_dec_lt(v_i_2497_, v_sz_2496_);
if (v___x_2502_ == 0)
{
lean_object* v___x_2503_; 
v___x_2503_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2503_, 0, v_b_2498_);
return v___x_2503_;
}
else
{
lean_object* v_snd_2504_; lean_object* v___x_2506_; uint8_t v_isShared_2507_; uint8_t v_isSharedCheck_2538_; 
v_snd_2504_ = lean_ctor_get(v_b_2498_, 1);
v_isSharedCheck_2538_ = !lean_is_exclusive(v_b_2498_);
if (v_isSharedCheck_2538_ == 0)
{
lean_object* v_unused_2539_; 
v_unused_2539_ = lean_ctor_get(v_b_2498_, 0);
lean_dec(v_unused_2539_);
v___x_2506_ = v_b_2498_;
v_isShared_2507_ = v_isSharedCheck_2538_;
goto v_resetjp_2505_;
}
else
{
lean_inc(v_snd_2504_);
lean_dec(v_b_2498_);
v___x_2506_ = lean_box(0);
v_isShared_2507_ = v_isSharedCheck_2538_;
goto v_resetjp_2505_;
}
v_resetjp_2505_:
{
lean_object* v___x_2508_; lean_object* v_a_2509_; lean_object* v___x_2510_; 
v___x_2508_ = lean_box(0);
v_a_2509_ = lean_array_uget_borrowed(v_as_2495_, v_i_2497_);
lean_inc(v_snd_2504_);
v___x_2510_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32(v_init_2493_, v___x_2494_, v_a_2509_, v_snd_2504_, v___y_2499_, v___y_2500_);
if (lean_obj_tag(v___x_2510_) == 0)
{
lean_object* v_a_2511_; lean_object* v___x_2513_; uint8_t v_isShared_2514_; uint8_t v_isSharedCheck_2529_; 
v_a_2511_ = lean_ctor_get(v___x_2510_, 0);
v_isSharedCheck_2529_ = !lean_is_exclusive(v___x_2510_);
if (v_isSharedCheck_2529_ == 0)
{
v___x_2513_ = v___x_2510_;
v_isShared_2514_ = v_isSharedCheck_2529_;
goto v_resetjp_2512_;
}
else
{
lean_inc(v_a_2511_);
lean_dec(v___x_2510_);
v___x_2513_ = lean_box(0);
v_isShared_2514_ = v_isSharedCheck_2529_;
goto v_resetjp_2512_;
}
v_resetjp_2512_:
{
if (lean_obj_tag(v_a_2511_) == 0)
{
lean_object* v___x_2515_; lean_object* v___x_2517_; 
v___x_2515_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2515_, 0, v_a_2511_);
if (v_isShared_2507_ == 0)
{
lean_ctor_set(v___x_2506_, 0, v___x_2515_);
v___x_2517_ = v___x_2506_;
goto v_reusejp_2516_;
}
else
{
lean_object* v_reuseFailAlloc_2521_; 
v_reuseFailAlloc_2521_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2521_, 0, v___x_2515_);
lean_ctor_set(v_reuseFailAlloc_2521_, 1, v_snd_2504_);
v___x_2517_ = v_reuseFailAlloc_2521_;
goto v_reusejp_2516_;
}
v_reusejp_2516_:
{
lean_object* v___x_2519_; 
if (v_isShared_2514_ == 0)
{
lean_ctor_set(v___x_2513_, 0, v___x_2517_);
v___x_2519_ = v___x_2513_;
goto v_reusejp_2518_;
}
else
{
lean_object* v_reuseFailAlloc_2520_; 
v_reuseFailAlloc_2520_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2520_, 0, v___x_2517_);
v___x_2519_ = v_reuseFailAlloc_2520_;
goto v_reusejp_2518_;
}
v_reusejp_2518_:
{
return v___x_2519_;
}
}
}
else
{
lean_object* v_a_2522_; lean_object* v___x_2524_; 
lean_del_object(v___x_2513_);
lean_dec(v_snd_2504_);
v_a_2522_ = lean_ctor_get(v_a_2511_, 0);
lean_inc(v_a_2522_);
lean_dec_ref_known(v_a_2511_, 1);
if (v_isShared_2507_ == 0)
{
lean_ctor_set(v___x_2506_, 1, v_a_2522_);
lean_ctor_set(v___x_2506_, 0, v___x_2508_);
v___x_2524_ = v___x_2506_;
goto v_reusejp_2523_;
}
else
{
lean_object* v_reuseFailAlloc_2528_; 
v_reuseFailAlloc_2528_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2528_, 0, v___x_2508_);
lean_ctor_set(v_reuseFailAlloc_2528_, 1, v_a_2522_);
v___x_2524_ = v_reuseFailAlloc_2528_;
goto v_reusejp_2523_;
}
v_reusejp_2523_:
{
size_t v___x_2525_; size_t v___x_2526_; 
v___x_2525_ = ((size_t)1ULL);
v___x_2526_ = lean_usize_add(v_i_2497_, v___x_2525_);
v_i_2497_ = v___x_2526_;
v_b_2498_ = v___x_2524_;
goto _start;
}
}
}
}
else
{
lean_object* v_a_2530_; lean_object* v___x_2532_; uint8_t v_isShared_2533_; uint8_t v_isSharedCheck_2537_; 
lean_del_object(v___x_2506_);
lean_dec(v_snd_2504_);
v_a_2530_ = lean_ctor_get(v___x_2510_, 0);
v_isSharedCheck_2537_ = !lean_is_exclusive(v___x_2510_);
if (v_isSharedCheck_2537_ == 0)
{
v___x_2532_ = v___x_2510_;
v_isShared_2533_ = v_isSharedCheck_2537_;
goto v_resetjp_2531_;
}
else
{
lean_inc(v_a_2530_);
lean_dec(v___x_2510_);
v___x_2532_ = lean_box(0);
v_isShared_2533_ = v_isSharedCheck_2537_;
goto v_resetjp_2531_;
}
v_resetjp_2531_:
{
lean_object* v___x_2535_; 
if (v_isShared_2533_ == 0)
{
v___x_2535_ = v___x_2532_;
goto v_reusejp_2534_;
}
else
{
lean_object* v_reuseFailAlloc_2536_; 
v_reuseFailAlloc_2536_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2536_, 0, v_a_2530_);
v___x_2535_ = v_reuseFailAlloc_2536_;
goto v_reusejp_2534_;
}
v_reusejp_2534_:
{
return v___x_2535_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__45___boxed(lean_object* v_init_2540_, lean_object* v___x_2541_, lean_object* v_as_2542_, lean_object* v_sz_2543_, lean_object* v_i_2544_, lean_object* v_b_2545_, lean_object* v___y_2546_, lean_object* v___y_2547_, lean_object* v___y_2548_){
_start:
{
uint8_t v___x_41072__boxed_2549_; size_t v_sz_boxed_2550_; size_t v_i_boxed_2551_; lean_object* v_res_2552_; 
v___x_41072__boxed_2549_ = lean_unbox(v___x_2541_);
v_sz_boxed_2550_ = lean_unbox_usize(v_sz_2543_);
lean_dec(v_sz_2543_);
v_i_boxed_2551_ = lean_unbox_usize(v_i_2544_);
lean_dec(v_i_2544_);
v_res_2552_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__45(v_init_2540_, v___x_41072__boxed_2549_, v_as_2542_, v_sz_boxed_2550_, v_i_boxed_2551_, v_b_2545_, v___y_2546_, v___y_2547_);
lean_dec(v___y_2547_);
lean_dec_ref(v___y_2546_);
lean_dec_ref(v_as_2542_);
lean_dec_ref(v_init_2540_);
return v_res_2552_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32___boxed(lean_object* v_init_2553_, lean_object* v___x_2554_, lean_object* v_n_2555_, lean_object* v_b_2556_, lean_object* v___y_2557_, lean_object* v___y_2558_, lean_object* v___y_2559_){
_start:
{
uint8_t v___x_41092__boxed_2560_; lean_object* v_res_2561_; 
v___x_41092__boxed_2560_ = lean_unbox(v___x_2554_);
v_res_2561_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32(v_init_2553_, v___x_41092__boxed_2560_, v_n_2555_, v_b_2556_, v___y_2557_, v___y_2558_);
lean_dec(v___y_2558_);
lean_dec_ref(v___y_2557_);
lean_dec_ref(v_n_2555_);
lean_dec_ref(v_init_2553_);
return v_res_2561_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33_spec__48___redArg(uint8_t v___x_2562_, lean_object* v_as_2563_, size_t v_sz_2564_, size_t v_i_2565_, lean_object* v_b_2566_, lean_object* v___y_2567_){
_start:
{
uint8_t v___x_2569_; 
v___x_2569_ = lean_usize_dec_lt(v_i_2565_, v_sz_2564_);
if (v___x_2569_ == 0)
{
lean_object* v___x_2570_; 
v___x_2570_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2570_, 0, v_b_2566_);
return v___x_2570_;
}
else
{
lean_object* v_snd_2571_; lean_object* v___x_2573_; uint8_t v_isShared_2574_; uint8_t v_isSharedCheck_2608_; 
v_snd_2571_ = lean_ctor_get(v_b_2566_, 1);
v_isSharedCheck_2608_ = !lean_is_exclusive(v_b_2566_);
if (v_isSharedCheck_2608_ == 0)
{
lean_object* v_unused_2609_; 
v_unused_2609_ = lean_ctor_get(v_b_2566_, 0);
lean_dec(v_unused_2609_);
v___x_2573_ = v_b_2566_;
v_isShared_2574_ = v_isSharedCheck_2608_;
goto v_resetjp_2572_;
}
else
{
lean_inc(v_snd_2571_);
lean_dec(v_b_2566_);
v___x_2573_ = lean_box(0);
v_isShared_2574_ = v_isSharedCheck_2608_;
goto v_resetjp_2572_;
}
v_resetjp_2572_:
{
lean_object* v_ref_2575_; lean_object* v_a_2576_; lean_object* v_ref_2577_; lean_object* v_msg_2578_; lean_object* v___x_2580_; uint8_t v_isShared_2581_; uint8_t v_isSharedCheck_2607_; 
v_ref_2575_ = lean_ctor_get(v___y_2567_, 2);
v_a_2576_ = lean_array_uget(v_as_2563_, v_i_2565_);
v_ref_2577_ = lean_ctor_get(v_a_2576_, 0);
v_msg_2578_ = lean_ctor_get(v_a_2576_, 1);
v_isSharedCheck_2607_ = !lean_is_exclusive(v_a_2576_);
if (v_isSharedCheck_2607_ == 0)
{
v___x_2580_ = v_a_2576_;
v_isShared_2581_ = v_isSharedCheck_2607_;
goto v_resetjp_2579_;
}
else
{
lean_inc(v_msg_2578_);
lean_inc(v_ref_2577_);
lean_dec(v_a_2576_);
v___x_2580_ = lean_box(0);
v_isShared_2581_ = v_isSharedCheck_2607_;
goto v_resetjp_2579_;
}
v_resetjp_2579_:
{
lean_object* v___x_2582_; lean_object* v___y_2584_; lean_object* v___y_2585_; lean_object* v_ref_2599_; lean_object* v___y_2601_; lean_object* v___x_2604_; 
v___x_2582_ = lean_box(0);
v_ref_2599_ = l_Lean_replaceRef(v_ref_2577_, v_ref_2575_);
lean_dec(v_ref_2577_);
v___x_2604_ = l_Lean_Syntax_getPos_x3f(v_ref_2599_, v___x_2562_);
if (lean_obj_tag(v___x_2604_) == 0)
{
lean_object* v___x_2605_; 
v___x_2605_ = lean_unsigned_to_nat(0u);
v___y_2601_ = v___x_2605_;
goto v___jp_2600_;
}
else
{
lean_object* v_val_2606_; 
v_val_2606_ = lean_ctor_get(v___x_2604_, 0);
lean_inc(v_val_2606_);
lean_dec_ref_known(v___x_2604_, 1);
v___y_2601_ = v_val_2606_;
goto v___jp_2600_;
}
v___jp_2583_:
{
lean_object* v___x_2587_; 
if (v_isShared_2574_ == 0)
{
lean_ctor_set(v___x_2573_, 1, v___y_2585_);
lean_ctor_set(v___x_2573_, 0, v___y_2584_);
v___x_2587_ = v___x_2573_;
goto v_reusejp_2586_;
}
else
{
lean_object* v_reuseFailAlloc_2598_; 
v_reuseFailAlloc_2598_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2598_, 0, v___y_2584_);
lean_ctor_set(v_reuseFailAlloc_2598_, 1, v___y_2585_);
v___x_2587_ = v_reuseFailAlloc_2598_;
goto v_reusejp_2586_;
}
v_reusejp_2586_:
{
lean_object* v___x_2588_; lean_object* v___x_2589_; lean_object* v___x_2590_; lean_object* v_pos2traces_2591_; lean_object* v___x_2593_; 
v___x_2588_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56___redArg___closed__0));
v___x_2589_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22___redArg(v_snd_2571_, v___x_2587_, v___x_2588_);
v___x_2590_ = lean_array_push(v___x_2589_, v_msg_2578_);
v_pos2traces_2591_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23___redArg(v_snd_2571_, v___x_2587_, v___x_2590_);
if (v_isShared_2581_ == 0)
{
lean_ctor_set(v___x_2580_, 1, v_pos2traces_2591_);
lean_ctor_set(v___x_2580_, 0, v___x_2582_);
v___x_2593_ = v___x_2580_;
goto v_reusejp_2592_;
}
else
{
lean_object* v_reuseFailAlloc_2597_; 
v_reuseFailAlloc_2597_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2597_, 0, v___x_2582_);
lean_ctor_set(v_reuseFailAlloc_2597_, 1, v_pos2traces_2591_);
v___x_2593_ = v_reuseFailAlloc_2597_;
goto v_reusejp_2592_;
}
v_reusejp_2592_:
{
size_t v___x_2594_; size_t v___x_2595_; 
v___x_2594_ = ((size_t)1ULL);
v___x_2595_ = lean_usize_add(v_i_2565_, v___x_2594_);
v_i_2565_ = v___x_2595_;
v_b_2566_ = v___x_2593_;
goto _start;
}
}
}
v___jp_2600_:
{
lean_object* v___x_2602_; 
v___x_2602_ = l_Lean_Syntax_getTailPos_x3f(v_ref_2599_, v___x_2562_);
lean_dec(v_ref_2599_);
if (lean_obj_tag(v___x_2602_) == 0)
{
lean_inc(v___y_2601_);
v___y_2584_ = v___y_2601_;
v___y_2585_ = v___y_2601_;
goto v___jp_2583_;
}
else
{
lean_object* v_val_2603_; 
v_val_2603_ = lean_ctor_get(v___x_2602_, 0);
lean_inc(v_val_2603_);
lean_dec_ref_known(v___x_2602_, 1);
v___y_2584_ = v___y_2601_;
v___y_2585_ = v_val_2603_;
goto v___jp_2583_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33_spec__48___redArg___boxed(lean_object* v___x_2610_, lean_object* v_as_2611_, lean_object* v_sz_2612_, lean_object* v_i_2613_, lean_object* v_b_2614_, lean_object* v___y_2615_, lean_object* v___y_2616_){
_start:
{
uint8_t v___x_41275__boxed_2617_; size_t v_sz_boxed_2618_; size_t v_i_boxed_2619_; lean_object* v_res_2620_; 
v___x_41275__boxed_2617_ = lean_unbox(v___x_2610_);
v_sz_boxed_2618_ = lean_unbox_usize(v_sz_2612_);
lean_dec(v_sz_2612_);
v_i_boxed_2619_ = lean_unbox_usize(v_i_2613_);
lean_dec(v_i_2613_);
v_res_2620_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33_spec__48___redArg(v___x_41275__boxed_2617_, v_as_2611_, v_sz_boxed_2618_, v_i_boxed_2619_, v_b_2614_, v___y_2615_);
lean_dec_ref(v___y_2615_);
lean_dec_ref(v_as_2611_);
return v_res_2620_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33(uint8_t v___x_2621_, lean_object* v_as_2622_, size_t v_sz_2623_, size_t v_i_2624_, lean_object* v_b_2625_, lean_object* v___y_2626_, lean_object* v___y_2627_){
_start:
{
uint8_t v___x_2629_; 
v___x_2629_ = lean_usize_dec_lt(v_i_2624_, v_sz_2623_);
if (v___x_2629_ == 0)
{
lean_object* v___x_2630_; 
v___x_2630_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2630_, 0, v_b_2625_);
return v___x_2630_;
}
else
{
lean_object* v_snd_2631_; lean_object* v___x_2633_; uint8_t v_isShared_2634_; uint8_t v_isSharedCheck_2668_; 
v_snd_2631_ = lean_ctor_get(v_b_2625_, 1);
v_isSharedCheck_2668_ = !lean_is_exclusive(v_b_2625_);
if (v_isSharedCheck_2668_ == 0)
{
lean_object* v_unused_2669_; 
v_unused_2669_ = lean_ctor_get(v_b_2625_, 0);
lean_dec(v_unused_2669_);
v___x_2633_ = v_b_2625_;
v_isShared_2634_ = v_isSharedCheck_2668_;
goto v_resetjp_2632_;
}
else
{
lean_inc(v_snd_2631_);
lean_dec(v_b_2625_);
v___x_2633_ = lean_box(0);
v_isShared_2634_ = v_isSharedCheck_2668_;
goto v_resetjp_2632_;
}
v_resetjp_2632_:
{
lean_object* v_ref_2635_; lean_object* v_a_2636_; lean_object* v_ref_2637_; lean_object* v_msg_2638_; lean_object* v___x_2640_; uint8_t v_isShared_2641_; uint8_t v_isSharedCheck_2667_; 
v_ref_2635_ = lean_ctor_get(v___y_2626_, 2);
v_a_2636_ = lean_array_uget(v_as_2622_, v_i_2624_);
v_ref_2637_ = lean_ctor_get(v_a_2636_, 0);
v_msg_2638_ = lean_ctor_get(v_a_2636_, 1);
v_isSharedCheck_2667_ = !lean_is_exclusive(v_a_2636_);
if (v_isSharedCheck_2667_ == 0)
{
v___x_2640_ = v_a_2636_;
v_isShared_2641_ = v_isSharedCheck_2667_;
goto v_resetjp_2639_;
}
else
{
lean_inc(v_msg_2638_);
lean_inc(v_ref_2637_);
lean_dec(v_a_2636_);
v___x_2640_ = lean_box(0);
v_isShared_2641_ = v_isSharedCheck_2667_;
goto v_resetjp_2639_;
}
v_resetjp_2639_:
{
lean_object* v___x_2642_; lean_object* v___y_2644_; lean_object* v___y_2645_; lean_object* v_ref_2659_; lean_object* v___y_2661_; lean_object* v___x_2664_; 
v___x_2642_ = lean_box(0);
v_ref_2659_ = l_Lean_replaceRef(v_ref_2637_, v_ref_2635_);
lean_dec(v_ref_2637_);
v___x_2664_ = l_Lean_Syntax_getPos_x3f(v_ref_2659_, v___x_2621_);
if (lean_obj_tag(v___x_2664_) == 0)
{
lean_object* v___x_2665_; 
v___x_2665_ = lean_unsigned_to_nat(0u);
v___y_2661_ = v___x_2665_;
goto v___jp_2660_;
}
else
{
lean_object* v_val_2666_; 
v_val_2666_ = lean_ctor_get(v___x_2664_, 0);
lean_inc(v_val_2666_);
lean_dec_ref_known(v___x_2664_, 1);
v___y_2661_ = v_val_2666_;
goto v___jp_2660_;
}
v___jp_2643_:
{
lean_object* v___x_2647_; 
if (v_isShared_2634_ == 0)
{
lean_ctor_set(v___x_2633_, 1, v___y_2645_);
lean_ctor_set(v___x_2633_, 0, v___y_2644_);
v___x_2647_ = v___x_2633_;
goto v_reusejp_2646_;
}
else
{
lean_object* v_reuseFailAlloc_2658_; 
v_reuseFailAlloc_2658_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2658_, 0, v___y_2644_);
lean_ctor_set(v_reuseFailAlloc_2658_, 1, v___y_2645_);
v___x_2647_ = v_reuseFailAlloc_2658_;
goto v_reusejp_2646_;
}
v_reusejp_2646_:
{
lean_object* v___x_2648_; lean_object* v___x_2649_; lean_object* v___x_2650_; lean_object* v_pos2traces_2651_; lean_object* v___x_2653_; 
v___x_2648_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56___redArg___closed__0));
v___x_2649_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22___redArg(v_snd_2631_, v___x_2647_, v___x_2648_);
v___x_2650_ = lean_array_push(v___x_2649_, v_msg_2638_);
v_pos2traces_2651_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23___redArg(v_snd_2631_, v___x_2647_, v___x_2650_);
if (v_isShared_2641_ == 0)
{
lean_ctor_set(v___x_2640_, 1, v_pos2traces_2651_);
lean_ctor_set(v___x_2640_, 0, v___x_2642_);
v___x_2653_ = v___x_2640_;
goto v_reusejp_2652_;
}
else
{
lean_object* v_reuseFailAlloc_2657_; 
v_reuseFailAlloc_2657_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2657_, 0, v___x_2642_);
lean_ctor_set(v_reuseFailAlloc_2657_, 1, v_pos2traces_2651_);
v___x_2653_ = v_reuseFailAlloc_2657_;
goto v_reusejp_2652_;
}
v_reusejp_2652_:
{
size_t v___x_2654_; size_t v___x_2655_; lean_object* v___x_2656_; 
v___x_2654_ = ((size_t)1ULL);
v___x_2655_ = lean_usize_add(v_i_2624_, v___x_2654_);
v___x_2656_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33_spec__48___redArg(v___x_2621_, v_as_2622_, v_sz_2623_, v___x_2655_, v___x_2653_, v___y_2626_);
return v___x_2656_;
}
}
}
v___jp_2660_:
{
lean_object* v___x_2662_; 
v___x_2662_ = l_Lean_Syntax_getTailPos_x3f(v_ref_2659_, v___x_2621_);
lean_dec(v_ref_2659_);
if (lean_obj_tag(v___x_2662_) == 0)
{
lean_inc(v___y_2661_);
v___y_2644_ = v___y_2661_;
v___y_2645_ = v___y_2661_;
goto v___jp_2643_;
}
else
{
lean_object* v_val_2663_; 
v_val_2663_ = lean_ctor_get(v___x_2662_, 0);
lean_inc(v_val_2663_);
lean_dec_ref_known(v___x_2662_, 1);
v___y_2644_ = v___y_2661_;
v___y_2645_ = v_val_2663_;
goto v___jp_2643_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33___boxed(lean_object* v___x_2670_, lean_object* v_as_2671_, lean_object* v_sz_2672_, lean_object* v_i_2673_, lean_object* v_b_2674_, lean_object* v___y_2675_, lean_object* v___y_2676_, lean_object* v___y_2677_){
_start:
{
uint8_t v___x_41355__boxed_2678_; size_t v_sz_boxed_2679_; size_t v_i_boxed_2680_; lean_object* v_res_2681_; 
v___x_41355__boxed_2678_ = lean_unbox(v___x_2670_);
v_sz_boxed_2679_ = lean_unbox_usize(v_sz_2672_);
lean_dec(v_sz_2672_);
v_i_boxed_2680_ = lean_unbox_usize(v_i_2673_);
lean_dec(v_i_2673_);
v_res_2681_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33(v___x_41355__boxed_2678_, v_as_2671_, v_sz_boxed_2679_, v_i_boxed_2680_, v_b_2674_, v___y_2675_, v___y_2676_);
lean_dec(v___y_2676_);
lean_dec_ref(v___y_2675_);
lean_dec_ref(v_as_2671_);
return v_res_2681_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24(uint8_t v___x_2682_, lean_object* v_t_2683_, lean_object* v_init_2684_, lean_object* v___y_2685_, lean_object* v___y_2686_){
_start:
{
lean_object* v_root_2688_; lean_object* v_tail_2689_; lean_object* v___x_2690_; 
v_root_2688_ = lean_ctor_get(v_t_2683_, 0);
v_tail_2689_ = lean_ctor_get(v_t_2683_, 1);
lean_inc_ref(v_init_2684_);
v___x_2690_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32(v_init_2684_, v___x_2682_, v_root_2688_, v_init_2684_, v___y_2685_, v___y_2686_);
lean_dec_ref(v_init_2684_);
if (lean_obj_tag(v___x_2690_) == 0)
{
lean_object* v_a_2691_; lean_object* v___x_2693_; uint8_t v_isShared_2694_; uint8_t v_isSharedCheck_2727_; 
v_a_2691_ = lean_ctor_get(v___x_2690_, 0);
v_isSharedCheck_2727_ = !lean_is_exclusive(v___x_2690_);
if (v_isSharedCheck_2727_ == 0)
{
v___x_2693_ = v___x_2690_;
v_isShared_2694_ = v_isSharedCheck_2727_;
goto v_resetjp_2692_;
}
else
{
lean_inc(v_a_2691_);
lean_dec(v___x_2690_);
v___x_2693_ = lean_box(0);
v_isShared_2694_ = v_isSharedCheck_2727_;
goto v_resetjp_2692_;
}
v_resetjp_2692_:
{
if (lean_obj_tag(v_a_2691_) == 0)
{
lean_object* v_a_2695_; lean_object* v___x_2697_; 
v_a_2695_ = lean_ctor_get(v_a_2691_, 0);
lean_inc(v_a_2695_);
lean_dec_ref_known(v_a_2691_, 1);
if (v_isShared_2694_ == 0)
{
lean_ctor_set(v___x_2693_, 0, v_a_2695_);
v___x_2697_ = v___x_2693_;
goto v_reusejp_2696_;
}
else
{
lean_object* v_reuseFailAlloc_2698_; 
v_reuseFailAlloc_2698_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2698_, 0, v_a_2695_);
v___x_2697_ = v_reuseFailAlloc_2698_;
goto v_reusejp_2696_;
}
v_reusejp_2696_:
{
return v___x_2697_;
}
}
else
{
lean_object* v_a_2699_; lean_object* v___x_2700_; lean_object* v___x_2701_; size_t v_sz_2702_; size_t v___x_2703_; lean_object* v___x_2704_; 
lean_del_object(v___x_2693_);
v_a_2699_ = lean_ctor_get(v_a_2691_, 0);
lean_inc(v_a_2699_);
lean_dec_ref_known(v_a_2691_, 1);
v___x_2700_ = lean_box(0);
v___x_2701_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2701_, 0, v___x_2700_);
lean_ctor_set(v___x_2701_, 1, v_a_2699_);
v_sz_2702_ = lean_array_size(v_tail_2689_);
v___x_2703_ = ((size_t)0ULL);
v___x_2704_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33(v___x_2682_, v_tail_2689_, v_sz_2702_, v___x_2703_, v___x_2701_, v___y_2685_, v___y_2686_);
if (lean_obj_tag(v___x_2704_) == 0)
{
lean_object* v_a_2705_; lean_object* v___x_2707_; uint8_t v_isShared_2708_; uint8_t v_isSharedCheck_2718_; 
v_a_2705_ = lean_ctor_get(v___x_2704_, 0);
v_isSharedCheck_2718_ = !lean_is_exclusive(v___x_2704_);
if (v_isSharedCheck_2718_ == 0)
{
v___x_2707_ = v___x_2704_;
v_isShared_2708_ = v_isSharedCheck_2718_;
goto v_resetjp_2706_;
}
else
{
lean_inc(v_a_2705_);
lean_dec(v___x_2704_);
v___x_2707_ = lean_box(0);
v_isShared_2708_ = v_isSharedCheck_2718_;
goto v_resetjp_2706_;
}
v_resetjp_2706_:
{
lean_object* v_fst_2709_; 
v_fst_2709_ = lean_ctor_get(v_a_2705_, 0);
if (lean_obj_tag(v_fst_2709_) == 0)
{
lean_object* v_snd_2710_; lean_object* v___x_2712_; 
v_snd_2710_ = lean_ctor_get(v_a_2705_, 1);
lean_inc(v_snd_2710_);
lean_dec(v_a_2705_);
if (v_isShared_2708_ == 0)
{
lean_ctor_set(v___x_2707_, 0, v_snd_2710_);
v___x_2712_ = v___x_2707_;
goto v_reusejp_2711_;
}
else
{
lean_object* v_reuseFailAlloc_2713_; 
v_reuseFailAlloc_2713_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2713_, 0, v_snd_2710_);
v___x_2712_ = v_reuseFailAlloc_2713_;
goto v_reusejp_2711_;
}
v_reusejp_2711_:
{
return v___x_2712_;
}
}
else
{
lean_object* v_val_2714_; lean_object* v___x_2716_; 
lean_inc_ref(v_fst_2709_);
lean_dec(v_a_2705_);
v_val_2714_ = lean_ctor_get(v_fst_2709_, 0);
lean_inc(v_val_2714_);
lean_dec_ref_known(v_fst_2709_, 1);
if (v_isShared_2708_ == 0)
{
lean_ctor_set(v___x_2707_, 0, v_val_2714_);
v___x_2716_ = v___x_2707_;
goto v_reusejp_2715_;
}
else
{
lean_object* v_reuseFailAlloc_2717_; 
v_reuseFailAlloc_2717_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2717_, 0, v_val_2714_);
v___x_2716_ = v_reuseFailAlloc_2717_;
goto v_reusejp_2715_;
}
v_reusejp_2715_:
{
return v___x_2716_;
}
}
}
}
else
{
lean_object* v_a_2719_; lean_object* v___x_2721_; uint8_t v_isShared_2722_; uint8_t v_isSharedCheck_2726_; 
v_a_2719_ = lean_ctor_get(v___x_2704_, 0);
v_isSharedCheck_2726_ = !lean_is_exclusive(v___x_2704_);
if (v_isSharedCheck_2726_ == 0)
{
v___x_2721_ = v___x_2704_;
v_isShared_2722_ = v_isSharedCheck_2726_;
goto v_resetjp_2720_;
}
else
{
lean_inc(v_a_2719_);
lean_dec(v___x_2704_);
v___x_2721_ = lean_box(0);
v_isShared_2722_ = v_isSharedCheck_2726_;
goto v_resetjp_2720_;
}
v_resetjp_2720_:
{
lean_object* v___x_2724_; 
if (v_isShared_2722_ == 0)
{
v___x_2724_ = v___x_2721_;
goto v_reusejp_2723_;
}
else
{
lean_object* v_reuseFailAlloc_2725_; 
v_reuseFailAlloc_2725_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2725_, 0, v_a_2719_);
v___x_2724_ = v_reuseFailAlloc_2725_;
goto v_reusejp_2723_;
}
v_reusejp_2723_:
{
return v___x_2724_;
}
}
}
}
}
}
else
{
lean_object* v_a_2728_; lean_object* v___x_2730_; uint8_t v_isShared_2731_; uint8_t v_isSharedCheck_2735_; 
v_a_2728_ = lean_ctor_get(v___x_2690_, 0);
v_isSharedCheck_2735_ = !lean_is_exclusive(v___x_2690_);
if (v_isSharedCheck_2735_ == 0)
{
v___x_2730_ = v___x_2690_;
v_isShared_2731_ = v_isSharedCheck_2735_;
goto v_resetjp_2729_;
}
else
{
lean_inc(v_a_2728_);
lean_dec(v___x_2690_);
v___x_2730_ = lean_box(0);
v_isShared_2731_ = v_isSharedCheck_2735_;
goto v_resetjp_2729_;
}
v_resetjp_2729_:
{
lean_object* v___x_2733_; 
if (v_isShared_2731_ == 0)
{
v___x_2733_ = v___x_2730_;
goto v_reusejp_2732_;
}
else
{
lean_object* v_reuseFailAlloc_2734_; 
v_reuseFailAlloc_2734_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2734_, 0, v_a_2728_);
v___x_2733_ = v_reuseFailAlloc_2734_;
goto v_reusejp_2732_;
}
v_reusejp_2732_:
{
return v___x_2733_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24___boxed(lean_object* v___x_2736_, lean_object* v_t_2737_, lean_object* v_init_2738_, lean_object* v___y_2739_, lean_object* v___y_2740_, lean_object* v___y_2741_){
_start:
{
uint8_t v___x_41436__boxed_2742_; lean_object* v_res_2743_; 
v___x_41436__boxed_2742_ = lean_unbox(v___x_2736_);
v_res_2743_ = l_Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24(v___x_41436__boxed_2742_, v_t_2737_, v_init_2738_, v___y_2739_, v___y_2740_);
lean_dec(v___y_2740_);
lean_dec_ref(v___y_2739_);
lean_dec_ref(v_t_2737_);
return v_res_2743_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__0(void){
_start:
{
lean_object* v___x_2744_; lean_object* v___x_2745_; lean_object* v___x_2746_; 
v___x_2744_ = lean_unsigned_to_nat(32u);
v___x_2745_ = lean_mk_empty_array_with_capacity(v___x_2744_);
v___x_2746_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2746_, 0, v___x_2745_);
return v___x_2746_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__1(void){
_start:
{
size_t v___x_2747_; lean_object* v___x_2748_; lean_object* v___x_2749_; lean_object* v___x_2750_; lean_object* v___x_2751_; lean_object* v___x_2752_; 
v___x_2747_ = ((size_t)5ULL);
v___x_2748_ = lean_unsigned_to_nat(0u);
v___x_2749_ = lean_unsigned_to_nat(32u);
v___x_2750_ = lean_mk_empty_array_with_capacity(v___x_2749_);
v___x_2751_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__0);
v___x_2752_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2752_, 0, v___x_2751_);
lean_ctor_set(v___x_2752_, 1, v___x_2750_);
lean_ctor_set(v___x_2752_, 2, v___x_2748_);
lean_ctor_set(v___x_2752_, 3, v___x_2748_);
lean_ctor_set_usize(v___x_2752_, 4, v___x_2747_);
return v___x_2752_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg(lean_object* v___y_2753_){
_start:
{
lean_object* v___x_2755_; lean_object* v_traceState_2756_; lean_object* v_traces_2757_; lean_object* v___x_2758_; lean_object* v_traceState_2759_; lean_object* v_env_2760_; lean_object* v_nextMacroScope_2761_; lean_object* v_ngen_2762_; lean_object* v_auxDeclNGen_2763_; lean_object* v_cache_2764_; lean_object* v_recordedDeps_2765_; lean_object* v_messages_2766_; lean_object* v_infoState_2767_; lean_object* v_snapshotTasks_2768_; lean_object* v___x_2770_; uint8_t v_isShared_2771_; uint8_t v_isSharedCheck_2787_; 
v___x_2755_ = lean_st_ref_get(v___y_2753_);
v_traceState_2756_ = lean_ctor_get(v___x_2755_, 4);
lean_inc_ref(v_traceState_2756_);
lean_dec(v___x_2755_);
v_traces_2757_ = lean_ctor_get(v_traceState_2756_, 0);
lean_inc_ref(v_traces_2757_);
lean_dec_ref(v_traceState_2756_);
v___x_2758_ = lean_st_ref_take(v___y_2753_);
v_traceState_2759_ = lean_ctor_get(v___x_2758_, 4);
v_env_2760_ = lean_ctor_get(v___x_2758_, 0);
v_nextMacroScope_2761_ = lean_ctor_get(v___x_2758_, 1);
v_ngen_2762_ = lean_ctor_get(v___x_2758_, 2);
v_auxDeclNGen_2763_ = lean_ctor_get(v___x_2758_, 3);
v_cache_2764_ = lean_ctor_get(v___x_2758_, 5);
v_recordedDeps_2765_ = lean_ctor_get(v___x_2758_, 6);
v_messages_2766_ = lean_ctor_get(v___x_2758_, 7);
v_infoState_2767_ = lean_ctor_get(v___x_2758_, 8);
v_snapshotTasks_2768_ = lean_ctor_get(v___x_2758_, 9);
v_isSharedCheck_2787_ = !lean_is_exclusive(v___x_2758_);
if (v_isSharedCheck_2787_ == 0)
{
v___x_2770_ = v___x_2758_;
v_isShared_2771_ = v_isSharedCheck_2787_;
goto v_resetjp_2769_;
}
else
{
lean_inc(v_snapshotTasks_2768_);
lean_inc(v_infoState_2767_);
lean_inc(v_messages_2766_);
lean_inc(v_recordedDeps_2765_);
lean_inc(v_cache_2764_);
lean_inc(v_traceState_2759_);
lean_inc(v_auxDeclNGen_2763_);
lean_inc(v_ngen_2762_);
lean_inc(v_nextMacroScope_2761_);
lean_inc(v_env_2760_);
lean_dec(v___x_2758_);
v___x_2770_ = lean_box(0);
v_isShared_2771_ = v_isSharedCheck_2787_;
goto v_resetjp_2769_;
}
v_resetjp_2769_:
{
uint64_t v_tid_2772_; lean_object* v___x_2774_; uint8_t v_isShared_2775_; uint8_t v_isSharedCheck_2785_; 
v_tid_2772_ = lean_ctor_get_uint64(v_traceState_2759_, sizeof(void*)*1);
v_isSharedCheck_2785_ = !lean_is_exclusive(v_traceState_2759_);
if (v_isSharedCheck_2785_ == 0)
{
lean_object* v_unused_2786_; 
v_unused_2786_ = lean_ctor_get(v_traceState_2759_, 0);
lean_dec(v_unused_2786_);
v___x_2774_ = v_traceState_2759_;
v_isShared_2775_ = v_isSharedCheck_2785_;
goto v_resetjp_2773_;
}
else
{
lean_dec(v_traceState_2759_);
v___x_2774_ = lean_box(0);
v_isShared_2775_ = v_isSharedCheck_2785_;
goto v_resetjp_2773_;
}
v_resetjp_2773_:
{
lean_object* v___x_2776_; lean_object* v___x_2778_; 
v___x_2776_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__1);
if (v_isShared_2775_ == 0)
{
lean_ctor_set(v___x_2774_, 0, v___x_2776_);
v___x_2778_ = v___x_2774_;
goto v_reusejp_2777_;
}
else
{
lean_object* v_reuseFailAlloc_2784_; 
v_reuseFailAlloc_2784_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2784_, 0, v___x_2776_);
lean_ctor_set_uint64(v_reuseFailAlloc_2784_, sizeof(void*)*1, v_tid_2772_);
v___x_2778_ = v_reuseFailAlloc_2784_;
goto v_reusejp_2777_;
}
v_reusejp_2777_:
{
lean_object* v___x_2780_; 
if (v_isShared_2771_ == 0)
{
lean_ctor_set(v___x_2770_, 4, v___x_2778_);
v___x_2780_ = v___x_2770_;
goto v_reusejp_2779_;
}
else
{
lean_object* v_reuseFailAlloc_2783_; 
v_reuseFailAlloc_2783_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2783_, 0, v_env_2760_);
lean_ctor_set(v_reuseFailAlloc_2783_, 1, v_nextMacroScope_2761_);
lean_ctor_set(v_reuseFailAlloc_2783_, 2, v_ngen_2762_);
lean_ctor_set(v_reuseFailAlloc_2783_, 3, v_auxDeclNGen_2763_);
lean_ctor_set(v_reuseFailAlloc_2783_, 4, v___x_2778_);
lean_ctor_set(v_reuseFailAlloc_2783_, 5, v_cache_2764_);
lean_ctor_set(v_reuseFailAlloc_2783_, 6, v_recordedDeps_2765_);
lean_ctor_set(v_reuseFailAlloc_2783_, 7, v_messages_2766_);
lean_ctor_set(v_reuseFailAlloc_2783_, 8, v_infoState_2767_);
lean_ctor_set(v_reuseFailAlloc_2783_, 9, v_snapshotTasks_2768_);
v___x_2780_ = v_reuseFailAlloc_2783_;
goto v_reusejp_2779_;
}
v_reusejp_2779_:
{
lean_object* v___x_2781_; lean_object* v___x_2782_; 
v___x_2781_ = lean_st_ref_put(v___y_2753_, v___x_2780_);
v___x_2782_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2782_, 0, v_traces_2757_);
return v___x_2782_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___boxed(lean_object* v___y_2788_, lean_object* v___y_2789_){
_start:
{
lean_object* v_res_2790_; 
v_res_2790_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg(v___y_2788_);
lean_dec(v___y_2788_);
return v_res_2790_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__27(lean_object* v_x_2791_, lean_object* v_x_2792_){
_start:
{
if (lean_obj_tag(v_x_2792_) == 0)
{
return v_x_2791_;
}
else
{
lean_object* v_key_2793_; lean_object* v_value_2794_; lean_object* v_tail_2795_; lean_object* v___x_2796_; lean_object* v___x_2797_; 
v_key_2793_ = lean_ctor_get(v_x_2792_, 0);
v_value_2794_ = lean_ctor_get(v_x_2792_, 1);
v_tail_2795_ = lean_ctor_get(v_x_2792_, 2);
lean_inc(v_value_2794_);
lean_inc(v_key_2793_);
v___x_2796_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2796_, 0, v_key_2793_);
lean_ctor_set(v___x_2796_, 1, v_value_2794_);
v___x_2797_ = lean_array_push(v_x_2791_, v___x_2796_);
v_x_2791_ = v___x_2797_;
v_x_2792_ = v_tail_2795_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__27___boxed(lean_object* v_x_2799_, lean_object* v_x_2800_){
_start:
{
lean_object* v_res_2801_; 
v_res_2801_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__27(v_x_2799_, v_x_2800_);
lean_dec(v_x_2800_);
return v_res_2801_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__28(lean_object* v_as_2802_, size_t v_i_2803_, size_t v_stop_2804_, lean_object* v_b_2805_){
_start:
{
uint8_t v___x_2806_; 
v___x_2806_ = lean_usize_dec_eq(v_i_2803_, v_stop_2804_);
if (v___x_2806_ == 0)
{
lean_object* v___x_2807_; lean_object* v___x_2808_; size_t v___x_2809_; size_t v___x_2810_; 
v___x_2807_ = lean_array_uget_borrowed(v_as_2802_, v_i_2803_);
v___x_2808_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__27(v_b_2805_, v___x_2807_);
v___x_2809_ = ((size_t)1ULL);
v___x_2810_ = lean_usize_add(v_i_2803_, v___x_2809_);
v_i_2803_ = v___x_2810_;
v_b_2805_ = v___x_2808_;
goto _start;
}
else
{
return v_b_2805_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__28___boxed(lean_object* v_as_2812_, lean_object* v_i_2813_, lean_object* v_stop_2814_, lean_object* v_b_2815_){
_start:
{
size_t v_i_boxed_2816_; size_t v_stop_boxed_2817_; lean_object* v_res_2818_; 
v_i_boxed_2816_ = lean_unbox_usize(v_i_2813_);
lean_dec(v_i_2813_);
v_stop_boxed_2817_ = lean_unbox_usize(v_stop_2814_);
lean_dec(v_stop_2814_);
v_res_2818_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__28(v_as_2812_, v_i_boxed_2816_, v_stop_boxed_2817_, v_b_2815_);
lean_dec_ref(v_as_2812_);
return v_res_2818_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get_x3f___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__19(lean_object* v_opts_2819_, lean_object* v_opt_2820_){
_start:
{
lean_object* v_name_2821_; lean_object* v_map_2822_; lean_object* v___x_2823_; 
v_name_2821_ = lean_ctor_get(v_opt_2820_, 0);
v_map_2822_ = lean_ctor_get(v_opts_2819_, 0);
v___x_2823_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_2822_, v_name_2821_);
if (lean_obj_tag(v___x_2823_) == 0)
{
lean_object* v___x_2824_; 
v___x_2824_ = lean_box(0);
return v___x_2824_;
}
else
{
lean_object* v_val_2825_; lean_object* v___x_2827_; uint8_t v_isShared_2828_; uint8_t v_isSharedCheck_2834_; 
v_val_2825_ = lean_ctor_get(v___x_2823_, 0);
v_isSharedCheck_2834_ = !lean_is_exclusive(v___x_2823_);
if (v_isSharedCheck_2834_ == 0)
{
v___x_2827_ = v___x_2823_;
v_isShared_2828_ = v_isSharedCheck_2834_;
goto v_resetjp_2826_;
}
else
{
lean_inc(v_val_2825_);
lean_dec(v___x_2823_);
v___x_2827_ = lean_box(0);
v_isShared_2828_ = v_isSharedCheck_2834_;
goto v_resetjp_2826_;
}
v_resetjp_2826_:
{
if (lean_obj_tag(v_val_2825_) == 0)
{
lean_object* v_v_2829_; lean_object* v___x_2831_; 
v_v_2829_ = lean_ctor_get(v_val_2825_, 0);
lean_inc_ref(v_v_2829_);
lean_dec_ref_known(v_val_2825_, 1);
if (v_isShared_2828_ == 0)
{
lean_ctor_set(v___x_2827_, 0, v_v_2829_);
v___x_2831_ = v___x_2827_;
goto v_reusejp_2830_;
}
else
{
lean_object* v_reuseFailAlloc_2832_; 
v_reuseFailAlloc_2832_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2832_, 0, v_v_2829_);
v___x_2831_ = v_reuseFailAlloc_2832_;
goto v_reusejp_2830_;
}
v_reusejp_2830_:
{
return v___x_2831_;
}
}
else
{
lean_object* v___x_2833_; 
lean_del_object(v___x_2827_);
lean_dec(v_val_2825_);
v___x_2833_ = lean_box(0);
return v___x_2833_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get_x3f___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__19___boxed(lean_object* v_opts_2835_, lean_object* v_opt_2836_){
_start:
{
lean_object* v_res_2837_; 
v_res_2837_ = l_Lean_Option_get_x3f___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__19(v_opts_2835_, v_opt_2836_);
lean_dec_ref(v_opt_2836_);
lean_dec_ref(v_opts_2835_);
return v_res_2837_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26___redArg___lam__0(lean_object* v_x_2838_, lean_object* v_x_2839_){
_start:
{
lean_object* v_fst_2840_; lean_object* v_fst_2841_; lean_object* v_fst_2842_; lean_object* v_fst_2843_; lean_object* v___x_2844_; lean_object* v___x_2845_; uint8_t v___x_2846_; 
v_fst_2840_ = lean_ctor_get(v_x_2838_, 0);
v_fst_2841_ = lean_ctor_get(v_x_2839_, 0);
v_fst_2842_ = lean_ctor_get(v_fst_2840_, 0);
v_fst_2843_ = lean_ctor_get(v_fst_2841_, 0);
v___x_2844_ = lean_unsigned_to_nat(1u);
v___x_2845_ = lean_nat_add(v_fst_2842_, v___x_2844_);
v___x_2846_ = lean_nat_dec_le(v___x_2845_, v_fst_2843_);
lean_dec(v___x_2845_);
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
lean_object* v___x_2859_; lean_object* v_fst_2860_; lean_object* v_fst_2861_; lean_object* v_fst_2862_; lean_object* v_fst_2863_; lean_object* v___x_2864_; lean_object* v___x_2865_; uint8_t v___x_2866_; 
v___x_2859_ = lean_array_fget_borrowed(v_as_2853_, v_k_2855_);
v_fst_2860_ = lean_ctor_get(v___x_2859_, 0);
v_fst_2861_ = lean_ctor_get(v_pivot_2852_, 0);
v_fst_2862_ = lean_ctor_get(v_fst_2860_, 0);
v_fst_2863_ = lean_ctor_get(v_fst_2861_, 0);
v___x_2864_ = lean_unsigned_to_nat(1u);
v___x_2865_ = lean_nat_add(v_fst_2862_, v___x_2864_);
v___x_2866_ = lean_nat_dec_le(v___x_2865_, v_fst_2863_);
lean_dec(v___x_2865_);
if (v___x_2866_ == 0)
{
lean_object* v___x_2867_; 
v___x_2867_ = lean_nat_add(v_k_2855_, v___x_2864_);
lean_dec(v_k_2855_);
v_k_2855_ = v___x_2867_;
goto _start;
}
else
{
lean_object* v___x_2869_; lean_object* v___x_2870_; lean_object* v___x_2871_; 
v___x_2869_ = lean_array_fswap(v_as_2853_, v_i_2854_, v_k_2855_);
v___x_2870_ = lean_nat_add(v_i_2854_, v___x_2864_);
lean_dec(v_i_2854_);
v___x_2871_ = lean_nat_add(v_k_2855_, v___x_2864_);
lean_dec(v_k_2855_);
v_as_2853_ = v___x_2869_;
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
if (lean_obj_tag(v___x_2934_) == 0)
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
if (lean_obj_tag(v___x_2945_) == 0)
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
if (lean_obj_tag(v___x_2952_) == 0)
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
v___x_2966_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26___redArg(v___y_2964_, v___y_2962_, v___y_2963_, v___y_2965_);
lean_dec(v___y_2965_);
lean_dec(v___y_2964_);
v___y_2948_ = v___x_2966_;
goto v___jp_2947_;
}
v___jp_2967_:
{
uint8_t v___x_2972_; 
v___x_2972_ = lean_nat_dec_le(v___y_2971_, v___y_2968_);
if (v___x_2972_ == 0)
{
lean_dec(v___y_2968_);
lean_inc(v___y_2971_);
v___y_2962_ = v___y_2969_;
v___y_2963_ = v___y_2971_;
v___y_2964_ = v___y_2970_;
v___y_2965_ = v___y_2971_;
goto v___jp_2961_;
}
else
{
v___y_2962_ = v___y_2969_;
v___y_2963_ = v___y_2971_;
v___y_2964_ = v___y_2970_;
v___y_2965_ = v___y_2968_;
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
v___y_2968_ = v___x_2978_;
v___y_2969_ = v___y_2974_;
v___y_2970_ = v___x_2975_;
v___y_2971_ = v___x_2978_;
goto v___jp_2967_;
}
else
{
v___y_2968_ = v___x_2978_;
v___y_2969_ = v___y_2974_;
v___y_2970_ = v___x_2975_;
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
else
{
lean_dec_ref_known(v___x_2934_, 1);
goto v___jp_2928_;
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
if (lean_obj_tag(v___x_3017_) == 0)
{
lean_object* v___x_3018_; 
lean_dec_ref_known(v___x_3017_, 1);
v___x_3018_ = l_Lean_addTraceAsMessages___at___00main_spec__11(v___y_3009_, v___y_3010_);
if (lean_obj_tag(v___x_3018_) == 0)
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
if (lean_obj_tag(v___x_3023_) == 0)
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
if (lean_obj_tag(v___x_3056_) == 0)
{
lean_object* v___x_3057_; 
lean_dec_ref_known(v___x_3056_, 1);
v___x_3057_ = l_Lean_Core_getAndEmptyMessageLog___redArg(v___y_3047_);
if (lean_obj_tag(v___x_3057_) == 0)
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
if (lean_obj_tag(v___x_3060_) == 0)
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
lean_object* v___x_3126_; lean_object* v___x_3127_; lean_object* v___x_3128_; 
v___x_3126_ = l_Lean_instInhabitedClassState_default;
v___x_3127_ = lean_box(0);
v___x_3128_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3128_, 0, v___x_3127_);
lean_ctor_set(v___x_3128_, 1, v___x_3126_);
return v___x_3128_;
}
}
static lean_object* _init_l_main___closed__3(void){
_start:
{
lean_object* v___x_3129_; lean_object* v___x_3130_; lean_object* v___x_3131_; 
v___x_3129_ = l_Lean_Meta_Match_Extension_instInhabitedState;
v___x_3130_ = lean_box(0);
v___x_3131_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3131_, 0, v___x_3130_);
lean_ctor_set(v___x_3131_, 1, v___x_3129_);
return v___x_3131_;
}
}
static lean_object* _init_l_main___closed__4(void){
_start:
{
lean_object* v___x_3132_; 
v___x_3132_ = l_Lean_PersistentHashMap_instInhabited___redArg();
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
lean_object* v___x_3136_; lean_object* v___x_3137_; 
v___x_3136_ = lean_obj_once(&l_main___closed__5, &l_main___closed__5_once, _init_l_main___closed__5);
v___x_3137_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_3136_);
return v___x_3137_;
}
}
static lean_object* _init_l_main___closed__7(void){
_start:
{
lean_object* v___x_3138_; 
v___x_3138_ = l_Array_instInhabited___redArg();
return v___x_3138_;
}
}
static lean_object* _init_l_main___closed__17(void){
_start:
{
lean_object* v___x_3151_; lean_object* v___x_3152_; lean_object* v___x_3153_; lean_object* v___x_3154_; lean_object* v___x_3155_; lean_object* v___x_3156_; 
v___x_3151_ = ((lean_object*)(l_main___closed__16));
v___x_3152_ = lean_unsigned_to_nat(27u);
v___x_3153_ = lean_unsigned_to_nat(160u);
v___x_3154_ = ((lean_object*)(l_main___closed__15));
v___x_3155_ = ((lean_object*)(l_main___closed__14));
v___x_3156_ = l_mkPanicMessageWithDecl(v___x_3155_, v___x_3154_, v___x_3153_, v___x_3152_, v___x_3151_);
return v___x_3156_;
}
}
static lean_object* _init_l_main___closed__19(void){
_start:
{
lean_object* v___x_3158_; lean_object* v___x_3159_; lean_object* v___x_3160_; lean_object* v___x_3161_; lean_object* v___x_3162_; lean_object* v___x_3163_; 
v___x_3158_ = ((lean_object*)(l_main___closed__16));
v___x_3159_ = lean_unsigned_to_nat(51u);
v___x_3160_ = lean_unsigned_to_nat(133u);
v___x_3161_ = ((lean_object*)(l_main___closed__15));
v___x_3162_ = ((lean_object*)(l_main___closed__14));
v___x_3163_ = l_mkPanicMessageWithDecl(v___x_3162_, v___x_3161_, v___x_3160_, v___x_3159_, v___x_3158_);
return v___x_3163_;
}
}
static lean_object* _init_l_main___closed__20(void){
_start:
{
lean_object* v___x_3164_; lean_object* v___x_3165_; lean_object* v___x_3166_; 
v___x_3164_ = lean_unsigned_to_nat(1u);
v___x_3165_ = l_Lean_firstFrontendMacroScope;
v___x_3166_ = lean_nat_add(v___x_3165_, v___x_3164_);
return v___x_3166_;
}
}
static lean_object* _init_l_main___closed__24(void){
_start:
{
lean_object* v___x_3173_; uint64_t v___x_3174_; lean_object* v___x_3175_; 
v___x_3173_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__1);
v___x_3174_ = 0ULL;
v___x_3175_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_3175_, 0, v___x_3173_);
lean_ctor_set_uint64(v___x_3175_, sizeof(void*)*1, v___x_3174_);
return v___x_3175_;
}
}
static lean_object* _init_l_main___closed__25(void){
_start:
{
lean_object* v___x_3176_; lean_object* v___x_3177_; 
v___x_3176_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__0);
v___x_3177_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3177_, 0, v___x_3176_);
return v___x_3177_;
}
}
static lean_object* _init_l_main___closed__26(void){
_start:
{
lean_object* v___x_3178_; lean_object* v___x_3179_; 
v___x_3178_ = lean_obj_once(&l_main___closed__25, &l_main___closed__25_once, _init_l_main___closed__25);
v___x_3179_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3179_, 0, v___x_3178_);
lean_ctor_set(v___x_3179_, 1, v___x_3178_);
return v___x_3179_;
}
}
static lean_object* _init_l_main___closed__28(void){
_start:
{
lean_object* v___x_3182_; lean_object* v___x_3183_; lean_object* v___x_3184_; lean_object* v___x_3185_; 
v___x_3182_ = lean_unsigned_to_nat(0u);
v___x_3183_ = l_Lean_Options_empty;
v___x_3184_ = ((lean_object*)(l_main___closed__27));
v___x_3185_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_3185_, 0, v___x_3184_);
lean_ctor_set(v___x_3185_, 1, v___x_3183_);
lean_ctor_set(v___x_3185_, 2, v___x_3184_);
lean_ctor_set(v___x_3185_, 3, v___x_3182_);
lean_ctor_set(v___x_3185_, 4, v___x_3182_);
lean_ctor_set(v___x_3185_, 5, v___x_3182_);
lean_ctor_set(v___x_3185_, 6, v___x_3184_);
lean_ctor_set(v___x_3185_, 7, v___x_3184_);
return v___x_3185_;
}
}
static lean_object* _init_l_main___closed__29(void){
_start:
{
lean_object* v___x_3186_; lean_object* v___x_3187_; lean_object* v___x_3188_; 
v___x_3186_ = l_Lean_NameSet_empty;
v___x_3187_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__1);
v___x_3188_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3188_, 0, v___x_3187_);
lean_ctor_set(v___x_3188_, 1, v___x_3187_);
lean_ctor_set(v___x_3188_, 2, v___x_3186_);
return v___x_3188_;
}
}
static lean_object* _init_l_main___closed__30(void){
_start:
{
lean_object* v___x_3189_; lean_object* v___x_3190_; uint8_t v___x_3191_; lean_object* v___x_3192_; 
v___x_3189_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__1);
v___x_3190_ = lean_obj_once(&l_main___closed__25, &l_main___closed__25_once, _init_l_main___closed__25);
v___x_3191_ = 1;
v___x_3192_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_3192_, 0, v___x_3190_);
lean_ctor_set(v___x_3192_, 1, v___x_3190_);
lean_ctor_set(v___x_3192_, 2, v___x_3189_);
lean_ctor_set_uint8(v___x_3192_, sizeof(void*)*3, v___x_3191_);
return v___x_3192_;
}
}
static uint8_t _init_l_main___closed__34(void){
_start:
{
uint8_t v___x_3197_; uint8_t v___x_3198_; uint8_t v___x_3199_; 
v___x_3197_ = 2;
v___x_3198_ = 0;
v___x_3199_ = l_Lean_instOrdOLeanLevel_ord(v___x_3198_, v___x_3197_);
return v___x_3199_;
}
}
static lean_object* _init_l_main___boxed__const__1(void){
_start:
{
uint32_t v___x_3200_; lean_object* v___x_3201_; 
v___x_3200_ = 1;
v___x_3201_ = lean_box_uint32(v___x_3200_);
return v___x_3201_;
}
}
static lean_object* _init_l_main___boxed__const__2(void){
_start:
{
uint32_t v___x_3202_; lean_object* v___x_3203_; 
v___x_3202_ = 0;
v___x_3203_ = lean_box_uint32(v___x_3202_);
return v___x_3203_;
}
}
LEAN_EXPORT lean_object* _lean_main(lean_object* v_args_3204_){
_start:
{
if (lean_obj_tag(v_args_3204_) == 1)
{
lean_object* v_tail_3229_; 
v_tail_3229_ = lean_ctor_get(v_args_3204_, 1);
lean_inc(v_tail_3229_);
if (lean_obj_tag(v_tail_3229_) == 1)
{
lean_object* v_tail_3230_; 
v_tail_3230_ = lean_ctor_get(v_tail_3229_, 1);
lean_inc(v_tail_3230_);
if (lean_obj_tag(v_tail_3230_) == 1)
{
lean_object* v_head_3231_; lean_object* v___x_3233_; uint8_t v_isShared_3234_; uint8_t v_isSharedCheck_3919_; 
v_head_3231_ = lean_ctor_get(v_args_3204_, 0);
v_isSharedCheck_3919_ = !lean_is_exclusive(v_args_3204_);
if (v_isSharedCheck_3919_ == 0)
{
lean_object* v_unused_3920_; 
v_unused_3920_ = lean_ctor_get(v_args_3204_, 1);
lean_dec(v_unused_3920_);
v___x_3233_ = v_args_3204_;
v_isShared_3234_ = v_isSharedCheck_3919_;
goto v_resetjp_3232_;
}
else
{
lean_inc(v_head_3231_);
lean_dec(v_args_3204_);
v___x_3233_ = lean_box(0);
v_isShared_3234_ = v_isSharedCheck_3919_;
goto v_resetjp_3232_;
}
v_resetjp_3232_:
{
lean_object* v_head_3235_; lean_object* v___x_3237_; uint8_t v_isShared_3238_; uint8_t v_isSharedCheck_3917_; 
v_head_3235_ = lean_ctor_get(v_tail_3229_, 0);
v_isSharedCheck_3917_ = !lean_is_exclusive(v_tail_3229_);
if (v_isSharedCheck_3917_ == 0)
{
lean_object* v_unused_3918_; 
v_unused_3918_ = lean_ctor_get(v_tail_3229_, 1);
lean_dec(v_unused_3918_);
v___x_3237_ = v_tail_3229_;
v_isShared_3238_ = v_isSharedCheck_3917_;
goto v_resetjp_3236_;
}
else
{
lean_inc(v_head_3235_);
lean_dec(v_tail_3229_);
v___x_3237_ = lean_box(0);
v_isShared_3238_ = v_isSharedCheck_3917_;
goto v_resetjp_3236_;
}
v_resetjp_3236_:
{
lean_object* v_head_3239_; lean_object* v_tail_3240_; lean_object* v___x_3242_; uint8_t v_isShared_3243_; uint8_t v_isSharedCheck_3916_; 
v_head_3239_ = lean_ctor_get(v_tail_3230_, 0);
v_tail_3240_ = lean_ctor_get(v_tail_3230_, 1);
v_isSharedCheck_3916_ = !lean_is_exclusive(v_tail_3230_);
if (v_isSharedCheck_3916_ == 0)
{
v___x_3242_ = v_tail_3230_;
v_isShared_3243_ = v_isSharedCheck_3916_;
goto v_resetjp_3241_;
}
else
{
lean_inc(v_tail_3240_);
lean_inc(v_head_3239_);
lean_dec(v_tail_3230_);
v___x_3242_ = lean_box(0);
v_isShared_3243_ = v_isSharedCheck_3916_;
goto v_resetjp_3241_;
}
v_resetjp_3241_:
{
lean_object* v___x_3244_; lean_object* v___x_3245_; lean_object* v___x_3246_; lean_object* v___x_3247_; lean_object* v___x_3248_; lean_object* v___x_3249_; lean_object* v___x_3250_; lean_object* v___x_3251_; lean_object* v___x_3252_; lean_object* v___x_3253_; 
v___x_3244_ = lean_obj_once(&l_main___closed__1, &l_main___closed__1_once, _init_l_main___closed__1);
v___x_3245_ = lean_box(0);
v___x_3246_ = lean_obj_once(&l_main___closed__2, &l_main___closed__2_once, _init_l_main___closed__2);
v___x_3247_ = lean_obj_once(&l_main___closed__3, &l_main___closed__3_once, _init_l_main___closed__3);
v___x_3248_ = lean_obj_once(&l_main___closed__4, &l_main___closed__4_once, _init_l_main___closed__4);
v___x_3249_ = lean_obj_once(&l_main___closed__6, &l_main___closed__6_once, _init_l_main___closed__6);
v___x_3250_ = lean_obj_once(&l_main___closed__7, &l_main___closed__7_once, _init_l_main___closed__7);
v___x_3251_ = lean_box(1);
v___x_3252_ = ((lean_object*)(l_main___closed__8));
v___x_3253_ = l_Lean_ModuleSetup_load(v_head_3231_);
lean_dec(v_head_3231_);
if (lean_obj_tag(v___x_3253_) == 0)
{
lean_object* v_a_3254_; lean_object* v_name_3255_; lean_object* v_package_x3f_3256_; lean_object* v_importArts_3257_; lean_object* v_options_3258_; lean_object* v___f_3259_; uint8_t v___x_3260_; lean_object* v___x_3261_; lean_object* v___x_3262_; lean_object* v___x_3264_; 
v_a_3254_ = lean_ctor_get(v___x_3253_, 0);
lean_inc(v_a_3254_);
lean_dec_ref_known(v___x_3253_, 1);
v_name_3255_ = lean_ctor_get(v_a_3254_, 0);
lean_inc(v_name_3255_);
v_package_x3f_3256_ = lean_ctor_get(v_a_3254_, 1);
lean_inc(v_package_x3f_3256_);
v_importArts_3257_ = lean_ctor_get(v_a_3254_, 3);
lean_inc(v_importArts_3257_);
v_options_3258_ = lean_ctor_get(v_a_3254_, 6);
lean_inc(v_options_3258_);
lean_dec(v_a_3254_);
v___f_3259_ = lean_alloc_closure((void*)(l_main___lam__0), 2, 1);
lean_closure_set(v___f_3259_, 0, v_package_x3f_3256_);
v___x_3260_ = 0;
v___x_3261_ = l_Lean_LeanOptions_toOptions(v_options_3258_);
v___x_3262_ = lean_box(v___x_3260_);
if (v_isShared_3243_ == 0)
{
lean_ctor_set_tag(v___x_3242_, 0);
lean_ctor_set(v___x_3242_, 1, v___x_3261_);
lean_ctor_set(v___x_3242_, 0, v___x_3262_);
v___x_3264_ = v___x_3242_;
goto v_reusejp_3263_;
}
else
{
lean_object* v_reuseFailAlloc_3907_; 
v_reuseFailAlloc_3907_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3907_, 0, v___x_3262_);
lean_ctor_set(v_reuseFailAlloc_3907_, 1, v___x_3261_);
v___x_3264_ = v_reuseFailAlloc_3907_;
goto v_reusejp_3263_;
}
v_reusejp_3263_:
{
lean_object* v___x_3265_; 
v___x_3265_ = l_List_forIn_x27_loop___at___00main_spec__2___redArg(v_tail_3240_, v___x_3264_);
lean_dec(v_tail_3240_);
if (lean_obj_tag(v___x_3265_) == 0)
{
lean_object* v_a_3266_; lean_object* v_fst_3267_; lean_object* v_snd_3268_; lean_object* v___x_3270_; uint8_t v_isShared_3271_; uint8_t v_isSharedCheck_3898_; 
v_a_3266_ = lean_ctor_get(v___x_3265_, 0);
lean_inc(v_a_3266_);
lean_dec_ref_known(v___x_3265_, 1);
v_fst_3267_ = lean_ctor_get(v_a_3266_, 0);
v_snd_3268_ = lean_ctor_get(v_a_3266_, 1);
v_isSharedCheck_3898_ = !lean_is_exclusive(v_a_3266_);
if (v_isSharedCheck_3898_ == 0)
{
v___x_3270_ = v_a_3266_;
v_isShared_3271_ = v_isSharedCheck_3898_;
goto v_resetjp_3269_;
}
else
{
lean_inc(v_snd_3268_);
lean_inc(v_fst_3267_);
lean_dec(v_a_3266_);
v___x_3270_ = lean_box(0);
v_isShared_3271_ = v_isSharedCheck_3898_;
goto v_resetjp_3269_;
}
v_resetjp_3269_:
{
lean_object* v___x_3272_; uint8_t v___x_3273_; lean_object* v___x_3274_; lean_object* v___x_3275_; lean_object* v___x_3276_; lean_object* v___x_3277_; uint8_t v___y_3279_; lean_object* v___y_3280_; lean_object* v___y_3281_; lean_object* v___y_3282_; uint8_t v___y_3283_; lean_object* v___y_3284_; lean_object* v___y_3285_; lean_object* v___y_3286_; lean_object* v___y_3287_; lean_object* v___y_3288_; lean_object* v___y_3289_; lean_object* v___y_3290_; lean_object* v___y_3291_; lean_object* v___y_3292_; lean_object* v___y_3293_; lean_object* v___y_3294_; lean_object* v___y_3295_; lean_object* v___y_3296_; lean_object* v___y_3297_; lean_object* v___y_3298_; lean_object* v___y_3299_; lean_object* v___y_3300_; uint8_t v___y_3439_; lean_object* v___y_3440_; lean_object* v___y_3441_; lean_object* v___y_3442_; lean_object* v___y_3443_; uint8_t v___y_3444_; lean_object* v___y_3445_; lean_object* v___y_3446_; lean_object* v___y_3447_; lean_object* v___y_3448_; lean_object* v___y_3449_; lean_object* v___y_3450_; lean_object* v_nextMacroScope_3451_; lean_object* v_ngen_3452_; lean_object* v_auxDeclNGen_3453_; lean_object* v_traceState_3454_; lean_object* v_recordedDeps_3455_; lean_object* v_messages_3456_; lean_object* v_infoState_3457_; lean_object* v_snapshotTasks_3458_; lean_object* v___y_3459_; lean_object* v___y_3460_; lean_object* v___y_3461_; lean_object* v___y_3462_; lean_object* v___y_3463_; lean_object* v___y_3464_; lean_object* v___y_3465_; lean_object* v___y_3466_; lean_object* v___y_3467_; lean_object* v___y_3468_; lean_object* v___y_3469_; lean_object* v___y_3470_; lean_object* v___y_3471_; lean_object* v___y_3472_; uint8_t v___y_3486_; lean_object* v___y_3487_; lean_object* v___y_3488_; lean_object* v___y_3489_; uint8_t v___y_3490_; lean_object* v___y_3491_; lean_object* v___y_3492_; lean_object* v___y_3493_; lean_object* v___y_3494_; lean_object* v___y_3495_; lean_object* v___y_3496_; lean_object* v___y_3497_; uint16_t v___y_3498_; lean_object* v___y_3499_; lean_object* v___y_3500_; lean_object* v___y_3501_; lean_object* v___y_3502_; lean_object* v___y_3503_; lean_object* v___y_3504_; lean_object* v___y_3505_; lean_object* v___y_3506_; lean_object* v___y_3507_; lean_object* v___y_3508_; lean_object* v___y_3509_; lean_object* v___y_3510_; lean_object* v_fileName_3511_; lean_object* v_fileMap_3512_; lean_object* v_currNamespace_3513_; lean_object* v_openDecls_3514_; lean_object* v_initHeartbeats_3515_; lean_object* v_maxHeartbeats_3516_; lean_object* v_quotContext_3517_; lean_object* v_currMacroScope_3518_; lean_object* v_cancelTk_x3f_3519_; lean_object* v_inheritedTraceOptions_3520_; lean_object* v_currRecDepth_3521_; lean_object* v_ref_3522_; uint8_t v_suppressElabErrors_3523_; uint8_t v_checkDeprecated_3524_; uint8_t v_isRecordingDeps_3525_; lean_object* v___y_3526_; uint8_t v___y_3549_; lean_object* v___y_3550_; lean_object* v___y_3551_; lean_object* v___y_3552_; lean_object* v___y_3553_; uint8_t v___y_3554_; lean_object* v___y_3555_; lean_object* v___y_3556_; lean_object* v___y_3557_; lean_object* v___y_3558_; lean_object* v___y_3559_; uint8_t v___y_3560_; lean_object* v___y_3561_; uint16_t v___y_3562_; lean_object* v___y_3563_; lean_object* v___y_3564_; lean_object* v___y_3565_; lean_object* v___y_3566_; lean_object* v___y_3567_; lean_object* v___y_3568_; lean_object* v___y_3569_; lean_object* v___y_3570_; lean_object* v___y_3571_; lean_object* v___y_3572_; lean_object* v___y_3573_; lean_object* v___y_3574_; lean_object* v___y_3575_; lean_object* v___x_3612_; 
v___x_3272_ = l_Lean_Compiler_compiler_inLeanIR;
v___x_3273_ = 1;
v___x_3274_ = l_Lean_Option_set___at___00main_spec__3(v_snd_3268_, v___x_3272_, v___x_3273_);
v___x_3275_ = l_Lean_maxHeartbeats;
v___x_3276_ = lean_unsigned_to_nat(0u);
v___x_3277_ = l_Lean_Option_set___at___00main_spec__5(v___x_3274_, v___x_3275_, v___x_3276_);
v___x_3612_ = lean_init_search_path();
if (lean_obj_tag(v___x_3612_) == 0)
{
lean_object* v___x_3613_; lean_object* v___x_3614_; lean_object* v___x_3615_; lean_object* v___x_3616_; lean_object* v___x_3617_; uint8_t v___x_3618_; lean_object* v___y_3620_; lean_object* v___y_3621_; lean_object* v___y_3622_; lean_object* v___y_3623_; lean_object* v___y_3733_; lean_object* v___y_3734_; lean_object* v___y_3735_; lean_object* v___y_3736_; lean_object* v___y_3737_; lean_object* v___y_3738_; uint8_t v___y_3739_; lean_object* v___y_3740_; lean_object* v___y_3750_; lean_object* v___y_3751_; lean_object* v___y_3752_; lean_object* v___y_3753_; lean_object* v___y_3768_; lean_object* v___y_3769_; lean_object* v___y_3770_; lean_object* v___y_3771_; lean_object* v___y_3772_; lean_object* v___y_3773_; lean_object* v___y_3779_; lean_object* v___y_3780_; lean_object* v___y_3781_; lean_object* v___y_3782_; lean_object* v___y_3783_; lean_object* v___y_3790_; lean_object* v___y_3791_; uint8_t v___y_3862_; uint8_t v___x_3889_; 
lean_dec_ref_known(v___x_3612_, 1);
v___x_3613_ = ((lean_object*)(l_main___closed__18));
lean_inc(v_name_3255_);
v___x_3614_ = lean_alloc_ctor(0, 1, 3);
lean_ctor_set(v___x_3614_, 0, v_name_3255_);
lean_ctor_set_uint8(v___x_3614_, sizeof(void*)*1, v___x_3273_);
lean_ctor_set_uint8(v___x_3614_, sizeof(void*)*1 + 1, v___x_3273_);
lean_ctor_set_uint8(v___x_3614_, sizeof(void*)*1 + 2, v___x_3260_);
v___x_3615_ = lean_unsigned_to_nat(1u);
v___x_3616_ = lean_mk_empty_array_with_capacity(v___x_3615_);
v___x_3617_ = lean_array_push(v___x_3616_, v___x_3614_);
v___x_3618_ = 0;
v___x_3889_ = lean_uint8_once(&l_main___closed__34, &l_main___closed__34_once, _init_l_main___closed__34);
if (v___x_3889_ == 0)
{
v___y_3862_ = v___x_3273_;
goto v___jp_3861_;
}
else
{
v___y_3862_ = v___x_3260_;
goto v___jp_3861_;
}
v___jp_3619_:
{
lean_object* v___x_3624_; lean_object* v_moduleData_3625_; lean_object* v___x_3626_; uint8_t v___x_3627_; 
v___x_3624_ = l_Lean_Environment_header(v___y_3623_);
v_moduleData_3625_ = lean_ctor_get(v___x_3624_, 7);
lean_inc_ref(v_moduleData_3625_);
lean_dec_ref(v___x_3624_);
v___x_3626_ = lean_array_get_size(v_moduleData_3625_);
v___x_3627_ = lean_nat_dec_lt(v___y_3621_, v___x_3626_);
if (v___x_3627_ == 0)
{
lean_object* v___x_3628_; lean_object* v___x_3629_; 
lean_dec_ref(v_moduleData_3625_);
lean_dec_ref(v___y_3623_);
lean_dec(v___y_3622_);
lean_dec(v___y_3621_);
lean_dec(v___y_3620_);
lean_dec_ref(v___x_3277_);
lean_del_object(v___x_3270_);
lean_dec(v_fst_3267_);
lean_dec(v_name_3255_);
lean_dec(v_head_3239_);
lean_del_object(v___x_3237_);
lean_dec(v_head_3235_);
v___x_3628_ = lean_obj_once(&l_main___closed__19, &l_main___closed__19_once, _init_l_main___closed__19);
v___x_3629_ = l_panic___at___00main_spec__7(v___x_3628_);
return v___x_3629_;
}
else
{
lean_object* v_base_3630_; lean_object* v_private_3631_; lean_object* v_header_3632_; lean_object* v_serverBaseExts_3633_; lean_object* v_checked_3634_; lean_object* v_asyncConstsMap_3635_; lean_object* v_asyncCtx_x3f_3636_; lean_object* v_importRealizationCtx_x3f_3637_; lean_object* v_localRealizationCtxMap_3638_; lean_object* v_allRealizations_3639_; uint8_t v_isExporting_3640_; uint8_t v_isRecordingDeps_3641_; lean_object* v_synthCacheRaw_x3f_3642_; lean_object* v_declChangeLog_3643_; lean_object* v_recordingConstGen_3644_; lean_object* v_constAddedGens_3645_; lean_object* v_constGen_3646_; lean_object* v___x_3648_; uint8_t v_isShared_3649_; uint8_t v_isSharedCheck_3730_; 
v_base_3630_ = lean_ctor_get(v___y_3623_, 0);
lean_inc_ref(v_base_3630_);
v_private_3631_ = lean_ctor_get(v_base_3630_, 0);
lean_inc(v_private_3631_);
v_header_3632_ = lean_ctor_get(v_private_3631_, 7);
lean_inc_ref(v_header_3632_);
v_serverBaseExts_3633_ = lean_ctor_get(v___y_3623_, 1);
v_checked_3634_ = lean_ctor_get(v___y_3623_, 2);
v_asyncConstsMap_3635_ = lean_ctor_get(v___y_3623_, 3);
v_asyncCtx_x3f_3636_ = lean_ctor_get(v___y_3623_, 4);
v_importRealizationCtx_x3f_3637_ = lean_ctor_get(v___y_3623_, 5);
v_localRealizationCtxMap_3638_ = lean_ctor_get(v___y_3623_, 6);
v_allRealizations_3639_ = lean_ctor_get(v___y_3623_, 7);
v_isExporting_3640_ = lean_ctor_get_uint8(v___y_3623_, sizeof(void*)*13);
v_isRecordingDeps_3641_ = lean_ctor_get_uint8(v___y_3623_, sizeof(void*)*13 + 1);
v_synthCacheRaw_x3f_3642_ = lean_ctor_get(v___y_3623_, 8);
v_declChangeLog_3643_ = lean_ctor_get(v___y_3623_, 9);
v_recordingConstGen_3644_ = lean_ctor_get(v___y_3623_, 10);
v_constAddedGens_3645_ = lean_ctor_get(v___y_3623_, 11);
v_constGen_3646_ = lean_ctor_get(v___y_3623_, 12);
v_isSharedCheck_3730_ = !lean_is_exclusive(v___y_3623_);
if (v_isSharedCheck_3730_ == 0)
{
lean_object* v_unused_3731_; 
v_unused_3731_ = lean_ctor_get(v___y_3623_, 0);
lean_dec(v_unused_3731_);
v___x_3648_ = v___y_3623_;
v_isShared_3649_ = v_isSharedCheck_3730_;
goto v_resetjp_3647_;
}
else
{
lean_inc(v_constGen_3646_);
lean_inc(v_constAddedGens_3645_);
lean_inc(v_recordingConstGen_3644_);
lean_inc(v_declChangeLog_3643_);
lean_inc(v_synthCacheRaw_x3f_3642_);
lean_inc(v_allRealizations_3639_);
lean_inc(v_localRealizationCtxMap_3638_);
lean_inc(v_importRealizationCtx_x3f_3637_);
lean_inc(v_asyncCtx_x3f_3636_);
lean_inc(v_asyncConstsMap_3635_);
lean_inc(v_checked_3634_);
lean_inc(v_serverBaseExts_3633_);
lean_dec(v___y_3623_);
v___x_3648_ = lean_box(0);
v_isShared_3649_ = v_isSharedCheck_3730_;
goto v_resetjp_3647_;
}
v_resetjp_3647_:
{
lean_object* v_public_3650_; lean_object* v___x_3652_; uint8_t v_isShared_3653_; uint8_t v_isSharedCheck_3728_; 
v_public_3650_ = lean_ctor_get(v_base_3630_, 1);
v_isSharedCheck_3728_ = !lean_is_exclusive(v_base_3630_);
if (v_isSharedCheck_3728_ == 0)
{
lean_object* v_unused_3729_; 
v_unused_3729_ = lean_ctor_get(v_base_3630_, 0);
lean_dec(v_unused_3729_);
v___x_3652_ = v_base_3630_;
v_isShared_3653_ = v_isSharedCheck_3728_;
goto v_resetjp_3651_;
}
else
{
lean_inc(v_public_3650_);
lean_dec(v_base_3630_);
v___x_3652_ = lean_box(0);
v_isShared_3653_ = v_isSharedCheck_3728_;
goto v_resetjp_3651_;
}
v_resetjp_3651_:
{
lean_object* v_constants_3654_; uint8_t v_quotInit_3655_; lean_object* v_diagnostics_3656_; lean_object* v_importedExtraConsts_3657_; lean_object* v_extensions_3658_; lean_object* v_irBaseExts_3659_; lean_object* v_extGens_3660_; lean_object* v_trackedGen_3661_; lean_object* v___x_3663_; uint8_t v_isShared_3664_; uint8_t v_isSharedCheck_3726_; 
v_constants_3654_ = lean_ctor_get(v_private_3631_, 0);
v_quotInit_3655_ = lean_ctor_get_uint8(v_private_3631_, sizeof(void*)*8);
v_diagnostics_3656_ = lean_ctor_get(v_private_3631_, 1);
v_importedExtraConsts_3657_ = lean_ctor_get(v_private_3631_, 2);
v_extensions_3658_ = lean_ctor_get(v_private_3631_, 3);
v_irBaseExts_3659_ = lean_ctor_get(v_private_3631_, 4);
v_extGens_3660_ = lean_ctor_get(v_private_3631_, 5);
v_trackedGen_3661_ = lean_ctor_get(v_private_3631_, 6);
v_isSharedCheck_3726_ = !lean_is_exclusive(v_private_3631_);
if (v_isSharedCheck_3726_ == 0)
{
lean_object* v_unused_3727_; 
v_unused_3727_ = lean_ctor_get(v_private_3631_, 7);
lean_dec(v_unused_3727_);
v___x_3663_ = v_private_3631_;
v_isShared_3664_ = v_isSharedCheck_3726_;
goto v_resetjp_3662_;
}
else
{
lean_inc(v_trackedGen_3661_);
lean_inc(v_extGens_3660_);
lean_inc(v_irBaseExts_3659_);
lean_inc(v_extensions_3658_);
lean_inc(v_importedExtraConsts_3657_);
lean_inc(v_diagnostics_3656_);
lean_inc(v_constants_3654_);
lean_dec(v_private_3631_);
v___x_3663_ = lean_box(0);
v_isShared_3664_ = v_isSharedCheck_3726_;
goto v_resetjp_3662_;
}
v_resetjp_3662_:
{
uint32_t v_trustLevel_3665_; lean_object* v_mainModule_3666_; uint8_t v_isModule_3667_; lean_object* v_regions_3668_; lean_object* v_modules_3669_; lean_object* v_moduleNames_3670_; lean_object* v_moduleName2Idx_3671_; lean_object* v_importAllModules_3672_; lean_object* v_moduleData_3673_; lean_object* v___x_3675_; uint8_t v_isShared_3676_; uint8_t v_isSharedCheck_3724_; 
v_trustLevel_3665_ = lean_ctor_get_uint32(v_header_3632_, sizeof(void*)*8);
v_mainModule_3666_ = lean_ctor_get(v_header_3632_, 0);
v_isModule_3667_ = lean_ctor_get_uint8(v_header_3632_, sizeof(void*)*8 + 4);
v_regions_3668_ = lean_ctor_get(v_header_3632_, 2);
v_modules_3669_ = lean_ctor_get(v_header_3632_, 3);
v_moduleNames_3670_ = lean_ctor_get(v_header_3632_, 4);
v_moduleName2Idx_3671_ = lean_ctor_get(v_header_3632_, 5);
v_importAllModules_3672_ = lean_ctor_get(v_header_3632_, 6);
v_moduleData_3673_ = lean_ctor_get(v_header_3632_, 7);
v_isSharedCheck_3724_ = !lean_is_exclusive(v_header_3632_);
if (v_isSharedCheck_3724_ == 0)
{
lean_object* v_unused_3725_; 
v_unused_3725_ = lean_ctor_get(v_header_3632_, 1);
lean_dec(v_unused_3725_);
v___x_3675_ = v_header_3632_;
v_isShared_3676_ = v_isSharedCheck_3724_;
goto v_resetjp_3674_;
}
else
{
lean_inc(v_moduleData_3673_);
lean_inc(v_importAllModules_3672_);
lean_inc(v_moduleName2Idx_3671_);
lean_inc(v_moduleNames_3670_);
lean_inc(v_modules_3669_);
lean_inc(v_regions_3668_);
lean_inc(v_mainModule_3666_);
lean_dec(v_header_3632_);
v___x_3675_ = lean_box(0);
v_isShared_3676_ = v_isSharedCheck_3724_;
goto v_resetjp_3674_;
}
v_resetjp_3674_:
{
lean_object* v___x_3677_; lean_object* v_imports_3678_; lean_object* v___x_3680_; 
v___x_3677_ = lean_array_fget(v_moduleData_3625_, v___y_3621_);
lean_dec_ref(v_moduleData_3625_);
v_imports_3678_ = lean_ctor_get(v___x_3677_, 0);
lean_inc_ref(v_imports_3678_);
lean_dec(v___x_3677_);
if (v_isShared_3676_ == 0)
{
lean_ctor_set(v___x_3675_, 1, v_imports_3678_);
v___x_3680_ = v___x_3675_;
goto v_reusejp_3679_;
}
else
{
lean_object* v_reuseFailAlloc_3723_; 
v_reuseFailAlloc_3723_ = lean_alloc_ctor(0, 8, 5);
lean_ctor_set(v_reuseFailAlloc_3723_, 0, v_mainModule_3666_);
lean_ctor_set(v_reuseFailAlloc_3723_, 1, v_imports_3678_);
lean_ctor_set(v_reuseFailAlloc_3723_, 2, v_regions_3668_);
lean_ctor_set(v_reuseFailAlloc_3723_, 3, v_modules_3669_);
lean_ctor_set(v_reuseFailAlloc_3723_, 4, v_moduleNames_3670_);
lean_ctor_set(v_reuseFailAlloc_3723_, 5, v_moduleName2Idx_3671_);
lean_ctor_set(v_reuseFailAlloc_3723_, 6, v_importAllModules_3672_);
lean_ctor_set(v_reuseFailAlloc_3723_, 7, v_moduleData_3673_);
lean_ctor_set_uint32(v_reuseFailAlloc_3723_, sizeof(void*)*8, v_trustLevel_3665_);
lean_ctor_set_uint8(v_reuseFailAlloc_3723_, sizeof(void*)*8 + 4, v_isModule_3667_);
v___x_3680_ = v_reuseFailAlloc_3723_;
goto v_reusejp_3679_;
}
v_reusejp_3679_:
{
lean_object* v___x_3682_; 
if (v_isShared_3664_ == 0)
{
lean_ctor_set(v___x_3663_, 7, v___x_3680_);
v___x_3682_ = v___x_3663_;
goto v_reusejp_3681_;
}
else
{
lean_object* v_reuseFailAlloc_3722_; 
v_reuseFailAlloc_3722_ = lean_alloc_ctor(0, 8, 1);
lean_ctor_set(v_reuseFailAlloc_3722_, 0, v_constants_3654_);
lean_ctor_set(v_reuseFailAlloc_3722_, 1, v_diagnostics_3656_);
lean_ctor_set(v_reuseFailAlloc_3722_, 2, v_importedExtraConsts_3657_);
lean_ctor_set(v_reuseFailAlloc_3722_, 3, v_extensions_3658_);
lean_ctor_set(v_reuseFailAlloc_3722_, 4, v_irBaseExts_3659_);
lean_ctor_set(v_reuseFailAlloc_3722_, 5, v_extGens_3660_);
lean_ctor_set(v_reuseFailAlloc_3722_, 6, v_trackedGen_3661_);
lean_ctor_set(v_reuseFailAlloc_3722_, 7, v___x_3680_);
lean_ctor_set_uint8(v_reuseFailAlloc_3722_, sizeof(void*)*8, v_quotInit_3655_);
v___x_3682_ = v_reuseFailAlloc_3722_;
goto v_reusejp_3681_;
}
v_reusejp_3681_:
{
lean_object* v___x_3684_; 
if (v_isShared_3653_ == 0)
{
lean_ctor_set(v___x_3652_, 0, v___x_3682_);
v___x_3684_ = v___x_3652_;
goto v_reusejp_3683_;
}
else
{
lean_object* v_reuseFailAlloc_3721_; 
v_reuseFailAlloc_3721_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3721_, 0, v___x_3682_);
lean_ctor_set(v_reuseFailAlloc_3721_, 1, v_public_3650_);
v___x_3684_ = v_reuseFailAlloc_3721_;
goto v_reusejp_3683_;
}
v_reusejp_3683_:
{
lean_object* v___x_3686_; 
if (v_isShared_3649_ == 0)
{
lean_ctor_set(v___x_3648_, 0, v___x_3684_);
v___x_3686_ = v___x_3648_;
goto v_reusejp_3685_;
}
else
{
lean_object* v_reuseFailAlloc_3720_; 
v_reuseFailAlloc_3720_ = lean_alloc_ctor(0, 13, 2);
lean_ctor_set(v_reuseFailAlloc_3720_, 0, v___x_3684_);
lean_ctor_set(v_reuseFailAlloc_3720_, 1, v_serverBaseExts_3633_);
lean_ctor_set(v_reuseFailAlloc_3720_, 2, v_checked_3634_);
lean_ctor_set(v_reuseFailAlloc_3720_, 3, v_asyncConstsMap_3635_);
lean_ctor_set(v_reuseFailAlloc_3720_, 4, v_asyncCtx_x3f_3636_);
lean_ctor_set(v_reuseFailAlloc_3720_, 5, v_importRealizationCtx_x3f_3637_);
lean_ctor_set(v_reuseFailAlloc_3720_, 6, v_localRealizationCtxMap_3638_);
lean_ctor_set(v_reuseFailAlloc_3720_, 7, v_allRealizations_3639_);
lean_ctor_set(v_reuseFailAlloc_3720_, 8, v_synthCacheRaw_x3f_3642_);
lean_ctor_set(v_reuseFailAlloc_3720_, 9, v_declChangeLog_3643_);
lean_ctor_set(v_reuseFailAlloc_3720_, 10, v_recordingConstGen_3644_);
lean_ctor_set(v_reuseFailAlloc_3720_, 11, v_constAddedGens_3645_);
lean_ctor_set(v_reuseFailAlloc_3720_, 12, v_constGen_3646_);
lean_ctor_set_uint8(v_reuseFailAlloc_3720_, sizeof(void*)*13, v_isExporting_3640_);
lean_ctor_set_uint8(v_reuseFailAlloc_3720_, sizeof(void*)*13 + 1, v_isRecordingDeps_3641_);
v___x_3686_ = v_reuseFailAlloc_3720_;
goto v_reusejp_3685_;
}
v_reusejp_3685_:
{
lean_object* v___x_3687_; lean_object* v___x_3688_; lean_object* v___x_3689_; lean_object* v___x_3690_; lean_object* v___x_3691_; lean_object* v___x_3692_; lean_object* v___x_3693_; lean_object* v___x_3694_; uint16_t v___x_3695_; uint8_t v___x_3696_; lean_object* v___x_3697_; lean_object* v___x_3698_; lean_object* v___x_3699_; lean_object* v___x_3700_; lean_object* v___x_3701_; lean_object* v___x_3702_; lean_object* v___x_3703_; lean_object* v___x_3704_; lean_object* v___x_3705_; lean_object* v___x_3706_; lean_object* v___x_3707_; lean_object* v___x_3708_; lean_object* v___x_3709_; lean_object* v___x_3710_; lean_object* v___x_3711_; lean_object* v___x_3712_; lean_object* v___x_3713_; lean_object* v_env_3714_; uint8_t v___x_3715_; uint16_t v___x_3716_; uint16_t v___x_3717_; uint16_t v___x_3718_; uint8_t v___x_3719_; 
v___x_3687_ = l_Lean_Compiler_LCNF_postponedCompileDeclsExt;
v___x_3688_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_3252_, v___x_3687_, v___x_3686_, v___y_3621_, v___x_3618_);
lean_dec(v___y_3621_);
v___x_3689_ = l_Lean_instInhabitedFileMap_default;
v___x_3690_ = lean_unsigned_to_nat(1000u);
v___x_3691_ = l_Lean_Core_getMaxHeartbeats(v___x_3277_);
v___x_3692_ = l_Lean_firstFrontendMacroScope;
v___x_3693_ = lean_box(0);
v___x_3694_ = lean_box(0);
v___x_3695_ = l_Lean_OptionFlags_ofOptions(v___x_3277_);
v___x_3696_ = 0;
v___x_3697_ = lean_obj_once(&l_main___closed__20, &l_main___closed__20_once, _init_l_main___closed__20);
v___x_3698_ = ((lean_object*)(l_main___closed__23));
lean_inc_n(v___y_3622_, 3);
v___x_3699_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3699_, 0, v___y_3622_);
lean_ctor_set(v___x_3699_, 1, v___x_3615_);
lean_ctor_set(v___x_3699_, 2, v___x_3245_);
v___x_3700_ = lean_obj_once(&l_main___closed__24, &l_main___closed__24_once, _init_l_main___closed__24);
v___x_3701_ = lean_obj_once(&l_main___closed__26, &l_main___closed__26_once, _init_l_main___closed__26);
v___x_3702_ = ((lean_object*)(l_main___closed__27));
v___x_3703_ = l_Lean_Options_empty;
v___x_3704_ = lean_obj_once(&l_main___closed__28, &l_main___closed__28_once, _init_l_main___closed__28);
v___x_3705_ = lean_obj_once(&l_main___closed__29, &l_main___closed__29_once, _init_l_main___closed__29);
v___x_3706_ = lean_obj_once(&l_main___closed__30, &l_main___closed__30_once, _init_l_main___closed__30);
lean_inc_ref(v___x_3699_);
v___x_3707_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_3707_, 0, v___x_3686_);
lean_ctor_set(v___x_3707_, 1, v___x_3697_);
lean_ctor_set(v___x_3707_, 2, v___x_3698_);
lean_ctor_set(v___x_3707_, 3, v___x_3699_);
lean_ctor_set(v___x_3707_, 4, v___x_3700_);
lean_ctor_set(v___x_3707_, 5, v___x_3701_);
lean_ctor_set(v___x_3707_, 6, v___x_3704_);
lean_ctor_set(v___x_3707_, 7, v___x_3705_);
lean_ctor_set(v___x_3707_, 8, v___x_3706_);
lean_ctor_set(v___x_3707_, 9, v___x_3702_);
v___x_3708_ = lean_st_mk_ref(v___x_3707_);
v___x_3709_ = l_Lean_inheritedTraceOptions;
v___x_3710_ = lean_st_ref_get(v___x_3709_);
lean_inc(v___x_3710_);
lean_inc(v___x_3691_);
lean_inc_ref(v___x_3277_);
lean_inc(v_head_3235_);
v___x_3711_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_3711_, 0, v_head_3235_);
lean_ctor_set(v___x_3711_, 1, v___x_3689_);
lean_ctor_set(v___x_3711_, 2, v___x_3277_);
lean_ctor_set(v___x_3711_, 3, v___x_3690_);
lean_ctor_set(v___x_3711_, 4, v___y_3622_);
lean_ctor_set(v___x_3711_, 5, v___x_3245_);
lean_ctor_set(v___x_3711_, 6, v___x_3276_);
lean_ctor_set(v___x_3711_, 7, v___x_3691_);
lean_ctor_set(v___x_3711_, 8, v___y_3622_);
lean_ctor_set(v___x_3711_, 9, v___x_3692_);
lean_ctor_set(v___x_3711_, 10, v___x_3693_);
lean_ctor_set(v___x_3711_, 11, v___x_3710_);
v___x_3712_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_3712_, 0, v___x_3711_);
lean_ctor_set(v___x_3712_, 1, v___x_3276_);
lean_ctor_set(v___x_3712_, 2, v___x_3694_);
lean_ctor_set_uint16(v___x_3712_, sizeof(void*)*3, v___x_3695_);
lean_ctor_set_uint8(v___x_3712_, sizeof(void*)*3 + 2, v___x_3260_);
lean_ctor_set_uint8(v___x_3712_, sizeof(void*)*3 + 3, v___x_3696_);
lean_ctor_set_uint8(v___x_3712_, sizeof(void*)*3 + 4, v___x_3260_);
v___x_3713_ = lean_st_ref_get(v___x_3708_);
v_env_3714_ = lean_ctor_get(v___x_3713_, 0);
lean_inc_ref(v_env_3714_);
lean_dec(v___x_3713_);
v___x_3715_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_3714_);
lean_dec_ref(v_env_3714_);
v___x_3716_ = 512;
v___x_3717_ = lean_uint16_land(v___x_3695_, v___x_3716_);
v___x_3718_ = 0;
v___x_3719_ = lean_uint16_dec_eq(v___x_3717_, v___x_3718_);
if (v___x_3719_ == 0)
{
if (v___x_3715_ == 0)
{
lean_dec(v___x_3710_);
lean_dec(v___x_3691_);
v___y_3549_ = v___x_3627_;
v___y_3550_ = v___y_3620_;
v___y_3551_ = v___x_3694_;
v___y_3552_ = v___x_3692_;
v___y_3553_ = v___x_3703_;
v___y_3554_ = v___x_3696_;
v___y_3555_ = v___x_3245_;
v___y_3556_ = v___x_3693_;
v___y_3557_ = v___x_3701_;
v___y_3558_ = v___x_3689_;
v___y_3559_ = v___y_3622_;
v___y_3560_ = v___x_3627_;
v___y_3561_ = v___x_3688_;
v___y_3562_ = v___x_3695_;
v___y_3563_ = v___x_3687_;
v___y_3564_ = v___x_3697_;
v___y_3565_ = v___x_3698_;
v___y_3566_ = v___x_3699_;
v___y_3567_ = v___x_3701_;
v___y_3568_ = v___x_3712_;
v___y_3569_ = v___x_3703_;
v___y_3570_ = v___x_3700_;
v___y_3571_ = v___x_3702_;
v___y_3572_ = v___x_3708_;
v___y_3573_ = v___x_3706_;
v___y_3574_ = v___x_3705_;
v___y_3575_ = v___x_3704_;
goto v___jp_3548_;
}
else
{
lean_dec_ref_known(v___x_3712_, 3);
lean_inc(v_head_3235_);
lean_inc(v___x_3708_);
lean_inc_n(v___y_3622_, 2);
v___y_3486_ = v___x_3627_;
v___y_3487_ = v___x_3694_;
v___y_3488_ = v___y_3620_;
v___y_3489_ = v___x_3692_;
v___y_3490_ = v___x_3696_;
v___y_3491_ = v___x_3703_;
v___y_3492_ = v___x_3245_;
v___y_3493_ = v___x_3693_;
v___y_3494_ = v___x_3701_;
v___y_3495_ = v___x_3689_;
v___y_3496_ = v___y_3622_;
v___y_3497_ = v___x_3688_;
v___y_3498_ = v___x_3695_;
v___y_3499_ = v___x_3687_;
v___y_3500_ = v___x_3697_;
v___y_3501_ = v___x_3698_;
v___y_3502_ = v___x_3699_;
v___y_3503_ = v___x_3701_;
v___y_3504_ = v___x_3702_;
v___y_3505_ = v___x_3700_;
v___y_3506_ = v___x_3703_;
v___y_3507_ = v___x_3708_;
v___y_3508_ = v___x_3706_;
v___y_3509_ = v___x_3705_;
v___y_3510_ = v___x_3704_;
v_fileName_3511_ = v_head_3235_;
v_fileMap_3512_ = v___x_3689_;
v_currNamespace_3513_ = v___y_3622_;
v_openDecls_3514_ = v___x_3245_;
v_initHeartbeats_3515_ = v___x_3276_;
v_maxHeartbeats_3516_ = v___x_3691_;
v_quotContext_3517_ = v___y_3622_;
v_currMacroScope_3518_ = v___x_3692_;
v_cancelTk_x3f_3519_ = v___x_3693_;
v_inheritedTraceOptions_3520_ = v___x_3710_;
v_currRecDepth_3521_ = v___x_3276_;
v_ref_3522_ = v___x_3694_;
v_suppressElabErrors_3523_ = v___x_3260_;
v_checkDeprecated_3524_ = v___x_3696_;
v_isRecordingDeps_3525_ = v___x_3260_;
v___y_3526_ = v___x_3708_;
goto v___jp_3485_;
}
}
else
{
if (v___x_3715_ == 0)
{
lean_dec_ref_known(v___x_3712_, 3);
lean_inc(v_head_3235_);
lean_inc(v___x_3708_);
lean_inc_n(v___y_3622_, 2);
v___y_3486_ = v___x_3627_;
v___y_3487_ = v___x_3694_;
v___y_3488_ = v___y_3620_;
v___y_3489_ = v___x_3692_;
v___y_3490_ = v___x_3696_;
v___y_3491_ = v___x_3703_;
v___y_3492_ = v___x_3245_;
v___y_3493_ = v___x_3693_;
v___y_3494_ = v___x_3701_;
v___y_3495_ = v___x_3689_;
v___y_3496_ = v___y_3622_;
v___y_3497_ = v___x_3688_;
v___y_3498_ = v___x_3695_;
v___y_3499_ = v___x_3687_;
v___y_3500_ = v___x_3697_;
v___y_3501_ = v___x_3698_;
v___y_3502_ = v___x_3699_;
v___y_3503_ = v___x_3701_;
v___y_3504_ = v___x_3702_;
v___y_3505_ = v___x_3700_;
v___y_3506_ = v___x_3703_;
v___y_3507_ = v___x_3708_;
v___y_3508_ = v___x_3706_;
v___y_3509_ = v___x_3705_;
v___y_3510_ = v___x_3704_;
v_fileName_3511_ = v_head_3235_;
v_fileMap_3512_ = v___x_3689_;
v_currNamespace_3513_ = v___y_3622_;
v_openDecls_3514_ = v___x_3245_;
v_initHeartbeats_3515_ = v___x_3276_;
v_maxHeartbeats_3516_ = v___x_3691_;
v_quotContext_3517_ = v___y_3622_;
v_currMacroScope_3518_ = v___x_3692_;
v_cancelTk_x3f_3519_ = v___x_3693_;
v_inheritedTraceOptions_3520_ = v___x_3710_;
v_currRecDepth_3521_ = v___x_3276_;
v_ref_3522_ = v___x_3694_;
v_suppressElabErrors_3523_ = v___x_3260_;
v_checkDeprecated_3524_ = v___x_3696_;
v_isRecordingDeps_3525_ = v___x_3260_;
v___y_3526_ = v___x_3708_;
goto v___jp_3485_;
}
else
{
lean_dec(v___x_3710_);
lean_dec(v___x_3691_);
v___y_3549_ = v___x_3627_;
v___y_3550_ = v___y_3620_;
v___y_3551_ = v___x_3694_;
v___y_3552_ = v___x_3692_;
v___y_3553_ = v___x_3703_;
v___y_3554_ = v___x_3696_;
v___y_3555_ = v___x_3245_;
v___y_3556_ = v___x_3693_;
v___y_3557_ = v___x_3701_;
v___y_3558_ = v___x_3689_;
v___y_3559_ = v___y_3622_;
v___y_3560_ = v___x_3260_;
v___y_3561_ = v___x_3688_;
v___y_3562_ = v___x_3695_;
v___y_3563_ = v___x_3687_;
v___y_3564_ = v___x_3697_;
v___y_3565_ = v___x_3698_;
v___y_3566_ = v___x_3699_;
v___y_3567_ = v___x_3701_;
v___y_3568_ = v___x_3712_;
v___y_3569_ = v___x_3703_;
v___y_3570_ = v___x_3700_;
v___y_3571_ = v___x_3702_;
v___y_3572_ = v___x_3708_;
v___y_3573_ = v___x_3706_;
v___y_3574_ = v___x_3705_;
v___y_3575_ = v___x_3704_;
goto v___jp_3548_;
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
v___jp_3732_:
{
lean_object* v___x_3742_; 
if (v_isShared_3234_ == 0)
{
lean_ctor_set_tag(v___x_3233_, 0);
lean_ctor_set(v___x_3233_, 1, v___y_3740_);
lean_ctor_set(v___x_3233_, 0, v___y_3736_);
v___x_3742_ = v___x_3233_;
goto v_reusejp_3741_;
}
else
{
lean_object* v_reuseFailAlloc_3748_; 
v_reuseFailAlloc_3748_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3748_, 0, v___y_3736_);
lean_ctor_set(v_reuseFailAlloc_3748_, 1, v___y_3740_);
v___x_3742_ = v_reuseFailAlloc_3748_;
goto v_reusejp_3741_;
}
v_reusejp_3741_:
{
lean_object* v___f_3743_; lean_object* v___x_3744_; 
v___f_3743_ = lean_alloc_closure((void*)(l_main___lam__3___boxed), 2, 1);
lean_closure_set(v___f_3743_, 0, v___x_3742_);
v___x_3744_ = lean_box(0);
if (v___y_3739_ == 0)
{
lean_object* v___x_3745_; 
lean_inc(v___y_3735_);
lean_inc_ref(v___y_3737_);
v___x_3745_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore___redArg(v___y_3737_, v___y_3738_, v___f_3743_, v___x_3744_, v___y_3735_, v___x_3273_);
v___y_3620_ = v___y_3733_;
v___y_3621_ = v___y_3734_;
v___y_3622_ = v___y_3735_;
v___y_3623_ = v___x_3745_;
goto v___jp_3619_;
}
else
{
lean_object* v___x_3746_; lean_object* v___x_3747_; 
lean_inc_ref_n(v___y_3737_, 2);
v___x_3746_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite___redArg(v___y_3737_, v___y_3738_);
lean_dec_ref(v___y_3738_);
lean_inc(v___y_3735_);
v___x_3747_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore___redArg(v___y_3737_, v___x_3746_, v___f_3743_, v___x_3744_, v___y_3735_, v___x_3273_);
v___y_3620_ = v___y_3733_;
v___y_3621_ = v___y_3734_;
v___y_3622_ = v___y_3735_;
v___y_3623_ = v___x_3747_;
goto v___jp_3619_;
}
}
}
v___jp_3749_:
{
lean_object* v___x_3754_; lean_object* v_toEnvExtension_3755_; lean_object* v_asyncMode_3756_; uint8_t v_logWrites_3757_; lean_object* v___x_3758_; lean_object* v_importedEntries_3759_; lean_object* v_state_3760_; lean_object* v___x_3761_; lean_object* v___x_3762_; uint8_t v___x_3763_; 
v___x_3754_ = l_Lean_IR_declMapExt;
v_toEnvExtension_3755_ = lean_ctor_get(v___x_3754_, 0);
v_asyncMode_3756_ = lean_ctor_get(v_toEnvExtension_3755_, 2);
v_logWrites_3757_ = lean_ctor_get_uint8(v_toEnvExtension_3755_, sizeof(void*)*6);
lean_inc(v___y_3752_);
lean_inc_ref(v___y_3753_);
v___x_3758_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_3249_, v_toEnvExtension_3755_, v___y_3753_, v_asyncMode_3756_, v___y_3752_, v___x_3260_);
v_importedEntries_3759_ = lean_ctor_get(v___x_3758_, 0);
lean_inc_ref(v_importedEntries_3759_);
v_state_3760_ = lean_ctor_get(v___x_3758_, 1);
lean_inc(v_state_3760_);
lean_dec(v___x_3758_);
v___x_3761_ = lean_array_get_borrowed(v___x_3250_, v_importedEntries_3759_, v___y_3751_);
v___x_3762_ = lean_array_get_size(v___x_3761_);
v___x_3763_ = lean_nat_dec_lt(v___x_3276_, v___x_3762_);
if (v___x_3763_ == 0)
{
v___y_3733_ = v___y_3750_;
v___y_3734_ = v___y_3751_;
v___y_3735_ = v___y_3752_;
v___y_3736_ = v_importedEntries_3759_;
v___y_3737_ = v_toEnvExtension_3755_;
v___y_3738_ = v___y_3753_;
v___y_3739_ = v_logWrites_3757_;
v___y_3740_ = v_state_3760_;
goto v___jp_3732_;
}
else
{
size_t v___x_3764_; size_t v___x_3765_; lean_object* v___x_3766_; 
v___x_3764_ = ((size_t)0ULL);
v___x_3765_ = lean_usize_of_nat(v___x_3762_);
lean_inc_ref(v___y_3753_);
v___x_3766_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__18(v___y_3753_, v___x_3761_, v___x_3764_, v___x_3765_, v_state_3760_);
v___y_3733_ = v___y_3750_;
v___y_3734_ = v___y_3751_;
v___y_3735_ = v___y_3752_;
v___y_3736_ = v_importedEntries_3759_;
v___y_3737_ = v_toEnvExtension_3755_;
v___y_3738_ = v___y_3753_;
v___y_3739_ = v_logWrites_3757_;
v___y_3740_ = v___x_3766_;
goto v___jp_3732_;
}
}
v___jp_3767_:
{
uint8_t v___x_3774_; 
v___x_3774_ = lean_nat_dec_lt(v___x_3276_, v___y_3772_);
if (v___x_3774_ == 0)
{
lean_dec(v___y_3772_);
lean_dec_ref(v___y_3769_);
v___y_3750_ = v___y_3768_;
v___y_3751_ = v___y_3770_;
v___y_3752_ = v___y_3771_;
v___y_3753_ = v___y_3773_;
goto v___jp_3749_;
}
else
{
size_t v___x_3775_; size_t v___x_3776_; lean_object* v___x_3777_; 
v___x_3775_ = ((size_t)0ULL);
v___x_3776_ = lean_usize_of_nat(v___y_3772_);
lean_dec(v___y_3772_);
v___x_3777_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__19(v___y_3769_, v___x_3775_, v___x_3776_, v___y_3773_);
lean_dec_ref(v___y_3769_);
v___y_3750_ = v___y_3768_;
v___y_3751_ = v___y_3770_;
v___y_3752_ = v___y_3771_;
v___y_3753_ = v___x_3777_;
goto v___jp_3749_;
}
}
v___jp_3778_:
{
lean_object* v___x_3784_; uint8_t v___x_3785_; 
v___x_3784_ = lean_array_get_size(v___y_3783_);
v___x_3785_ = lean_nat_dec_lt(v___x_3276_, v___x_3784_);
if (v___x_3785_ == 0)
{
v___y_3768_ = v___y_3779_;
v___y_3769_ = v___y_3783_;
v___y_3770_ = v___y_3780_;
v___y_3771_ = v___y_3781_;
v___y_3772_ = v___x_3784_;
v___y_3773_ = v___y_3782_;
goto v___jp_3767_;
}
else
{
size_t v___x_3786_; size_t v___x_3787_; lean_object* v___x_3788_; 
v___x_3786_ = ((size_t)0ULL);
v___x_3787_ = lean_usize_of_nat(v___x_3784_);
v___x_3788_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__20(v___y_3783_, v___x_3786_, v___x_3787_, v___y_3782_);
v___y_3768_ = v___y_3779_;
v___y_3769_ = v___y_3783_;
v___y_3770_ = v___y_3780_;
v___y_3771_ = v___y_3781_;
v___y_3772_ = v___x_3784_;
v___y_3773_ = v___x_3788_;
goto v___jp_3767_;
}
}
v___jp_3789_:
{
lean_object* v___x_3792_; lean_object* v_ext_3793_; lean_object* v___x_3794_; 
v___x_3792_ = l_Lean_Compiler_CSimp_ext;
v_ext_3793_ = lean_ctor_get(v___x_3792_, 1);
lean_inc_ref(v_ext_3793_);
lean_inc(v___y_3790_);
v___x_3794_ = l_main___elam__0___redArg(v___y_3790_, v___x_3260_, v___x_3244_, v_ext_3793_, v___y_3791_);
if (lean_obj_tag(v___x_3794_) == 0)
{
lean_object* v_a_3795_; lean_object* v___x_3796_; lean_object* v_ext_3797_; lean_object* v___x_3798_; 
v_a_3795_ = lean_ctor_get(v___x_3794_, 0);
lean_inc(v_a_3795_);
lean_dec_ref_known(v___x_3794_, 1);
v___x_3796_ = l_Lean_Meta_instanceExtension;
v_ext_3797_ = lean_ctor_get(v___x_3796_, 1);
lean_inc_ref(v_ext_3797_);
lean_inc(v___y_3790_);
v___x_3798_ = l_main___elam__0___redArg(v___y_3790_, v___x_3260_, v___x_3244_, v_ext_3797_, v_a_3795_);
if (lean_obj_tag(v___x_3798_) == 0)
{
lean_object* v_a_3799_; lean_object* v___x_3800_; lean_object* v___x_3801_; 
v_a_3799_ = lean_ctor_get(v___x_3798_, 0);
lean_inc(v_a_3799_);
lean_dec_ref_known(v___x_3798_, 1);
v___x_3800_ = l_Lean_classExtension;
lean_inc(v___y_3790_);
v___x_3801_ = l_main___elam__0___redArg(v___y_3790_, v___x_3260_, v___x_3246_, v___x_3800_, v_a_3799_);
if (lean_obj_tag(v___x_3801_) == 0)
{
lean_object* v_a_3802_; lean_object* v___x_3803_; lean_object* v___x_3804_; 
v_a_3802_ = lean_ctor_get(v___x_3801_, 0);
lean_inc(v_a_3802_);
lean_dec_ref_known(v___x_3801_, 1);
v___x_3803_ = l_Lean_Meta_Match_Extension_extension;
lean_inc(v___y_3790_);
v___x_3804_ = l_main___elam__0___redArg(v___y_3790_, v___x_3260_, v___x_3247_, v___x_3803_, v_a_3802_);
if (lean_obj_tag(v___x_3804_) == 0)
{
lean_object* v_a_3805_; lean_object* v___x_3807_; uint8_t v_isShared_3808_; uint8_t v_isSharedCheck_3828_; 
v_a_3805_ = lean_ctor_get(v___x_3804_, 0);
v_isSharedCheck_3828_ = !lean_is_exclusive(v___x_3804_);
if (v_isSharedCheck_3828_ == 0)
{
v___x_3807_ = v___x_3804_;
v_isShared_3808_ = v_isSharedCheck_3828_;
goto v_resetjp_3806_;
}
else
{
lean_inc(v_a_3805_);
lean_dec(v___x_3804_);
v___x_3807_ = lean_box(0);
v_isShared_3808_ = v_isSharedCheck_3828_;
goto v_resetjp_3806_;
}
v_resetjp_3806_:
{
lean_object* v___x_3809_; 
v___x_3809_ = l_Lean_Environment_getModuleIdx_x3f(v_a_3805_, v_name_3255_);
if (lean_obj_tag(v___x_3809_) == 1)
{
lean_object* v_val_3810_; lean_object* v___x_3811_; lean_object* v___x_3812_; lean_object* v___x_3813_; lean_object* v___x_3814_; uint8_t v___x_3815_; 
lean_del_object(v___x_3807_);
v_val_3810_ = lean_ctor_get(v___x_3809_, 0);
lean_inc(v_val_3810_);
lean_dec_ref_known(v___x_3809_, 1);
v___x_3811_ = l_Lean_Compiler_LCNF_impureSigExt;
v___x_3812_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_3248_, v___x_3811_, v_a_3805_, v_val_3810_, v___x_3618_);
v___x_3813_ = lean_array_get_size(v___x_3812_);
v___x_3814_ = ((lean_object*)(l_main___closed__31));
v___x_3815_ = lean_nat_dec_lt(v___x_3276_, v___x_3813_);
if (v___x_3815_ == 0)
{
lean_dec_ref(v___x_3812_);
lean_inc(v___y_3790_);
v___y_3779_ = v___y_3790_;
v___y_3780_ = v_val_3810_;
v___y_3781_ = v___y_3790_;
v___y_3782_ = v_a_3805_;
v___y_3783_ = v___x_3814_;
goto v___jp_3778_;
}
else
{
size_t v___x_3816_; size_t v___x_3817_; lean_object* v___x_3818_; 
v___x_3816_ = ((size_t)0ULL);
v___x_3817_ = lean_usize_of_nat(v___x_3813_);
lean_inc(v_a_3805_);
v___x_3818_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__21(v_a_3805_, v___x_3812_, v___x_3816_, v___x_3817_, v___x_3814_);
lean_dec_ref(v___x_3812_);
lean_inc(v___y_3790_);
v___y_3779_ = v___y_3790_;
v___y_3780_ = v_val_3810_;
v___y_3781_ = v___y_3790_;
v___y_3782_ = v_a_3805_;
v___y_3783_ = v___x_3818_;
goto v___jp_3778_;
}
}
else
{
lean_object* v___x_3819_; lean_object* v___x_3820_; lean_object* v___x_3821_; lean_object* v___x_3822_; lean_object* v___x_3823_; lean_object* v___x_3824_; lean_object* v___x_3826_; 
lean_dec(v___x_3809_);
lean_dec(v_a_3805_);
lean_dec(v___y_3790_);
lean_dec_ref(v___x_3277_);
lean_del_object(v___x_3270_);
lean_dec(v_fst_3267_);
lean_dec(v_head_3239_);
lean_del_object(v___x_3237_);
lean_dec(v_head_3235_);
lean_del_object(v___x_3233_);
v___x_3819_ = ((lean_object*)(l_main___closed__32));
v___x_3820_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_3255_, v___x_3273_);
v___x_3821_ = lean_string_append(v___x_3819_, v___x_3820_);
lean_dec_ref(v___x_3820_);
v___x_3822_ = ((lean_object*)(l_main___closed__33));
v___x_3823_ = lean_string_append(v___x_3821_, v___x_3822_);
v___x_3824_ = lean_mk_io_user_error(v___x_3823_);
if (v_isShared_3808_ == 0)
{
lean_ctor_set_tag(v___x_3807_, 1);
lean_ctor_set(v___x_3807_, 0, v___x_3824_);
v___x_3826_ = v___x_3807_;
goto v_reusejp_3825_;
}
else
{
lean_object* v_reuseFailAlloc_3827_; 
v_reuseFailAlloc_3827_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3827_, 0, v___x_3824_);
v___x_3826_ = v_reuseFailAlloc_3827_;
goto v_reusejp_3825_;
}
v_reusejp_3825_:
{
return v___x_3826_;
}
}
}
}
else
{
lean_object* v_a_3829_; lean_object* v___x_3831_; uint8_t v_isShared_3832_; uint8_t v_isSharedCheck_3836_; 
lean_dec(v___y_3790_);
lean_dec_ref(v___x_3277_);
lean_del_object(v___x_3270_);
lean_dec(v_fst_3267_);
lean_dec(v_name_3255_);
lean_dec(v_head_3239_);
lean_del_object(v___x_3237_);
lean_dec(v_head_3235_);
lean_del_object(v___x_3233_);
v_a_3829_ = lean_ctor_get(v___x_3804_, 0);
v_isSharedCheck_3836_ = !lean_is_exclusive(v___x_3804_);
if (v_isSharedCheck_3836_ == 0)
{
v___x_3831_ = v___x_3804_;
v_isShared_3832_ = v_isSharedCheck_3836_;
goto v_resetjp_3830_;
}
else
{
lean_inc(v_a_3829_);
lean_dec(v___x_3804_);
v___x_3831_ = lean_box(0);
v_isShared_3832_ = v_isSharedCheck_3836_;
goto v_resetjp_3830_;
}
v_resetjp_3830_:
{
lean_object* v___x_3834_; 
if (v_isShared_3832_ == 0)
{
v___x_3834_ = v___x_3831_;
goto v_reusejp_3833_;
}
else
{
lean_object* v_reuseFailAlloc_3835_; 
v_reuseFailAlloc_3835_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3835_, 0, v_a_3829_);
v___x_3834_ = v_reuseFailAlloc_3835_;
goto v_reusejp_3833_;
}
v_reusejp_3833_:
{
return v___x_3834_;
}
}
}
}
else
{
lean_object* v_a_3837_; lean_object* v___x_3839_; uint8_t v_isShared_3840_; uint8_t v_isSharedCheck_3844_; 
lean_dec(v___y_3790_);
lean_dec_ref(v___x_3277_);
lean_del_object(v___x_3270_);
lean_dec(v_fst_3267_);
lean_dec(v_name_3255_);
lean_dec(v_head_3239_);
lean_del_object(v___x_3237_);
lean_dec(v_head_3235_);
lean_del_object(v___x_3233_);
v_a_3837_ = lean_ctor_get(v___x_3801_, 0);
v_isSharedCheck_3844_ = !lean_is_exclusive(v___x_3801_);
if (v_isSharedCheck_3844_ == 0)
{
v___x_3839_ = v___x_3801_;
v_isShared_3840_ = v_isSharedCheck_3844_;
goto v_resetjp_3838_;
}
else
{
lean_inc(v_a_3837_);
lean_dec(v___x_3801_);
v___x_3839_ = lean_box(0);
v_isShared_3840_ = v_isSharedCheck_3844_;
goto v_resetjp_3838_;
}
v_resetjp_3838_:
{
lean_object* v___x_3842_; 
if (v_isShared_3840_ == 0)
{
v___x_3842_ = v___x_3839_;
goto v_reusejp_3841_;
}
else
{
lean_object* v_reuseFailAlloc_3843_; 
v_reuseFailAlloc_3843_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3843_, 0, v_a_3837_);
v___x_3842_ = v_reuseFailAlloc_3843_;
goto v_reusejp_3841_;
}
v_reusejp_3841_:
{
return v___x_3842_;
}
}
}
}
else
{
lean_object* v_a_3845_; lean_object* v___x_3847_; uint8_t v_isShared_3848_; uint8_t v_isSharedCheck_3852_; 
lean_dec(v___y_3790_);
lean_dec_ref(v___x_3277_);
lean_del_object(v___x_3270_);
lean_dec(v_fst_3267_);
lean_dec(v_name_3255_);
lean_dec(v_head_3239_);
lean_del_object(v___x_3237_);
lean_dec(v_head_3235_);
lean_del_object(v___x_3233_);
v_a_3845_ = lean_ctor_get(v___x_3798_, 0);
v_isSharedCheck_3852_ = !lean_is_exclusive(v___x_3798_);
if (v_isSharedCheck_3852_ == 0)
{
v___x_3847_ = v___x_3798_;
v_isShared_3848_ = v_isSharedCheck_3852_;
goto v_resetjp_3846_;
}
else
{
lean_inc(v_a_3845_);
lean_dec(v___x_3798_);
v___x_3847_ = lean_box(0);
v_isShared_3848_ = v_isSharedCheck_3852_;
goto v_resetjp_3846_;
}
v_resetjp_3846_:
{
lean_object* v___x_3850_; 
if (v_isShared_3848_ == 0)
{
v___x_3850_ = v___x_3847_;
goto v_reusejp_3849_;
}
else
{
lean_object* v_reuseFailAlloc_3851_; 
v_reuseFailAlloc_3851_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3851_, 0, v_a_3845_);
v___x_3850_ = v_reuseFailAlloc_3851_;
goto v_reusejp_3849_;
}
v_reusejp_3849_:
{
return v___x_3850_;
}
}
}
}
else
{
lean_object* v_a_3853_; lean_object* v___x_3855_; uint8_t v_isShared_3856_; uint8_t v_isSharedCheck_3860_; 
lean_dec(v___y_3790_);
lean_dec_ref(v___x_3277_);
lean_del_object(v___x_3270_);
lean_dec(v_fst_3267_);
lean_dec(v_name_3255_);
lean_dec(v_head_3239_);
lean_del_object(v___x_3237_);
lean_dec(v_head_3235_);
lean_del_object(v___x_3233_);
v_a_3853_ = lean_ctor_get(v___x_3794_, 0);
v_isSharedCheck_3860_ = !lean_is_exclusive(v___x_3794_);
if (v_isSharedCheck_3860_ == 0)
{
v___x_3855_ = v___x_3794_;
v_isShared_3856_ = v_isSharedCheck_3860_;
goto v_resetjp_3854_;
}
else
{
lean_inc(v_a_3853_);
lean_dec(v___x_3794_);
v___x_3855_ = lean_box(0);
v_isShared_3856_ = v_isSharedCheck_3860_;
goto v_resetjp_3854_;
}
v_resetjp_3854_:
{
lean_object* v___x_3858_; 
if (v_isShared_3856_ == 0)
{
v___x_3858_ = v___x_3855_;
goto v_reusejp_3857_;
}
else
{
lean_object* v_reuseFailAlloc_3859_; 
v_reuseFailAlloc_3859_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3859_, 0, v_a_3853_);
v___x_3858_ = v_reuseFailAlloc_3859_;
goto v_reusejp_3857_;
}
v_reusejp_3857_:
{
return v___x_3858_;
}
}
}
}
v___jp_3861_:
{
lean_object* v___x_3863_; lean_object* v___x_3864_; lean_object* v___x_3865_; lean_object* v___x_3866_; lean_object* v___x_3867_; lean_object* v___f_3868_; lean_object* v___x_3869_; lean_object* v___x_3870_; lean_object* v___x_3871_; 
v___x_3863_ = l_Lean_instInhabitedImportState_default;
v___x_3864_ = lean_box(v___x_3618_);
v___x_3865_ = lean_box(v___y_3862_);
v___x_3866_ = lean_box(v___x_3273_);
v___x_3867_ = lean_box(v___x_3260_);
lean_inc_ref(v___x_3277_);
lean_inc(v_name_3255_);
v___f_3868_ = lean_alloc_closure((void*)(l_main___lam__1___boxed), 10, 9);
lean_closure_set(v___f_3868_, 0, v___x_3863_);
lean_closure_set(v___f_3868_, 1, v___x_3617_);
lean_closure_set(v___f_3868_, 2, v___x_3864_);
lean_closure_set(v___f_3868_, 3, v_importArts_3257_);
lean_closure_set(v___f_3868_, 4, v___x_3865_);
lean_closure_set(v___f_3868_, 5, v___x_3866_);
lean_closure_set(v___f_3868_, 6, v___x_3867_);
lean_closure_set(v___f_3868_, 7, v_name_3255_);
lean_closure_set(v___f_3868_, 8, v___x_3277_);
v___x_3869_ = lean_alloc_closure((void*)(l_Lean_withImporting___boxed), 3, 2);
lean_closure_set(v___x_3869_, 0, lean_box(0));
lean_closure_set(v___x_3869_, 1, v___f_3868_);
v___x_3870_ = lean_box(0);
v___x_3871_ = l_Lean_profileitIOUnsafe___redArg(v___x_3613_, v___x_3277_, v___x_3869_, v___x_3870_);
if (lean_obj_tag(v___x_3871_) == 0)
{
lean_object* v_a_3872_; lean_object* v___x_3873_; lean_object* v_toEnvExtension_3874_; lean_object* v_asyncMode_3875_; uint8_t v_logWrites_3876_; lean_object* v___x_3877_; 
v_a_3872_ = lean_ctor_get(v___x_3871_, 0);
lean_inc(v_a_3872_);
lean_dec_ref_known(v___x_3871_, 1);
v___x_3873_ = l___private_Lean_Compiler_ModPkgExt_0__Lean_modPkgExt;
v_toEnvExtension_3874_ = lean_ctor_get(v___x_3873_, 0);
v_asyncMode_3875_ = lean_ctor_get(v_toEnvExtension_3874_, 2);
v_logWrites_3876_ = lean_ctor_get_uint8(v_toEnvExtension_3874_, sizeof(void*)*6);
lean_inc(v_name_3255_);
v___x_3877_ = l_Lean_Environment_setMainModule(v_a_3872_, v_name_3255_);
if (v_logWrites_3876_ == 0)
{
lean_object* v___x_3878_; 
lean_inc_ref(v_toEnvExtension_3874_);
v___x_3878_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore___redArg(v_toEnvExtension_3874_, v___x_3877_, v___f_3259_, v_asyncMode_3875_, v___x_3870_, v___x_3273_);
v___y_3790_ = v___x_3870_;
v___y_3791_ = v___x_3878_;
goto v___jp_3789_;
}
else
{
lean_object* v___x_3879_; lean_object* v___x_3880_; 
lean_inc_ref_n(v_toEnvExtension_3874_, 2);
v___x_3879_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite___redArg(v_toEnvExtension_3874_, v___x_3877_);
lean_dec_ref(v___x_3877_);
v___x_3880_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore___redArg(v_toEnvExtension_3874_, v___x_3879_, v___f_3259_, v_asyncMode_3875_, v___x_3870_, v___x_3273_);
v___y_3790_ = v___x_3870_;
v___y_3791_ = v___x_3880_;
goto v___jp_3789_;
}
}
else
{
lean_object* v_a_3881_; lean_object* v___x_3883_; uint8_t v_isShared_3884_; uint8_t v_isSharedCheck_3888_; 
lean_dec_ref(v___x_3277_);
lean_del_object(v___x_3270_);
lean_dec(v_fst_3267_);
lean_dec_ref(v___f_3259_);
lean_dec(v_name_3255_);
lean_dec(v_head_3239_);
lean_del_object(v___x_3237_);
lean_dec(v_head_3235_);
lean_del_object(v___x_3233_);
v_a_3881_ = lean_ctor_get(v___x_3871_, 0);
v_isSharedCheck_3888_ = !lean_is_exclusive(v___x_3871_);
if (v_isSharedCheck_3888_ == 0)
{
v___x_3883_ = v___x_3871_;
v_isShared_3884_ = v_isSharedCheck_3888_;
goto v_resetjp_3882_;
}
else
{
lean_inc(v_a_3881_);
lean_dec(v___x_3871_);
v___x_3883_ = lean_box(0);
v_isShared_3884_ = v_isSharedCheck_3888_;
goto v_resetjp_3882_;
}
v_resetjp_3882_:
{
lean_object* v___x_3886_; 
if (v_isShared_3884_ == 0)
{
v___x_3886_ = v___x_3883_;
goto v_reusejp_3885_;
}
else
{
lean_object* v_reuseFailAlloc_3887_; 
v_reuseFailAlloc_3887_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3887_, 0, v_a_3881_);
v___x_3886_ = v_reuseFailAlloc_3887_;
goto v_reusejp_3885_;
}
v_reusejp_3885_:
{
return v___x_3886_;
}
}
}
}
}
else
{
lean_object* v_a_3890_; lean_object* v___x_3892_; uint8_t v_isShared_3893_; uint8_t v_isSharedCheck_3897_; 
lean_dec_ref(v___x_3277_);
lean_del_object(v___x_3270_);
lean_dec(v_fst_3267_);
lean_dec_ref(v___f_3259_);
lean_dec(v_importArts_3257_);
lean_dec(v_name_3255_);
lean_dec(v_head_3239_);
lean_del_object(v___x_3237_);
lean_dec(v_head_3235_);
lean_del_object(v___x_3233_);
v_a_3890_ = lean_ctor_get(v___x_3612_, 0);
v_isSharedCheck_3897_ = !lean_is_exclusive(v___x_3612_);
if (v_isSharedCheck_3897_ == 0)
{
v___x_3892_ = v___x_3612_;
v_isShared_3893_ = v_isSharedCheck_3897_;
goto v_resetjp_3891_;
}
else
{
lean_inc(v_a_3890_);
lean_dec(v___x_3612_);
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
v___jp_3278_:
{
lean_object* v___x_3301_; lean_object* v_messages_3302_; lean_object* v_env_3303_; lean_object* v___x_3305_; uint8_t v_isShared_3306_; uint8_t v_isSharedCheck_3429_; 
v___x_3301_ = lean_st_ref_get(v___y_3293_);
lean_dec(v___y_3293_);
v_messages_3302_ = lean_ctor_get(v___x_3301_, 7);
v_env_3303_ = lean_ctor_get(v___x_3301_, 0);
v_isSharedCheck_3429_ = !lean_is_exclusive(v___x_3301_);
if (v_isSharedCheck_3429_ == 0)
{
lean_object* v_unused_3430_; lean_object* v_unused_3431_; lean_object* v_unused_3432_; lean_object* v_unused_3433_; lean_object* v_unused_3434_; lean_object* v_unused_3435_; lean_object* v_unused_3436_; lean_object* v_unused_3437_; 
v_unused_3430_ = lean_ctor_get(v___x_3301_, 9);
lean_dec(v_unused_3430_);
v_unused_3431_ = lean_ctor_get(v___x_3301_, 8);
lean_dec(v_unused_3431_);
v_unused_3432_ = lean_ctor_get(v___x_3301_, 6);
lean_dec(v_unused_3432_);
v_unused_3433_ = lean_ctor_get(v___x_3301_, 5);
lean_dec(v_unused_3433_);
v_unused_3434_ = lean_ctor_get(v___x_3301_, 4);
lean_dec(v_unused_3434_);
v_unused_3435_ = lean_ctor_get(v___x_3301_, 3);
lean_dec(v_unused_3435_);
v_unused_3436_ = lean_ctor_get(v___x_3301_, 2);
lean_dec(v_unused_3436_);
v_unused_3437_ = lean_ctor_get(v___x_3301_, 1);
lean_dec(v_unused_3437_);
v___x_3305_ = v___x_3301_;
v_isShared_3306_ = v_isSharedCheck_3429_;
goto v_resetjp_3304_;
}
else
{
lean_inc(v_messages_3302_);
lean_inc(v_env_3303_);
lean_dec(v___x_3301_);
v___x_3305_ = lean_box(0);
v_isShared_3306_ = v_isSharedCheck_3429_;
goto v_resetjp_3304_;
}
v_resetjp_3304_:
{
lean_object* v_unreported_3307_; lean_object* v___x_3308_; lean_object* v___x_3309_; 
v_unreported_3307_ = lean_ctor_get(v_messages_3302_, 1);
v___x_3308_ = lean_box(0);
v___x_3309_ = l_Lean_PersistentArray_forIn___at___00main_spec__9(v_unreported_3307_, v___x_3308_);
if (lean_obj_tag(v___x_3309_) == 0)
{
lean_object* v___x_3311_; uint8_t v_isShared_3312_; uint8_t v_isSharedCheck_3419_; 
v_isSharedCheck_3419_ = !lean_is_exclusive(v___x_3309_);
if (v_isSharedCheck_3419_ == 0)
{
lean_object* v_unused_3420_; 
v_unused_3420_ = lean_ctor_get(v___x_3309_, 0);
lean_dec(v_unused_3420_);
v___x_3311_ = v___x_3309_;
v_isShared_3312_ = v_isSharedCheck_3419_;
goto v_resetjp_3310_;
}
else
{
lean_dec(v___x_3309_);
v___x_3311_ = lean_box(0);
v_isShared_3312_ = v_isSharedCheck_3419_;
goto v_resetjp_3310_;
}
v_resetjp_3310_:
{
uint8_t v___x_3313_; 
v___x_3313_ = l_Lean_MessageLog_hasErrors(v_messages_3302_);
lean_dec_ref(v_messages_3302_);
if (v___x_3313_ == 0)
{
lean_object* v___x_3314_; lean_object* v___x_3315_; lean_object* v___x_3316_; 
lean_del_object(v___x_3311_);
v___x_3314_ = ((lean_object*)(l_main___closed__9));
lean_inc(v_head_3235_);
v___x_3315_ = l_System_FilePath_addExtension(v_head_3235_, v___x_3314_);
lean_inc_ref(v_env_3303_);
v___x_3316_ = l___private_LeanIR_0__mkIRSigData(v_env_3303_);
if (lean_obj_tag(v___x_3316_) == 0)
{
lean_object* v_a_3317_; lean_object* v___x_3318_; 
v_a_3317_ = lean_ctor_get(v___x_3316_, 0);
lean_inc(v_a_3317_);
lean_dec_ref_known(v___x_3316_, 1);
lean_inc_ref(v_env_3303_);
v___x_3318_ = l___private_LeanIR_0__mkIRData(v_env_3303_);
if (lean_obj_tag(v___x_3318_) == 0)
{
lean_object* v_a_3319_; lean_object* v___x_3320_; lean_object* v___x_3321_; lean_object* v___x_3322_; lean_object* v___x_3324_; 
v_a_3319_ = lean_ctor_get(v___x_3318_, 0);
lean_inc(v_a_3319_);
lean_dec_ref_known(v___x_3318_, 1);
v___x_3320_ = l_Lean_Environment_mainModule(v_env_3303_);
v___x_3321_ = ((lean_object*)(l_main___closed__11));
v___x_3322_ = l_Lean_Name_append(v___x_3320_, v___x_3321_);
if (v_isShared_3271_ == 0)
{
lean_ctor_set(v___x_3270_, 1, v_a_3317_);
lean_ctor_set(v___x_3270_, 0, v___x_3315_);
v___x_3324_ = v___x_3270_;
goto v_reusejp_3323_;
}
else
{
lean_object* v_reuseFailAlloc_3398_; 
v_reuseFailAlloc_3398_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3398_, 0, v___x_3315_);
lean_ctor_set(v_reuseFailAlloc_3398_, 1, v_a_3317_);
v___x_3324_ = v_reuseFailAlloc_3398_;
goto v_reusejp_3323_;
}
v_reusejp_3323_:
{
lean_object* v___x_3326_; 
lean_inc(v_head_3235_);
if (v_isShared_3238_ == 0)
{
lean_ctor_set_tag(v___x_3237_, 0);
lean_ctor_set(v___x_3237_, 1, v_a_3319_);
v___x_3326_ = v___x_3237_;
goto v_reusejp_3325_;
}
else
{
lean_object* v_reuseFailAlloc_3397_; 
v_reuseFailAlloc_3397_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3397_, 0, v_head_3235_);
lean_ctor_set(v_reuseFailAlloc_3397_, 1, v_a_3319_);
v___x_3326_ = v_reuseFailAlloc_3397_;
goto v_reusejp_3325_;
}
v_reusejp_3325_:
{
lean_object* v___x_3327_; lean_object* v___x_3328_; lean_object* v___x_3329_; lean_object* v___x_3330_; lean_object* v___x_3331_; 
v___x_3327_ = lean_unsigned_to_nat(2u);
v___x_3328_ = lean_mk_empty_array_with_capacity(v___x_3327_);
v___x_3329_ = lean_array_push(v___x_3328_, v___x_3324_);
v___x_3330_ = lean_array_push(v___x_3329_, v___x_3326_);
v___x_3331_ = l_Lean_saveModuleDataParts(v___x_3322_, v___x_3330_);
lean_dec(v___x_3322_);
if (lean_obj_tag(v___x_3331_) == 0)
{
uint8_t v___x_3332_; lean_object* v___x_3333_; 
lean_dec_ref_known(v___x_3331_, 1);
v___x_3332_ = 1;
v___x_3333_ = lean_io_prim_handle_mk(v_head_3239_, v___x_3332_);
if (lean_obj_tag(v___x_3333_) == 0)
{
lean_object* v_a_3334_; lean_object* v___x_3335_; lean_object* v___x_3336_; uint16_t v___x_3337_; lean_object* v___x_3339_; 
lean_dec(v_head_3239_);
v_a_3334_ = lean_ctor_get(v___x_3333_, 0);
lean_inc(v_a_3334_);
lean_dec_ref_known(v___x_3333_, 1);
v___x_3335_ = ((lean_object*)(l_main___closed__12));
v___x_3336_ = l_Lean_Core_getMaxHeartbeats(v___y_3292_);
v___x_3337_ = l_Lean_OptionFlags_ofOptions(v___y_3292_);
lean_inc_ref(v___y_3290_);
lean_inc_ref(v___y_3295_);
lean_inc_ref(v___y_3298_);
lean_inc_ref(v___y_3300_);
lean_inc_ref(v___y_3299_);
lean_inc_ref(v___y_3291_);
lean_inc_ref(v___y_3296_);
lean_inc(v___y_3294_);
lean_inc_ref(v_env_3303_);
if (v_isShared_3306_ == 0)
{
lean_ctor_set(v___x_3305_, 9, v___y_3290_);
lean_ctor_set(v___x_3305_, 8, v___y_3295_);
lean_ctor_set(v___x_3305_, 7, v___y_3298_);
lean_ctor_set(v___x_3305_, 6, v___y_3300_);
lean_ctor_set(v___x_3305_, 5, v___y_3299_);
lean_ctor_set(v___x_3305_, 4, v___y_3291_);
lean_ctor_set(v___x_3305_, 3, v___y_3297_);
lean_ctor_set(v___x_3305_, 2, v___y_3296_);
lean_ctor_set(v___x_3305_, 1, v___y_3294_);
v___x_3339_ = v___x_3305_;
goto v_reusejp_3338_;
}
else
{
lean_object* v_reuseFailAlloc_3366_; 
v_reuseFailAlloc_3366_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3366_, 0, v_env_3303_);
lean_ctor_set(v_reuseFailAlloc_3366_, 1, v___y_3294_);
lean_ctor_set(v_reuseFailAlloc_3366_, 2, v___y_3296_);
lean_ctor_set(v_reuseFailAlloc_3366_, 3, v___y_3297_);
lean_ctor_set(v_reuseFailAlloc_3366_, 4, v___y_3291_);
lean_ctor_set(v_reuseFailAlloc_3366_, 5, v___y_3299_);
lean_ctor_set(v_reuseFailAlloc_3366_, 6, v___y_3300_);
lean_ctor_set(v_reuseFailAlloc_3366_, 7, v___y_3298_);
lean_ctor_set(v_reuseFailAlloc_3366_, 8, v___y_3295_);
lean_ctor_set(v_reuseFailAlloc_3366_, 9, v___y_3290_);
v___x_3339_ = v_reuseFailAlloc_3366_;
goto v_reusejp_3338_;
}
v_reusejp_3338_:
{
lean_object* v___x_3340_; lean_object* v___x_3341_; lean_object* v___x_3342_; lean_object* v___x_3343_; lean_object* v___x_3344_; lean_object* v___f_3345_; lean_object* v___x_3346_; 
v___x_3340_ = lean_box(v___x_3337_);
v___x_3341_ = lean_box(v___y_3279_);
v___x_3342_ = lean_box(v___x_3260_);
v___x_3343_ = lean_box(v___y_3283_);
v___x_3344_ = lean_box(v___x_3313_);
lean_inc_ref(v___y_3287_);
lean_inc_ref(v___y_3284_);
v___f_3345_ = lean_alloc_closure((void*)(l_main___lam__2___boxed), 20, 19);
lean_closure_set(v___f_3345_, 0, v___x_3339_);
lean_closure_set(v___f_3345_, 1, v___y_3284_);
lean_closure_set(v___f_3345_, 2, v___x_3340_);
lean_closure_set(v___f_3345_, 3, v_name_3255_);
lean_closure_set(v___f_3345_, 4, v_a_3334_);
lean_closure_set(v___f_3345_, 5, v___x_3341_);
lean_closure_set(v___f_3345_, 6, v___y_3287_);
lean_closure_set(v___f_3345_, 7, v_head_3235_);
lean_closure_set(v___f_3345_, 8, v___y_3288_);
lean_closure_set(v___f_3345_, 9, v___y_3281_);
lean_closure_set(v___f_3345_, 10, v___y_3285_);
lean_closure_set(v___f_3345_, 11, v___x_3336_);
lean_closure_set(v___f_3345_, 12, v___y_3282_);
lean_closure_set(v___f_3345_, 13, v___y_3286_);
lean_closure_set(v___f_3345_, 14, v___x_3276_);
lean_closure_set(v___f_3345_, 15, v___y_3280_);
lean_closure_set(v___f_3345_, 16, v___x_3342_);
lean_closure_set(v___f_3345_, 17, v___x_3343_);
lean_closure_set(v___f_3345_, 18, v___x_3344_);
v___x_3346_ = l_Lean_profileitIOUnsafe___redArg(v___x_3335_, v___x_3277_, v___f_3345_, v___y_3289_);
lean_dec_ref(v___x_3277_);
if (lean_obj_tag(v___x_3346_) == 0)
{
lean_object* v___x_3347_; uint8_t v___x_3348_; 
lean_dec_ref_known(v___x_3346_, 1);
v___x_3347_ = lean_display_cumulative_profiling_times();
v___x_3348_ = lean_unbox(v_fst_3267_);
lean_dec(v_fst_3267_);
if (v___x_3348_ == 0)
{
lean_dec_ref(v_env_3303_);
goto v___jp_3226_;
}
else
{
lean_object* v___x_3349_; 
v___x_3349_ = l_Lean_Environment_displayStats(v_env_3303_);
if (lean_obj_tag(v___x_3349_) == 0)
{
lean_dec_ref_known(v___x_3349_, 1);
goto v___jp_3226_;
}
else
{
lean_object* v_a_3350_; lean_object* v___x_3352_; uint8_t v_isShared_3353_; uint8_t v_isSharedCheck_3357_; 
v_a_3350_ = lean_ctor_get(v___x_3349_, 0);
v_isSharedCheck_3357_ = !lean_is_exclusive(v___x_3349_);
if (v_isSharedCheck_3357_ == 0)
{
v___x_3352_ = v___x_3349_;
v_isShared_3353_ = v_isSharedCheck_3357_;
goto v_resetjp_3351_;
}
else
{
lean_inc(v_a_3350_);
lean_dec(v___x_3349_);
v___x_3352_ = lean_box(0);
v_isShared_3353_ = v_isSharedCheck_3357_;
goto v_resetjp_3351_;
}
v_resetjp_3351_:
{
lean_object* v___x_3355_; 
if (v_isShared_3353_ == 0)
{
v___x_3355_ = v___x_3352_;
goto v_reusejp_3354_;
}
else
{
lean_object* v_reuseFailAlloc_3356_; 
v_reuseFailAlloc_3356_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3356_, 0, v_a_3350_);
v___x_3355_ = v_reuseFailAlloc_3356_;
goto v_reusejp_3354_;
}
v_reusejp_3354_:
{
return v___x_3355_;
}
}
}
}
}
else
{
lean_object* v_a_3358_; lean_object* v___x_3360_; uint8_t v_isShared_3361_; uint8_t v_isSharedCheck_3365_; 
lean_dec_ref(v_env_3303_);
lean_dec(v_fst_3267_);
v_a_3358_ = lean_ctor_get(v___x_3346_, 0);
v_isSharedCheck_3365_ = !lean_is_exclusive(v___x_3346_);
if (v_isSharedCheck_3365_ == 0)
{
v___x_3360_ = v___x_3346_;
v_isShared_3361_ = v_isSharedCheck_3365_;
goto v_resetjp_3359_;
}
else
{
lean_inc(v_a_3358_);
lean_dec(v___x_3346_);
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
lean_object* v___x_3367_; lean_object* v___x_3368_; lean_object* v___x_3369_; lean_object* v___x_3370_; lean_object* v___x_3371_; 
lean_dec_ref_known(v___x_3333_, 1);
lean_del_object(v___x_3305_);
lean_dec_ref(v_env_3303_);
lean_dec_ref(v___y_3297_);
lean_dec(v___y_3289_);
lean_dec_ref(v___y_3288_);
lean_dec(v___y_3286_);
lean_dec(v___y_3285_);
lean_dec(v___y_3282_);
lean_dec(v___y_3281_);
lean_dec(v___y_3280_);
lean_dec_ref(v___x_3277_);
lean_dec(v_fst_3267_);
lean_dec(v_name_3255_);
lean_dec(v_head_3235_);
v___x_3367_ = ((lean_object*)(l_main___closed__13));
v___x_3368_ = lean_string_append(v___x_3367_, v_head_3239_);
lean_dec(v_head_3239_);
v___x_3369_ = ((lean_object*)(l___private_LeanIR_0__setConfigOption___closed__1));
v___x_3370_ = lean_string_append(v___x_3368_, v___x_3369_);
v___x_3371_ = l_IO_eprintln___at___00main_spec__8(v___x_3370_);
if (lean_obj_tag(v___x_3371_) == 0)
{
lean_object* v___x_3373_; uint8_t v_isShared_3374_; uint8_t v_isSharedCheck_3379_; 
v_isSharedCheck_3379_ = !lean_is_exclusive(v___x_3371_);
if (v_isSharedCheck_3379_ == 0)
{
lean_object* v_unused_3380_; 
v_unused_3380_ = lean_ctor_get(v___x_3371_, 0);
lean_dec(v_unused_3380_);
v___x_3373_ = v___x_3371_;
v_isShared_3374_ = v_isSharedCheck_3379_;
goto v_resetjp_3372_;
}
else
{
lean_dec(v___x_3371_);
v___x_3373_ = lean_box(0);
v_isShared_3374_ = v_isSharedCheck_3379_;
goto v_resetjp_3372_;
}
v_resetjp_3372_:
{
lean_object* v___x_3375_; lean_object* v___x_3377_; 
v___x_3375_ = l_main___boxed__const__1;
if (v_isShared_3374_ == 0)
{
lean_ctor_set(v___x_3373_, 0, v___x_3375_);
v___x_3377_ = v___x_3373_;
goto v_reusejp_3376_;
}
else
{
lean_object* v_reuseFailAlloc_3378_; 
v_reuseFailAlloc_3378_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3378_, 0, v___x_3375_);
v___x_3377_ = v_reuseFailAlloc_3378_;
goto v_reusejp_3376_;
}
v_reusejp_3376_:
{
return v___x_3377_;
}
}
}
else
{
lean_object* v_a_3381_; lean_object* v___x_3383_; uint8_t v_isShared_3384_; uint8_t v_isSharedCheck_3388_; 
v_a_3381_ = lean_ctor_get(v___x_3371_, 0);
v_isSharedCheck_3388_ = !lean_is_exclusive(v___x_3371_);
if (v_isSharedCheck_3388_ == 0)
{
v___x_3383_ = v___x_3371_;
v_isShared_3384_ = v_isSharedCheck_3388_;
goto v_resetjp_3382_;
}
else
{
lean_inc(v_a_3381_);
lean_dec(v___x_3371_);
v___x_3383_ = lean_box(0);
v_isShared_3384_ = v_isSharedCheck_3388_;
goto v_resetjp_3382_;
}
v_resetjp_3382_:
{
lean_object* v___x_3386_; 
if (v_isShared_3384_ == 0)
{
v___x_3386_ = v___x_3383_;
goto v_reusejp_3385_;
}
else
{
lean_object* v_reuseFailAlloc_3387_; 
v_reuseFailAlloc_3387_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3387_, 0, v_a_3381_);
v___x_3386_ = v_reuseFailAlloc_3387_;
goto v_reusejp_3385_;
}
v_reusejp_3385_:
{
return v___x_3386_;
}
}
}
}
}
else
{
lean_object* v_a_3389_; lean_object* v___x_3391_; uint8_t v_isShared_3392_; uint8_t v_isSharedCheck_3396_; 
lean_del_object(v___x_3305_);
lean_dec_ref(v_env_3303_);
lean_dec_ref(v___y_3297_);
lean_dec(v___y_3289_);
lean_dec_ref(v___y_3288_);
lean_dec(v___y_3286_);
lean_dec(v___y_3285_);
lean_dec(v___y_3282_);
lean_dec(v___y_3281_);
lean_dec(v___y_3280_);
lean_dec_ref(v___x_3277_);
lean_dec(v_fst_3267_);
lean_dec(v_name_3255_);
lean_dec(v_head_3239_);
lean_dec(v_head_3235_);
v_a_3389_ = lean_ctor_get(v___x_3331_, 0);
v_isSharedCheck_3396_ = !lean_is_exclusive(v___x_3331_);
if (v_isSharedCheck_3396_ == 0)
{
v___x_3391_ = v___x_3331_;
v_isShared_3392_ = v_isSharedCheck_3396_;
goto v_resetjp_3390_;
}
else
{
lean_inc(v_a_3389_);
lean_dec(v___x_3331_);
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
}
else
{
lean_object* v_a_3399_; lean_object* v___x_3401_; uint8_t v_isShared_3402_; uint8_t v_isSharedCheck_3406_; 
lean_dec(v_a_3317_);
lean_dec_ref(v___x_3315_);
lean_del_object(v___x_3305_);
lean_dec_ref(v_env_3303_);
lean_dec_ref(v___y_3297_);
lean_dec(v___y_3289_);
lean_dec_ref(v___y_3288_);
lean_dec(v___y_3286_);
lean_dec(v___y_3285_);
lean_dec(v___y_3282_);
lean_dec(v___y_3281_);
lean_dec(v___y_3280_);
lean_dec_ref(v___x_3277_);
lean_del_object(v___x_3270_);
lean_dec(v_fst_3267_);
lean_dec(v_name_3255_);
lean_dec(v_head_3239_);
lean_del_object(v___x_3237_);
lean_dec(v_head_3235_);
v_a_3399_ = lean_ctor_get(v___x_3318_, 0);
v_isSharedCheck_3406_ = !lean_is_exclusive(v___x_3318_);
if (v_isSharedCheck_3406_ == 0)
{
v___x_3401_ = v___x_3318_;
v_isShared_3402_ = v_isSharedCheck_3406_;
goto v_resetjp_3400_;
}
else
{
lean_inc(v_a_3399_);
lean_dec(v___x_3318_);
v___x_3401_ = lean_box(0);
v_isShared_3402_ = v_isSharedCheck_3406_;
goto v_resetjp_3400_;
}
v_resetjp_3400_:
{
lean_object* v___x_3404_; 
if (v_isShared_3402_ == 0)
{
v___x_3404_ = v___x_3401_;
goto v_reusejp_3403_;
}
else
{
lean_object* v_reuseFailAlloc_3405_; 
v_reuseFailAlloc_3405_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3405_, 0, v_a_3399_);
v___x_3404_ = v_reuseFailAlloc_3405_;
goto v_reusejp_3403_;
}
v_reusejp_3403_:
{
return v___x_3404_;
}
}
}
}
else
{
lean_object* v_a_3407_; lean_object* v___x_3409_; uint8_t v_isShared_3410_; uint8_t v_isSharedCheck_3414_; 
lean_dec_ref(v___x_3315_);
lean_del_object(v___x_3305_);
lean_dec_ref(v_env_3303_);
lean_dec_ref(v___y_3297_);
lean_dec(v___y_3289_);
lean_dec_ref(v___y_3288_);
lean_dec(v___y_3286_);
lean_dec(v___y_3285_);
lean_dec(v___y_3282_);
lean_dec(v___y_3281_);
lean_dec(v___y_3280_);
lean_dec_ref(v___x_3277_);
lean_del_object(v___x_3270_);
lean_dec(v_fst_3267_);
lean_dec(v_name_3255_);
lean_dec(v_head_3239_);
lean_del_object(v___x_3237_);
lean_dec(v_head_3235_);
v_a_3407_ = lean_ctor_get(v___x_3316_, 0);
v_isSharedCheck_3414_ = !lean_is_exclusive(v___x_3316_);
if (v_isSharedCheck_3414_ == 0)
{
v___x_3409_ = v___x_3316_;
v_isShared_3410_ = v_isSharedCheck_3414_;
goto v_resetjp_3408_;
}
else
{
lean_inc(v_a_3407_);
lean_dec(v___x_3316_);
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
lean_object* v___x_3415_; lean_object* v___x_3417_; 
lean_del_object(v___x_3305_);
lean_dec_ref(v_env_3303_);
lean_dec_ref(v___y_3297_);
lean_dec(v___y_3289_);
lean_dec_ref(v___y_3288_);
lean_dec(v___y_3286_);
lean_dec(v___y_3285_);
lean_dec(v___y_3282_);
lean_dec(v___y_3281_);
lean_dec(v___y_3280_);
lean_dec_ref(v___x_3277_);
lean_del_object(v___x_3270_);
lean_dec(v_fst_3267_);
lean_dec(v_name_3255_);
lean_dec(v_head_3239_);
lean_del_object(v___x_3237_);
lean_dec(v_head_3235_);
v___x_3415_ = l_main___boxed__const__1;
if (v_isShared_3312_ == 0)
{
lean_ctor_set(v___x_3311_, 0, v___x_3415_);
v___x_3417_ = v___x_3311_;
goto v_reusejp_3416_;
}
else
{
lean_object* v_reuseFailAlloc_3418_; 
v_reuseFailAlloc_3418_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3418_, 0, v___x_3415_);
v___x_3417_ = v_reuseFailAlloc_3418_;
goto v_reusejp_3416_;
}
v_reusejp_3416_:
{
return v___x_3417_;
}
}
}
}
else
{
lean_object* v_a_3421_; lean_object* v___x_3423_; uint8_t v_isShared_3424_; uint8_t v_isSharedCheck_3428_; 
lean_del_object(v___x_3305_);
lean_dec_ref(v_env_3303_);
lean_dec_ref(v_messages_3302_);
lean_dec_ref(v___y_3297_);
lean_dec(v___y_3289_);
lean_dec_ref(v___y_3288_);
lean_dec(v___y_3286_);
lean_dec(v___y_3285_);
lean_dec(v___y_3282_);
lean_dec(v___y_3281_);
lean_dec(v___y_3280_);
lean_dec_ref(v___x_3277_);
lean_del_object(v___x_3270_);
lean_dec(v_fst_3267_);
lean_dec(v_name_3255_);
lean_dec(v_head_3239_);
lean_del_object(v___x_3237_);
lean_dec(v_head_3235_);
v_a_3421_ = lean_ctor_get(v___x_3309_, 0);
v_isSharedCheck_3428_ = !lean_is_exclusive(v___x_3309_);
if (v_isSharedCheck_3428_ == 0)
{
v___x_3423_ = v___x_3309_;
v_isShared_3424_ = v_isSharedCheck_3428_;
goto v_resetjp_3422_;
}
else
{
lean_inc(v_a_3421_);
lean_dec(v___x_3309_);
v___x_3423_ = lean_box(0);
v_isShared_3424_ = v_isSharedCheck_3428_;
goto v_resetjp_3422_;
}
v_resetjp_3422_:
{
lean_object* v___x_3426_; 
if (v_isShared_3424_ == 0)
{
v___x_3426_ = v___x_3423_;
goto v_reusejp_3425_;
}
else
{
lean_object* v_reuseFailAlloc_3427_; 
v_reuseFailAlloc_3427_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3427_, 0, v_a_3421_);
v___x_3426_ = v_reuseFailAlloc_3427_;
goto v_reusejp_3425_;
}
v_reusejp_3425_:
{
return v___x_3426_;
}
}
}
}
}
v___jp_3438_:
{
lean_object* v___x_3473_; lean_object* v___x_3474_; lean_object* v___x_3475_; size_t v_sz_3476_; size_t v___x_3477_; lean_object* v___x_3478_; 
lean_inc_ref(v___y_3463_);
v___x_3473_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_3473_, 0, v___y_3472_);
lean_ctor_set(v___x_3473_, 1, v_nextMacroScope_3451_);
lean_ctor_set(v___x_3473_, 2, v_ngen_3452_);
lean_ctor_set(v___x_3473_, 3, v_auxDeclNGen_3453_);
lean_ctor_set(v___x_3473_, 4, v_traceState_3454_);
lean_ctor_set(v___x_3473_, 5, v___y_3463_);
lean_ctor_set(v___x_3473_, 6, v_recordedDeps_3455_);
lean_ctor_set(v___x_3473_, 7, v_messages_3456_);
lean_ctor_set(v___x_3473_, 8, v_infoState_3457_);
lean_ctor_set(v___x_3473_, 9, v_snapshotTasks_3458_);
v___x_3474_ = lean_st_ref_put(v___y_3464_, v___x_3473_);
v___x_3475_ = lean_box(0);
v_sz_3476_ = lean_array_size(v___y_3450_);
v___x_3477_ = ((size_t)0ULL);
v___x_3478_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__14(v___y_3450_, v_sz_3476_, v___x_3477_, v___x_3475_, v___y_3459_, v___y_3464_);
lean_dec_ref(v___y_3450_);
if (lean_obj_tag(v___x_3478_) == 0)
{
lean_dec_ref_known(v___x_3478_, 1);
lean_dec(v___y_3464_);
lean_dec_ref(v___y_3459_);
v___y_3279_ = v___y_3439_;
v___y_3280_ = v___y_3441_;
v___y_3281_ = v___y_3440_;
v___y_3282_ = v___y_3442_;
v___y_3283_ = v___y_3444_;
v___y_3284_ = v___y_3443_;
v___y_3285_ = v___y_3445_;
v___y_3286_ = v___y_3446_;
v___y_3287_ = v___y_3447_;
v___y_3288_ = v___y_3448_;
v___y_3289_ = v___y_3449_;
v___y_3290_ = v___y_3465_;
v___y_3291_ = v___y_3466_;
v___y_3292_ = v___y_3467_;
v___y_3293_ = v___y_3468_;
v___y_3294_ = v___y_3460_;
v___y_3295_ = v___y_3469_;
v___y_3296_ = v___y_3461_;
v___y_3297_ = v___y_3462_;
v___y_3298_ = v___y_3470_;
v___y_3299_ = v___y_3463_;
v___y_3300_ = v___y_3471_;
goto v___jp_3278_;
}
else
{
lean_object* v_a_3479_; uint8_t v___x_3480_; 
v_a_3479_ = lean_ctor_get(v___x_3478_, 0);
lean_inc(v_a_3479_);
lean_dec_ref_known(v___x_3478_, 1);
v___x_3480_ = l_Lean_Exception_isInterrupt(v_a_3479_);
if (v___x_3480_ == 0)
{
lean_object* v___x_3481_; lean_object* v___x_3482_; 
v___x_3481_ = l_Lean_Exception_toMessageData(v_a_3479_);
lean_dec(v_a_3479_);
v___x_3482_ = l_Lean_logError___at___00main_spec__15(v___x_3481_, v___y_3459_, v___y_3464_);
lean_dec(v___y_3464_);
lean_dec_ref(v___y_3459_);
if (lean_obj_tag(v___x_3482_) == 0)
{
lean_dec_ref_known(v___x_3482_, 1);
v___y_3279_ = v___y_3439_;
v___y_3280_ = v___y_3441_;
v___y_3281_ = v___y_3440_;
v___y_3282_ = v___y_3442_;
v___y_3283_ = v___y_3444_;
v___y_3284_ = v___y_3443_;
v___y_3285_ = v___y_3445_;
v___y_3286_ = v___y_3446_;
v___y_3287_ = v___y_3447_;
v___y_3288_ = v___y_3448_;
v___y_3289_ = v___y_3449_;
v___y_3290_ = v___y_3465_;
v___y_3291_ = v___y_3466_;
v___y_3292_ = v___y_3467_;
v___y_3293_ = v___y_3468_;
v___y_3294_ = v___y_3460_;
v___y_3295_ = v___y_3469_;
v___y_3296_ = v___y_3461_;
v___y_3297_ = v___y_3462_;
v___y_3298_ = v___y_3470_;
v___y_3299_ = v___y_3463_;
v___y_3300_ = v___y_3471_;
goto v___jp_3278_;
}
else
{
lean_object* v___x_3483_; lean_object* v___x_3484_; 
lean_dec_ref_known(v___x_3482_, 1);
lean_dec(v___y_3468_);
lean_dec_ref(v___y_3462_);
lean_dec(v___y_3449_);
lean_dec_ref(v___y_3448_);
lean_dec(v___y_3446_);
lean_dec(v___y_3445_);
lean_dec(v___y_3442_);
lean_dec(v___y_3441_);
lean_dec(v___y_3440_);
lean_dec_ref(v___x_3277_);
lean_del_object(v___x_3270_);
lean_dec(v_fst_3267_);
lean_dec(v_name_3255_);
lean_dec(v_head_3239_);
lean_del_object(v___x_3237_);
lean_dec(v_head_3235_);
v___x_3483_ = lean_obj_once(&l_main___closed__17, &l_main___closed__17_once, _init_l_main___closed__17);
v___x_3484_ = l_panic___at___00main_spec__7(v___x_3483_);
return v___x_3484_;
}
}
else
{
lean_dec(v_a_3479_);
lean_dec(v___y_3464_);
lean_dec_ref(v___y_3459_);
v___y_3279_ = v___y_3439_;
v___y_3280_ = v___y_3441_;
v___y_3281_ = v___y_3440_;
v___y_3282_ = v___y_3442_;
v___y_3283_ = v___y_3444_;
v___y_3284_ = v___y_3443_;
v___y_3285_ = v___y_3445_;
v___y_3286_ = v___y_3446_;
v___y_3287_ = v___y_3447_;
v___y_3288_ = v___y_3448_;
v___y_3289_ = v___y_3449_;
v___y_3290_ = v___y_3465_;
v___y_3291_ = v___y_3466_;
v___y_3292_ = v___y_3467_;
v___y_3293_ = v___y_3468_;
v___y_3294_ = v___y_3460_;
v___y_3295_ = v___y_3469_;
v___y_3296_ = v___y_3461_;
v___y_3297_ = v___y_3462_;
v___y_3298_ = v___y_3470_;
v___y_3299_ = v___y_3463_;
v___y_3300_ = v___y_3471_;
goto v___jp_3278_;
}
}
}
v___jp_3485_:
{
lean_object* v___x_3527_; lean_object* v___x_3528_; lean_object* v___x_3529_; lean_object* v___x_3530_; lean_object* v___x_3531_; lean_object* v_env_3532_; lean_object* v_nextMacroScope_3533_; lean_object* v_ngen_3534_; lean_object* v_auxDeclNGen_3535_; lean_object* v_traceState_3536_; lean_object* v_recordedDeps_3537_; lean_object* v_messages_3538_; lean_object* v_infoState_3539_; lean_object* v_snapshotTasks_3540_; lean_object* v___x_3541_; uint8_t v___x_3542_; 
v___x_3527_ = l_Lean_maxRecDepth;
v___x_3528_ = l_Lean_Option_get___at___00main_spec__10(v___x_3277_, v___x_3527_);
lean_inc_ref(v___x_3277_);
v___x_3529_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_3529_, 0, v_fileName_3511_);
lean_ctor_set(v___x_3529_, 1, v_fileMap_3512_);
lean_ctor_set(v___x_3529_, 2, v___x_3277_);
lean_ctor_set(v___x_3529_, 3, v___x_3528_);
lean_ctor_set(v___x_3529_, 4, v_currNamespace_3513_);
lean_ctor_set(v___x_3529_, 5, v_openDecls_3514_);
lean_ctor_set(v___x_3529_, 6, v_initHeartbeats_3515_);
lean_ctor_set(v___x_3529_, 7, v_maxHeartbeats_3516_);
lean_ctor_set(v___x_3529_, 8, v_quotContext_3517_);
lean_ctor_set(v___x_3529_, 9, v_currMacroScope_3518_);
lean_ctor_set(v___x_3529_, 10, v_cancelTk_x3f_3519_);
lean_ctor_set(v___x_3529_, 11, v_inheritedTraceOptions_3520_);
v___x_3530_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_3530_, 0, v___x_3529_);
lean_ctor_set(v___x_3530_, 1, v_currRecDepth_3521_);
lean_ctor_set(v___x_3530_, 2, v_ref_3522_);
lean_ctor_set_uint16(v___x_3530_, sizeof(void*)*3, v___y_3498_);
lean_ctor_set_uint8(v___x_3530_, sizeof(void*)*3 + 2, v_suppressElabErrors_3523_);
lean_ctor_set_uint8(v___x_3530_, sizeof(void*)*3 + 3, v_checkDeprecated_3524_);
lean_ctor_set_uint8(v___x_3530_, sizeof(void*)*3 + 4, v_isRecordingDeps_3525_);
v___x_3531_ = lean_st_ref_take(v___y_3526_);
v_env_3532_ = lean_ctor_get(v___x_3531_, 0);
lean_inc_ref(v_env_3532_);
v_nextMacroScope_3533_ = lean_ctor_get(v___x_3531_, 1);
lean_inc(v_nextMacroScope_3533_);
v_ngen_3534_ = lean_ctor_get(v___x_3531_, 2);
lean_inc_ref(v_ngen_3534_);
v_auxDeclNGen_3535_ = lean_ctor_get(v___x_3531_, 3);
lean_inc_ref(v_auxDeclNGen_3535_);
v_traceState_3536_ = lean_ctor_get(v___x_3531_, 4);
lean_inc_ref(v_traceState_3536_);
v_recordedDeps_3537_ = lean_ctor_get(v___x_3531_, 6);
lean_inc_ref(v_recordedDeps_3537_);
v_messages_3538_ = lean_ctor_get(v___x_3531_, 7);
lean_inc_ref(v_messages_3538_);
v_infoState_3539_ = lean_ctor_get(v___x_3531_, 8);
lean_inc_ref(v_infoState_3539_);
v_snapshotTasks_3540_ = lean_ctor_get(v___x_3531_, 9);
lean_inc_ref(v_snapshotTasks_3540_);
lean_dec(v___x_3531_);
v___x_3541_ = lean_array_get_size(v___y_3497_);
v___x_3542_ = lean_nat_dec_lt(v___x_3276_, v___x_3541_);
if (v___x_3542_ == 0)
{
lean_object* v___x_3543_; 
lean_inc_ref(v___y_3499_);
v___x_3543_ = l_Lean_SimplePersistentEnvExtension_setState___redArg(v___y_3499_, v_env_3532_, v___x_3251_);
v___y_3439_ = v___y_3486_;
v___y_3440_ = v___y_3488_;
v___y_3441_ = v___y_3487_;
v___y_3442_ = v___y_3489_;
v___y_3443_ = v___y_3491_;
v___y_3444_ = v___y_3490_;
v___y_3445_ = v___y_3492_;
v___y_3446_ = v___y_3493_;
v___y_3447_ = v___y_3494_;
v___y_3448_ = v___y_3495_;
v___y_3449_ = v___y_3496_;
v___y_3450_ = v___y_3497_;
v_nextMacroScope_3451_ = v_nextMacroScope_3533_;
v_ngen_3452_ = v_ngen_3534_;
v_auxDeclNGen_3453_ = v_auxDeclNGen_3535_;
v_traceState_3454_ = v_traceState_3536_;
v_recordedDeps_3455_ = v_recordedDeps_3537_;
v_messages_3456_ = v_messages_3538_;
v_infoState_3457_ = v_infoState_3539_;
v_snapshotTasks_3458_ = v_snapshotTasks_3540_;
v___y_3459_ = v___x_3530_;
v___y_3460_ = v___y_3500_;
v___y_3461_ = v___y_3501_;
v___y_3462_ = v___y_3502_;
v___y_3463_ = v___y_3503_;
v___y_3464_ = v___y_3526_;
v___y_3465_ = v___y_3504_;
v___y_3466_ = v___y_3505_;
v___y_3467_ = v___y_3506_;
v___y_3468_ = v___y_3507_;
v___y_3469_ = v___y_3508_;
v___y_3470_ = v___y_3509_;
v___y_3471_ = v___y_3510_;
v___y_3472_ = v___x_3543_;
goto v___jp_3438_;
}
else
{
size_t v___x_3544_; size_t v___x_3545_; lean_object* v___x_3546_; lean_object* v___x_3547_; 
v___x_3544_ = ((size_t)0ULL);
v___x_3545_ = lean_usize_of_nat(v___x_3541_);
v___x_3546_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__16(v___y_3497_, v___x_3544_, v___x_3545_, v___x_3251_);
lean_inc_ref(v___y_3499_);
v___x_3547_ = l_Lean_SimplePersistentEnvExtension_setState___redArg(v___y_3499_, v_env_3532_, v___x_3546_);
v___y_3439_ = v___y_3486_;
v___y_3440_ = v___y_3488_;
v___y_3441_ = v___y_3487_;
v___y_3442_ = v___y_3489_;
v___y_3443_ = v___y_3491_;
v___y_3444_ = v___y_3490_;
v___y_3445_ = v___y_3492_;
v___y_3446_ = v___y_3493_;
v___y_3447_ = v___y_3494_;
v___y_3448_ = v___y_3495_;
v___y_3449_ = v___y_3496_;
v___y_3450_ = v___y_3497_;
v_nextMacroScope_3451_ = v_nextMacroScope_3533_;
v_ngen_3452_ = v_ngen_3534_;
v_auxDeclNGen_3453_ = v_auxDeclNGen_3535_;
v_traceState_3454_ = v_traceState_3536_;
v_recordedDeps_3455_ = v_recordedDeps_3537_;
v_messages_3456_ = v_messages_3538_;
v_infoState_3457_ = v_infoState_3539_;
v_snapshotTasks_3458_ = v_snapshotTasks_3540_;
v___y_3459_ = v___x_3530_;
v___y_3460_ = v___y_3500_;
v___y_3461_ = v___y_3501_;
v___y_3462_ = v___y_3502_;
v___y_3463_ = v___y_3503_;
v___y_3464_ = v___y_3526_;
v___y_3465_ = v___y_3504_;
v___y_3466_ = v___y_3505_;
v___y_3467_ = v___y_3506_;
v___y_3468_ = v___y_3507_;
v___y_3469_ = v___y_3508_;
v___y_3470_ = v___y_3509_;
v___y_3471_ = v___y_3510_;
v___y_3472_ = v___x_3547_;
goto v___jp_3438_;
}
}
v___jp_3548_:
{
lean_object* v___x_3576_; lean_object* v_env_3577_; lean_object* v_nextMacroScope_3578_; lean_object* v_ngen_3579_; lean_object* v_auxDeclNGen_3580_; lean_object* v_traceState_3581_; lean_object* v_recordedDeps_3582_; lean_object* v_messages_3583_; lean_object* v_infoState_3584_; lean_object* v_snapshotTasks_3585_; lean_object* v___x_3587_; uint8_t v_isShared_3588_; uint8_t v_isSharedCheck_3610_; 
v___x_3576_ = lean_st_ref_take(v___y_3572_);
v_env_3577_ = lean_ctor_get(v___x_3576_, 0);
v_nextMacroScope_3578_ = lean_ctor_get(v___x_3576_, 1);
v_ngen_3579_ = lean_ctor_get(v___x_3576_, 2);
v_auxDeclNGen_3580_ = lean_ctor_get(v___x_3576_, 3);
v_traceState_3581_ = lean_ctor_get(v___x_3576_, 4);
v_recordedDeps_3582_ = lean_ctor_get(v___x_3576_, 6);
v_messages_3583_ = lean_ctor_get(v___x_3576_, 7);
v_infoState_3584_ = lean_ctor_get(v___x_3576_, 8);
v_snapshotTasks_3585_ = lean_ctor_get(v___x_3576_, 9);
v_isSharedCheck_3610_ = !lean_is_exclusive(v___x_3576_);
if (v_isSharedCheck_3610_ == 0)
{
lean_object* v_unused_3611_; 
v_unused_3611_ = lean_ctor_get(v___x_3576_, 5);
lean_dec(v_unused_3611_);
v___x_3587_ = v___x_3576_;
v_isShared_3588_ = v_isSharedCheck_3610_;
goto v_resetjp_3586_;
}
else
{
lean_inc(v_snapshotTasks_3585_);
lean_inc(v_infoState_3584_);
lean_inc(v_messages_3583_);
lean_inc(v_recordedDeps_3582_);
lean_inc(v_traceState_3581_);
lean_inc(v_auxDeclNGen_3580_);
lean_inc(v_ngen_3579_);
lean_inc(v_nextMacroScope_3578_);
lean_inc(v_env_3577_);
lean_dec(v___x_3576_);
v___x_3587_ = lean_box(0);
v_isShared_3588_ = v_isSharedCheck_3610_;
goto v_resetjp_3586_;
}
v_resetjp_3586_:
{
lean_object* v___x_3589_; lean_object* v___x_3591_; 
v___x_3589_ = l_Lean_Kernel_enableDiag(v_env_3577_, v___y_3560_);
lean_inc_ref(v___y_3567_);
if (v_isShared_3588_ == 0)
{
lean_ctor_set(v___x_3587_, 5, v___y_3567_);
lean_ctor_set(v___x_3587_, 0, v___x_3589_);
v___x_3591_ = v___x_3587_;
goto v_reusejp_3590_;
}
else
{
lean_object* v_reuseFailAlloc_3609_; 
v_reuseFailAlloc_3609_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3609_, 0, v___x_3589_);
lean_ctor_set(v_reuseFailAlloc_3609_, 1, v_nextMacroScope_3578_);
lean_ctor_set(v_reuseFailAlloc_3609_, 2, v_ngen_3579_);
lean_ctor_set(v_reuseFailAlloc_3609_, 3, v_auxDeclNGen_3580_);
lean_ctor_set(v_reuseFailAlloc_3609_, 4, v_traceState_3581_);
lean_ctor_set(v_reuseFailAlloc_3609_, 5, v___y_3567_);
lean_ctor_set(v_reuseFailAlloc_3609_, 6, v_recordedDeps_3582_);
lean_ctor_set(v_reuseFailAlloc_3609_, 7, v_messages_3583_);
lean_ctor_set(v_reuseFailAlloc_3609_, 8, v_infoState_3584_);
lean_ctor_set(v_reuseFailAlloc_3609_, 9, v_snapshotTasks_3585_);
v___x_3591_ = v_reuseFailAlloc_3609_;
goto v_reusejp_3590_;
}
v_reusejp_3590_:
{
lean_object* v___x_3592_; lean_object* v_toCold_3593_; lean_object* v_currRecDepth_3594_; lean_object* v_ref_3595_; uint8_t v_suppressElabErrors_3596_; uint8_t v_checkDeprecated_3597_; uint8_t v_isRecordingDeps_3598_; lean_object* v_fileName_3599_; lean_object* v_fileMap_3600_; lean_object* v_currNamespace_3601_; lean_object* v_openDecls_3602_; lean_object* v_initHeartbeats_3603_; lean_object* v_maxHeartbeats_3604_; lean_object* v_quotContext_3605_; lean_object* v_currMacroScope_3606_; lean_object* v_cancelTk_x3f_3607_; lean_object* v_inheritedTraceOptions_3608_; 
v___x_3592_ = lean_st_ref_put(v___y_3572_, v___x_3591_);
v_toCold_3593_ = lean_ctor_get(v___y_3568_, 0);
lean_inc_ref(v_toCold_3593_);
v_currRecDepth_3594_ = lean_ctor_get(v___y_3568_, 1);
lean_inc(v_currRecDepth_3594_);
v_ref_3595_ = lean_ctor_get(v___y_3568_, 2);
lean_inc(v_ref_3595_);
v_suppressElabErrors_3596_ = lean_ctor_get_uint8(v___y_3568_, sizeof(void*)*3 + 2);
v_checkDeprecated_3597_ = lean_ctor_get_uint8(v___y_3568_, sizeof(void*)*3 + 3);
v_isRecordingDeps_3598_ = lean_ctor_get_uint8(v___y_3568_, sizeof(void*)*3 + 4);
lean_dec_ref(v___y_3568_);
v_fileName_3599_ = lean_ctor_get(v_toCold_3593_, 0);
lean_inc_ref(v_fileName_3599_);
v_fileMap_3600_ = lean_ctor_get(v_toCold_3593_, 1);
lean_inc_ref(v_fileMap_3600_);
v_currNamespace_3601_ = lean_ctor_get(v_toCold_3593_, 4);
lean_inc(v_currNamespace_3601_);
v_openDecls_3602_ = lean_ctor_get(v_toCold_3593_, 5);
lean_inc(v_openDecls_3602_);
v_initHeartbeats_3603_ = lean_ctor_get(v_toCold_3593_, 6);
lean_inc(v_initHeartbeats_3603_);
v_maxHeartbeats_3604_ = lean_ctor_get(v_toCold_3593_, 7);
lean_inc(v_maxHeartbeats_3604_);
v_quotContext_3605_ = lean_ctor_get(v_toCold_3593_, 8);
lean_inc(v_quotContext_3605_);
v_currMacroScope_3606_ = lean_ctor_get(v_toCold_3593_, 9);
lean_inc(v_currMacroScope_3606_);
v_cancelTk_x3f_3607_ = lean_ctor_get(v_toCold_3593_, 10);
lean_inc(v_cancelTk_x3f_3607_);
v_inheritedTraceOptions_3608_ = lean_ctor_get(v_toCold_3593_, 11);
lean_inc_ref(v_inheritedTraceOptions_3608_);
lean_dec_ref(v_toCold_3593_);
lean_inc(v___y_3572_);
v___y_3486_ = v___y_3549_;
v___y_3487_ = v___y_3551_;
v___y_3488_ = v___y_3550_;
v___y_3489_ = v___y_3552_;
v___y_3490_ = v___y_3554_;
v___y_3491_ = v___y_3553_;
v___y_3492_ = v___y_3555_;
v___y_3493_ = v___y_3556_;
v___y_3494_ = v___y_3557_;
v___y_3495_ = v___y_3558_;
v___y_3496_ = v___y_3559_;
v___y_3497_ = v___y_3561_;
v___y_3498_ = v___y_3562_;
v___y_3499_ = v___y_3563_;
v___y_3500_ = v___y_3564_;
v___y_3501_ = v___y_3565_;
v___y_3502_ = v___y_3566_;
v___y_3503_ = v___y_3567_;
v___y_3504_ = v___y_3571_;
v___y_3505_ = v___y_3570_;
v___y_3506_ = v___y_3569_;
v___y_3507_ = v___y_3572_;
v___y_3508_ = v___y_3573_;
v___y_3509_ = v___y_3574_;
v___y_3510_ = v___y_3575_;
v_fileName_3511_ = v_fileName_3599_;
v_fileMap_3512_ = v_fileMap_3600_;
v_currNamespace_3513_ = v_currNamespace_3601_;
v_openDecls_3514_ = v_openDecls_3602_;
v_initHeartbeats_3515_ = v_initHeartbeats_3603_;
v_maxHeartbeats_3516_ = v_maxHeartbeats_3604_;
v_quotContext_3517_ = v_quotContext_3605_;
v_currMacroScope_3518_ = v_currMacroScope_3606_;
v_cancelTk_x3f_3519_ = v_cancelTk_x3f_3607_;
v_inheritedTraceOptions_3520_ = v_inheritedTraceOptions_3608_;
v_currRecDepth_3521_ = v_currRecDepth_3594_;
v_ref_3522_ = v_ref_3595_;
v_suppressElabErrors_3523_ = v_suppressElabErrors_3596_;
v_checkDeprecated_3524_ = v_checkDeprecated_3597_;
v_isRecordingDeps_3525_ = v_isRecordingDeps_3598_;
v___y_3526_ = v___y_3572_;
goto v___jp_3485_;
}
}
}
}
}
else
{
lean_object* v_a_3899_; lean_object* v___x_3901_; uint8_t v_isShared_3902_; uint8_t v_isSharedCheck_3906_; 
lean_dec_ref(v___f_3259_);
lean_dec(v_importArts_3257_);
lean_dec(v_name_3255_);
lean_dec(v_head_3239_);
lean_del_object(v___x_3237_);
lean_dec(v_head_3235_);
lean_del_object(v___x_3233_);
v_a_3899_ = lean_ctor_get(v___x_3265_, 0);
v_isSharedCheck_3906_ = !lean_is_exclusive(v___x_3265_);
if (v_isSharedCheck_3906_ == 0)
{
v___x_3901_ = v___x_3265_;
v_isShared_3902_ = v_isSharedCheck_3906_;
goto v_resetjp_3900_;
}
else
{
lean_inc(v_a_3899_);
lean_dec(v___x_3265_);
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
}
}
else
{
lean_object* v_a_3908_; lean_object* v___x_3910_; uint8_t v_isShared_3911_; uint8_t v_isSharedCheck_3915_; 
lean_del_object(v___x_3242_);
lean_dec(v_tail_3240_);
lean_dec(v_head_3239_);
lean_del_object(v___x_3237_);
lean_dec(v_head_3235_);
lean_del_object(v___x_3233_);
v_a_3908_ = lean_ctor_get(v___x_3253_, 0);
v_isSharedCheck_3915_ = !lean_is_exclusive(v___x_3253_);
if (v_isSharedCheck_3915_ == 0)
{
v___x_3910_ = v___x_3253_;
v_isShared_3911_ = v_isSharedCheck_3915_;
goto v_resetjp_3909_;
}
else
{
lean_inc(v_a_3908_);
lean_dec(v___x_3253_);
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
}
}
else
{
lean_dec(v_tail_3230_);
lean_dec_ref_known(v_tail_3229_, 2);
lean_dec_ref_known(v_args_3204_, 2);
goto v___jp_3206_;
}
}
else
{
lean_dec(v_tail_3229_);
lean_dec_ref_known(v_args_3204_, 2);
goto v___jp_3206_;
}
}
else
{
lean_dec(v_args_3204_);
goto v___jp_3206_;
}
v___jp_3206_:
{
lean_object* v___x_3207_; lean_object* v___x_3208_; 
v___x_3207_ = ((lean_object*)(l_main___closed__0));
v___x_3208_ = l_IO_println___at___00main_spec__1(v___x_3207_);
if (lean_obj_tag(v___x_3208_) == 0)
{
lean_object* v___x_3210_; uint8_t v_isShared_3211_; uint8_t v_isSharedCheck_3216_; 
v_isSharedCheck_3216_ = !lean_is_exclusive(v___x_3208_);
if (v_isSharedCheck_3216_ == 0)
{
lean_object* v_unused_3217_; 
v_unused_3217_ = lean_ctor_get(v___x_3208_, 0);
lean_dec(v_unused_3217_);
v___x_3210_ = v___x_3208_;
v_isShared_3211_ = v_isSharedCheck_3216_;
goto v_resetjp_3209_;
}
else
{
lean_dec(v___x_3208_);
v___x_3210_ = lean_box(0);
v_isShared_3211_ = v_isSharedCheck_3216_;
goto v_resetjp_3209_;
}
v_resetjp_3209_:
{
lean_object* v___x_3212_; lean_object* v___x_3214_; 
v___x_3212_ = l_main___boxed__const__1;
if (v_isShared_3211_ == 0)
{
lean_ctor_set(v___x_3210_, 0, v___x_3212_);
v___x_3214_ = v___x_3210_;
goto v_reusejp_3213_;
}
else
{
lean_object* v_reuseFailAlloc_3215_; 
v_reuseFailAlloc_3215_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3215_, 0, v___x_3212_);
v___x_3214_ = v_reuseFailAlloc_3215_;
goto v_reusejp_3213_;
}
v_reusejp_3213_:
{
return v___x_3214_;
}
}
}
else
{
lean_object* v_a_3218_; lean_object* v___x_3220_; uint8_t v_isShared_3221_; uint8_t v_isSharedCheck_3225_; 
v_a_3218_ = lean_ctor_get(v___x_3208_, 0);
v_isSharedCheck_3225_ = !lean_is_exclusive(v___x_3208_);
if (v_isSharedCheck_3225_ == 0)
{
v___x_3220_ = v___x_3208_;
v_isShared_3221_ = v_isSharedCheck_3225_;
goto v_resetjp_3219_;
}
else
{
lean_inc(v_a_3218_);
lean_dec(v___x_3208_);
v___x_3220_ = lean_box(0);
v_isShared_3221_ = v_isSharedCheck_3225_;
goto v_resetjp_3219_;
}
v_resetjp_3219_:
{
lean_object* v___x_3223_; 
if (v_isShared_3221_ == 0)
{
v___x_3223_ = v___x_3220_;
goto v_reusejp_3222_;
}
else
{
lean_object* v_reuseFailAlloc_3224_; 
v_reuseFailAlloc_3224_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3224_, 0, v_a_3218_);
v___x_3223_ = v_reuseFailAlloc_3224_;
goto v_reusejp_3222_;
}
v_reusejp_3222_:
{
return v___x_3223_;
}
}
}
}
v___jp_3226_:
{
lean_object* v___x_3227_; lean_object* v___x_3228_; 
v___x_3227_ = l_main___boxed__const__2;
v___x_3228_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3228_, 0, v___x_3227_);
return v___x_3228_;
}
}
}
LEAN_EXPORT lean_object* l_main___boxed(lean_object* v_args_3921_, lean_object* v_a_3922_){
_start:
{
lean_object* v_res_3923_; 
v_res_3923_ = _lean_main(v_args_3921_);
return v_res_3923_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__2(lean_object* v_as_3924_, lean_object* v_as_x27_3925_, lean_object* v_b_3926_, lean_object* v_a_3927_){
_start:
{
lean_object* v___x_3929_; 
v___x_3929_ = l_List_forIn_x27_loop___at___00main_spec__2___redArg(v_as_x27_3925_, v_b_3926_);
return v___x_3929_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__2___boxed(lean_object* v_as_3930_, lean_object* v_as_x27_3931_, lean_object* v_b_3932_, lean_object* v_a_3933_, lean_object* v___y_3934_){
_start:
{
lean_object* v_res_3935_; 
v_res_3935_ = l_List_forIn_x27_loop___at___00main_spec__2(v_as_3930_, v_as_x27_3931_, v_b_3932_, v_a_3933_);
lean_dec(v_as_x27_3931_);
lean_dec(v_as_3930_);
return v_res_3935_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21(lean_object* v___y_3936_, lean_object* v___y_3937_){
_start:
{
lean_object* v___x_3939_; 
v___x_3939_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg(v___y_3937_);
return v___x_3939_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___boxed(lean_object* v___y_3940_, lean_object* v___y_3941_, lean_object* v___y_3942_){
_start:
{
lean_object* v_res_3943_; 
v_res_3943_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21(v___y_3940_, v___y_3941_);
lean_dec(v___y_3941_);
lean_dec_ref(v___y_3940_);
return v_res_3943_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00main_spec__17(lean_object* v_00_u03b2_3944_, lean_object* v_x_3945_, lean_object* v_x_3946_, lean_object* v_x_3947_){
_start:
{
lean_object* v___x_3948_; 
v___x_3948_ = l_Lean_PersistentHashMap_insert___at___00main_spec__17___redArg(v_x_3945_, v_x_3946_, v_x_3947_);
return v___x_3948_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00main_spec__6_spec__9(lean_object* v_00_u03b2_3949_, lean_object* v_a_3950_, lean_object* v_x_3951_){
_start:
{
uint8_t v___x_3952_; 
v___x_3952_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00main_spec__6_spec__9___redArg(v_a_3950_, v_x_3951_);
return v___x_3952_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00main_spec__6_spec__9___boxed(lean_object* v_00_u03b2_3953_, lean_object* v_a_3954_, lean_object* v_x_3955_){
_start:
{
uint8_t v_res_3956_; lean_object* v_r_3957_; 
v_res_3956_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00main_spec__6_spec__9(v_00_u03b2_3953_, v_a_3954_, v_x_3955_);
lean_dec(v_x_3955_);
lean_dec(v_a_3954_);
v_r_3957_ = lean_box(v_res_3956_);
return v_r_3957_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22(lean_object* v_00_u03b2_3958_, lean_object* v_m_3959_, lean_object* v_a_3960_, lean_object* v_fallback_3961_){
_start:
{
lean_object* v___x_3962_; 
v___x_3962_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22___redArg(v_m_3959_, v_a_3960_, v_fallback_3961_);
return v___x_3962_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22___boxed(lean_object* v_00_u03b2_3963_, lean_object* v_m_3964_, lean_object* v_a_3965_, lean_object* v_fallback_3966_){
_start:
{
lean_object* v_res_3967_; 
v_res_3967_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22(v_00_u03b2_3963_, v_m_3964_, v_a_3965_, v_fallback_3966_);
lean_dec(v_fallback_3966_);
lean_dec_ref(v_a_3965_);
lean_dec_ref(v_m_3964_);
return v_res_3967_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23(lean_object* v_00_u03b2_3968_, lean_object* v_m_3969_, lean_object* v_a_3970_, lean_object* v_b_3971_){
_start:
{
lean_object* v___x_3972_; 
v___x_3972_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23___redArg(v_m_3969_, v_a_3970_, v_b_3971_);
return v___x_3972_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26(lean_object* v_n_3973_, lean_object* v_as_3974_, lean_object* v_lo_3975_, lean_object* v_hi_3976_, lean_object* v_w_3977_, lean_object* v_hlo_3978_, lean_object* v_hhi_3979_){
_start:
{
lean_object* v___x_3980_; 
v___x_3980_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26___redArg(v_n_3973_, v_as_3974_, v_lo_3975_, v_hi_3976_);
return v___x_3980_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26___boxed(lean_object* v_n_3981_, lean_object* v_as_3982_, lean_object* v_lo_3983_, lean_object* v_hi_3984_, lean_object* v_w_3985_, lean_object* v_hlo_3986_, lean_object* v_hhi_3987_){
_start:
{
lean_object* v_res_3988_; 
v_res_3988_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26(v_n_3981_, v_as_3982_, v_lo_3983_, v_hi_3984_, v_w_3985_, v_hlo_3986_, v_hhi_3987_);
lean_dec(v_hi_3984_);
lean_dec(v_n_3981_);
return v_res_3988_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38(lean_object* v_00_u03b2_3989_, lean_object* v_x_3990_, size_t v_x_3991_, size_t v_x_3992_, lean_object* v_x_3993_, lean_object* v_x_3994_){
_start:
{
lean_object* v___x_3995_; 
v___x_3995_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38___redArg(v_x_3990_, v_x_3991_, v_x_3992_, v_x_3993_, v_x_3994_);
return v___x_3995_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38___boxed(lean_object* v_00_u03b2_3996_, lean_object* v_x_3997_, lean_object* v_x_3998_, lean_object* v_x_3999_, lean_object* v_x_4000_, lean_object* v_x_4001_){
_start:
{
size_t v_x_43660__boxed_4002_; size_t v_x_43661__boxed_4003_; lean_object* v_res_4004_; 
v_x_43660__boxed_4002_ = lean_unbox_usize(v_x_3998_);
lean_dec(v_x_3998_);
v_x_43661__boxed_4003_ = lean_unbox_usize(v_x_3999_);
lean_dec(v_x_3999_);
v_res_4004_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38(v_00_u03b2_3996_, v_x_3997_, v_x_43660__boxed_4002_, v_x_43661__boxed_4003_, v_x_4000_, v_x_4001_);
return v_res_4004_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22_spec__26(lean_object* v_00_u03b2_4005_, lean_object* v_a_4006_, lean_object* v_fallback_4007_, lean_object* v_x_4008_){
_start:
{
lean_object* v___x_4009_; 
v___x_4009_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22_spec__26___redArg(v_a_4006_, v_fallback_4007_, v_x_4008_);
return v___x_4009_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22_spec__26___boxed(lean_object* v_00_u03b2_4010_, lean_object* v_a_4011_, lean_object* v_fallback_4012_, lean_object* v_x_4013_){
_start:
{
lean_object* v_res_4014_; 
v_res_4014_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22_spec__26(v_00_u03b2_4010_, v_a_4011_, v_fallback_4012_, v_x_4013_);
lean_dec(v_x_4013_);
lean_dec(v_fallback_4012_);
lean_dec_ref(v_a_4011_);
return v_res_4014_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__28(lean_object* v_00_u03b2_4015_, lean_object* v_a_4016_, lean_object* v_x_4017_){
_start:
{
uint8_t v___x_4018_; 
v___x_4018_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__28___redArg(v_a_4016_, v_x_4017_);
return v___x_4018_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__28___boxed(lean_object* v_00_u03b2_4019_, lean_object* v_a_4020_, lean_object* v_x_4021_){
_start:
{
uint8_t v_res_4022_; lean_object* v_r_4023_; 
v_res_4022_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__28(v_00_u03b2_4019_, v_a_4020_, v_x_4021_);
lean_dec(v_x_4021_);
lean_dec_ref(v_a_4020_);
v_r_4023_ = lean_box(v_res_4022_);
return v_r_4023_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29(lean_object* v_00_u03b2_4024_, lean_object* v_data_4025_){
_start:
{
lean_object* v___x_4026_; 
v___x_4026_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29___redArg(v_data_4025_);
return v___x_4026_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__30(lean_object* v_00_u03b2_4027_, lean_object* v_a_4028_, lean_object* v_b_4029_, lean_object* v_x_4030_){
_start:
{
lean_object* v___x_4031_; 
v___x_4031_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__30___redArg(v_a_4028_, v_b_4029_, v_x_4030_);
return v___x_4031_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26_spec__36(lean_object* v_n_4032_, lean_object* v_lo_4033_, lean_object* v_hi_4034_, lean_object* v_hhi_4035_, lean_object* v_pivot_4036_, lean_object* v_as_4037_, lean_object* v_i_4038_, lean_object* v_k_4039_, lean_object* v_ilo_4040_, lean_object* v_ik_4041_, lean_object* v_w_4042_){
_start:
{
lean_object* v___x_4043_; 
v___x_4043_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26_spec__36___redArg(v_hi_4034_, v_pivot_4036_, v_as_4037_, v_i_4038_, v_k_4039_);
return v___x_4043_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26_spec__36___boxed(lean_object* v_n_4044_, lean_object* v_lo_4045_, lean_object* v_hi_4046_, lean_object* v_hhi_4047_, lean_object* v_pivot_4048_, lean_object* v_as_4049_, lean_object* v_i_4050_, lean_object* v_k_4051_, lean_object* v_ilo_4052_, lean_object* v_ik_4053_, lean_object* v_w_4054_){
_start:
{
lean_object* v_res_4055_; 
v_res_4055_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26_spec__36(v_n_4044_, v_lo_4045_, v_hi_4046_, v_hhi_4047_, v_pivot_4048_, v_as_4049_, v_i_4050_, v_k_4051_, v_ilo_4052_, v_ik_4053_, v_w_4054_);
lean_dec_ref(v_pivot_4048_);
lean_dec(v_hi_4046_);
lean_dec(v_lo_4045_);
lean_dec(v_n_4044_);
return v_res_4055_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32_spec__45(lean_object* v_as_4056_, size_t v_sz_4057_, size_t v_i_4058_, lean_object* v_b_4059_, lean_object* v___y_4060_, lean_object* v___y_4061_){
_start:
{
lean_object* v___x_4063_; 
v___x_4063_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32_spec__45___redArg(v_as_4056_, v_sz_4057_, v_i_4058_, v_b_4059_, v___y_4060_);
return v___x_4063_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32_spec__45___boxed(lean_object* v_as_4064_, lean_object* v_sz_4065_, lean_object* v_i_4066_, lean_object* v_b_4067_, lean_object* v___y_4068_, lean_object* v___y_4069_, lean_object* v___y_4070_){
_start:
{
size_t v_sz_boxed_4071_; size_t v_i_boxed_4072_; lean_object* v_res_4073_; 
v_sz_boxed_4071_ = lean_unbox_usize(v_sz_4065_);
lean_dec(v_sz_4065_);
v_i_boxed_4072_ = lean_unbox_usize(v_i_4066_);
lean_dec(v_i_4066_);
v_res_4073_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32_spec__45(v_as_4064_, v_sz_boxed_4071_, v_i_boxed_4072_, v_b_4067_, v___y_4068_, v___y_4069_);
lean_dec(v___y_4069_);
lean_dec_ref(v___y_4068_);
lean_dec_ref(v_as_4064_);
return v_res_4073_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__53(lean_object* v_00_u03b2_4074_, lean_object* v_n_4075_, lean_object* v_k_4076_, lean_object* v_v_4077_){
_start:
{
lean_object* v___x_4078_; 
v___x_4078_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__53___redArg(v_n_4075_, v_k_4076_, v_v_4077_);
return v___x_4078_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__54(lean_object* v_00_u03b2_4079_, size_t v_depth_4080_, lean_object* v_keys_4081_, lean_object* v_vals_4082_, lean_object* v_heq_4083_, lean_object* v_i_4084_, lean_object* v_entries_4085_){
_start:
{
lean_object* v___x_4086_; 
v___x_4086_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__54___redArg(v_depth_4080_, v_keys_4081_, v_vals_4082_, v_i_4084_, v_entries_4085_);
return v___x_4086_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__54___boxed(lean_object* v_00_u03b2_4087_, lean_object* v_depth_4088_, lean_object* v_keys_4089_, lean_object* v_vals_4090_, lean_object* v_heq_4091_, lean_object* v_i_4092_, lean_object* v_entries_4093_){
_start:
{
size_t v_depth_boxed_4094_; lean_object* v_res_4095_; 
v_depth_boxed_4094_ = lean_unbox_usize(v_depth_4088_);
lean_dec(v_depth_4088_);
v_res_4095_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__54(v_00_u03b2_4087_, v_depth_boxed_4094_, v_keys_4089_, v_vals_4090_, v_heq_4091_, v_i_4092_, v_entries_4093_);
lean_dec_ref(v_vals_4090_);
lean_dec_ref(v_keys_4089_);
return v_res_4095_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29_spec__41(lean_object* v_00_u03b2_4096_, lean_object* v_i_4097_, lean_object* v_source_4098_, lean_object* v_target_4099_){
_start:
{
lean_object* v___x_4100_; 
v___x_4100_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29_spec__41___redArg(v_i_4097_, v_source_4098_, v_target_4099_);
return v___x_4100_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33_spec__48(uint8_t v___x_4101_, lean_object* v_as_4102_, size_t v_sz_4103_, size_t v_i_4104_, lean_object* v_b_4105_, lean_object* v___y_4106_, lean_object* v___y_4107_){
_start:
{
lean_object* v___x_4109_; 
v___x_4109_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33_spec__48___redArg(v___x_4101_, v_as_4102_, v_sz_4103_, v_i_4104_, v_b_4105_, v___y_4106_);
return v___x_4109_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33_spec__48___boxed(lean_object* v___x_4110_, lean_object* v_as_4111_, lean_object* v_sz_4112_, lean_object* v_i_4113_, lean_object* v_b_4114_, lean_object* v___y_4115_, lean_object* v___y_4116_, lean_object* v___y_4117_){
_start:
{
uint8_t v___x_43711__boxed_4118_; size_t v_sz_boxed_4119_; size_t v_i_boxed_4120_; lean_object* v_res_4121_; 
v___x_43711__boxed_4118_ = lean_unbox(v___x_4110_);
v_sz_boxed_4119_ = lean_unbox_usize(v_sz_4112_);
lean_dec(v_sz_4112_);
v_i_boxed_4120_ = lean_unbox_usize(v_i_4113_);
lean_dec(v_i_4113_);
v_res_4121_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33_spec__48(v___x_43711__boxed_4118_, v_as_4111_, v_sz_boxed_4119_, v_i_boxed_4120_, v_b_4114_, v___y_4115_, v___y_4116_);
lean_dec(v___y_4116_);
lean_dec_ref(v___y_4115_);
lean_dec_ref(v_as_4111_);
return v_res_4121_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__43_spec__57(lean_object* v_as_4122_, size_t v_sz_4123_, size_t v_i_4124_, lean_object* v_b_4125_, lean_object* v___y_4126_, lean_object* v___y_4127_){
_start:
{
lean_object* v___x_4129_; 
v___x_4129_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__43_spec__57___redArg(v_as_4122_, v_sz_4123_, v_i_4124_, v_b_4125_, v___y_4126_);
return v___x_4129_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__43_spec__57___boxed(lean_object* v_as_4130_, lean_object* v_sz_4131_, lean_object* v_i_4132_, lean_object* v_b_4133_, lean_object* v___y_4134_, lean_object* v___y_4135_, lean_object* v___y_4136_){
_start:
{
size_t v_sz_boxed_4137_; size_t v_i_boxed_4138_; lean_object* v_res_4139_; 
v_sz_boxed_4137_ = lean_unbox_usize(v_sz_4131_);
lean_dec(v_sz_4131_);
v_i_boxed_4138_ = lean_unbox_usize(v_i_4132_);
lean_dec(v_i_4132_);
v_res_4139_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__43_spec__57(v_as_4130_, v_sz_boxed_4137_, v_i_boxed_4138_, v_b_4133_, v___y_4134_, v___y_4135_);
lean_dec(v___y_4135_);
lean_dec_ref(v___y_4134_);
lean_dec_ref(v_as_4130_);
return v_res_4139_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__53_spec__65(lean_object* v_00_u03b2_4140_, lean_object* v_x_4141_, lean_object* v_x_4142_, lean_object* v_x_4143_, lean_object* v_x_4144_){
_start:
{
lean_object* v___x_4145_; 
v___x_4145_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__53_spec__65___redArg(v_x_4141_, v_x_4142_, v_x_4143_, v_x_4144_);
return v___x_4145_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29_spec__41_spec__51(lean_object* v_00_u03b2_4146_, lean_object* v_x_4147_, lean_object* v_x_4148_){
_start:
{
lean_object* v___x_4149_; 
v___x_4149_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29_spec__41_spec__51___redArg(v_x_4147_, v_x_4148_);
return v___x_4149_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56(uint8_t v___x_4150_, lean_object* v_as_4151_, size_t v_sz_4152_, size_t v_i_4153_, lean_object* v_b_4154_, lean_object* v___y_4155_, lean_object* v___y_4156_){
_start:
{
lean_object* v___x_4158_; 
v___x_4158_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56___redArg(v___x_4150_, v_as_4151_, v_sz_4152_, v_i_4153_, v_b_4154_, v___y_4155_);
return v___x_4158_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56___boxed(lean_object* v___x_4159_, lean_object* v_as_4160_, lean_object* v_sz_4161_, lean_object* v_i_4162_, lean_object* v_b_4163_, lean_object* v___y_4164_, lean_object* v___y_4165_, lean_object* v___y_4166_){
_start:
{
uint8_t v___x_43752__boxed_4167_; size_t v_sz_boxed_4168_; size_t v_i_boxed_4169_; lean_object* v_res_4170_; 
v___x_43752__boxed_4167_ = lean_unbox(v___x_4159_);
v_sz_boxed_4168_ = lean_unbox_usize(v_sz_4161_);
lean_dec(v_sz_4161_);
v_i_boxed_4169_ = lean_unbox_usize(v_i_4162_);
lean_dec(v_i_4162_);
v_res_4170_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56(v___x_43752__boxed_4167_, v_as_4160_, v_sz_boxed_4168_, v_i_boxed_4169_, v_b_4163_, v___y_4164_, v___y_4165_);
lean_dec(v___y_4165_);
lean_dec_ref(v___y_4164_);
lean_dec_ref(v_as_4160_);
return v_res_4170_;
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
