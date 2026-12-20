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
uint8_t v___x_38012__boxed_343_; lean_object* v_res_344_; 
v___x_38012__boxed_343_ = lean_unbox(v___x_338_);
v_res_344_ = l_main___elam__0___redArg(v___x_337_, v___x_38012__boxed_343_, v_inst_339_, v_ext_340_, v_env_341_);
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
uint8_t v___x_38092__boxed_364_; lean_object* v_res_365_; 
v___x_38092__boxed_364_ = lean_unbox(v___x_356_);
v_res_365_ = l_main___elam__0(v___x_355_, v___x_38092__boxed_364_, v_00_u03b1_357_, v_00_u03b2_358_, v_00_u03c3_359_, v_inst_360_, v_ext_361_, v_env_362_);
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
lean_object* v___x_370_; lean_object* v___x_20192__overap_371_; lean_object* v___x_372_; 
v___x_370_ = lean_obj_once(&l_panic___at___00main_spec__7___closed__0, &l_panic___at___00main_spec__7___closed__0_once, _init_l_panic___at___00main_spec__7___closed__0);
v___x_20192__overap_371_ = lean_panic_fn_borrowed(v___x_370_, v_msg_368_);
v___x_372_ = lean_apply_1(v___x_20192__overap_371_, lean_box(0));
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
uint8_t v___x_38274__boxed_525_; uint8_t v___y_38275__boxed_526_; uint8_t v___x_38276__boxed_527_; uint8_t v___x_38277__boxed_528_; lean_object* v_res_529_; 
v___x_38274__boxed_525_ = lean_unbox(v___x_517_);
v___y_38275__boxed_526_ = lean_unbox(v___y_519_);
v___x_38276__boxed_527_ = lean_unbox(v___x_520_);
v___x_38277__boxed_528_ = lean_unbox(v___x_521_);
v_res_529_ = l_main___lam__1(v___x_515_, v___x_516_, v___x_38274__boxed_525_, v_importArts_518_, v___y_38275__boxed_526_, v___x_38276__boxed_527_, v___x_38277__boxed_528_, v_name_522_, v___x_523_);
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
uint16_t v___x_38347__boxed_657_; uint8_t v___x_38349__boxed_658_; uint8_t v___x_38360__boxed_659_; uint8_t v___x_38361__boxed_660_; uint8_t v___x_38362__boxed_661_; lean_object* v_res_662_; 
v___x_38347__boxed_657_ = lean_unbox(v___x_639_);
v___x_38349__boxed_658_ = lean_unbox(v___x_642_);
v___x_38360__boxed_659_ = lean_unbox(v___x_653_);
v___x_38361__boxed_660_ = lean_unbox(v___x_654_);
v___x_38362__boxed_661_ = lean_unbox(v___x_655_);
v_res_662_ = l_main___lam__2(v___x_637_, v___x_638_, v___x_38347__boxed_657_, v_name_640_, v_a_641_, v___x_38349__boxed_658_, v___x_643_, v_head_644_, v___x_645_, v___x_646_, v___x_647_, v___x_648_, v___x_649_, v___x_650_, v___x_651_, v___x_652_, v___x_38360__boxed_659_, v___x_38361__boxed_660_, v___x_38362__boxed_661_);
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
size_t v_x_38774__boxed_952_; size_t v_x_38775__boxed_953_; lean_object* v_res_954_; 
v_x_38774__boxed_952_ = lean_unbox_usize(v_x_948_);
lean_dec(v_x_948_);
v_x_38775__boxed_953_ = lean_unbox_usize(v_x_949_);
lean_dec(v_x_949_);
v_res_954_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38___redArg(v_x_947_, v_x_38774__boxed_952_, v_x_38775__boxed_953_, v_x_950_, v_x_951_);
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
lean_object* v_pre_997_; lean_object* v_str_998_; lean_object* v___x_999_; uint8_t v___x_1000_; 
v_pre_997_ = lean_ctor_get(v___x_980_, 0);
v_str_998_ = lean_ctor_get(v___x_980_, 1);
v___x_999_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__18___closed__0));
v___x_1000_ = lean_string_dec_eq(v_str_998_, v___x_999_);
if (v___x_1000_ == 0)
{
lean_inc_ref(v___x_980_);
v___y_982_ = v___x_980_;
goto v___jp_981_;
}
else
{
lean_inc(v_pre_997_);
v___y_982_ = v_pre_997_;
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
lean_object* v___x_985_; uint8_t v_isShared_986_; uint8_t v_isSharedCheck_994_; 
lean_inc(v_snd_978_);
lean_inc(v_fst_977_);
v_isSharedCheck_994_ = !lean_is_exclusive(v_b_970_);
if (v_isSharedCheck_994_ == 0)
{
lean_object* v_unused_995_; lean_object* v_unused_996_; 
v_unused_995_ = lean_ctor_get(v_b_970_, 1);
lean_dec(v_unused_995_);
v_unused_996_ = lean_ctor_get(v_b_970_, 0);
lean_dec(v_unused_996_);
v___x_985_ = v_b_970_;
v_isShared_986_ = v_isSharedCheck_994_;
goto v_resetjp_984_;
}
else
{
lean_dec(v_b_970_);
v___x_985_ = lean_box(0);
v_isShared_986_ = v_isSharedCheck_994_;
goto v_resetjp_984_;
}
v_resetjp_984_:
{
lean_object* v___x_987_; lean_object* v___x_988_; lean_object* v___x_989_; lean_object* v___x_990_; lean_object* v___x_992_; 
lean_inc_n(v___x_979_, 2);
v___x_987_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_987_, 0, v___x_979_);
lean_ctor_set(v___x_987_, 1, v_fst_977_);
v___x_988_ = lean_thunk_get_own(v_snd_978_);
lean_dec(v_snd_978_);
v___x_989_ = l_Lean_PersistentHashMap_insert___at___00main_spec__17___redArg(v___x_988_, v___x_980_, v___x_979_);
v___x_990_ = lean_thunk_pure(v___x_989_);
if (v_isShared_986_ == 0)
{
lean_ctor_set(v___x_985_, 1, v___x_990_);
lean_ctor_set(v___x_985_, 0, v___x_987_);
v___x_992_ = v___x_985_;
goto v_reusejp_991_;
}
else
{
lean_object* v_reuseFailAlloc_993_; 
v_reuseFailAlloc_993_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_993_, 0, v___x_987_);
lean_ctor_set(v_reuseFailAlloc_993_, 1, v___x_990_);
v___x_992_ = v_reuseFailAlloc_993_;
goto v_reusejp_991_;
}
v_reusejp_991_:
{
v___y_972_ = v___x_992_;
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__18___boxed(lean_object* v___y_1001_, lean_object* v_as_1002_, lean_object* v_i_1003_, lean_object* v_stop_1004_, lean_object* v_b_1005_){
_start:
{
size_t v_i_boxed_1006_; size_t v_stop_boxed_1007_; lean_object* v_res_1008_; 
v_i_boxed_1006_ = lean_unbox_usize(v_i_1003_);
lean_dec(v_i_1003_);
v_stop_boxed_1007_ = lean_unbox_usize(v_stop_1004_);
lean_dec(v_stop_1004_);
v_res_1008_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__18(v___y_1001_, v_as_1002_, v_i_boxed_1006_, v_stop_boxed_1007_, v_b_1005_);
lean_dec_ref(v_as_1002_);
return v_res_1008_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__5_spec__7(lean_object* v_o_1009_, lean_object* v_k_1010_, lean_object* v_v_1011_){
_start:
{
lean_object* v_map_1012_; uint8_t v_hasTrace_1013_; lean_object* v___x_1015_; uint8_t v_isShared_1016_; uint8_t v_isSharedCheck_1027_; 
v_map_1012_ = lean_ctor_get(v_o_1009_, 0);
v_hasTrace_1013_ = lean_ctor_get_uint8(v_o_1009_, sizeof(void*)*1);
v_isSharedCheck_1027_ = !lean_is_exclusive(v_o_1009_);
if (v_isSharedCheck_1027_ == 0)
{
v___x_1015_ = v_o_1009_;
v_isShared_1016_ = v_isSharedCheck_1027_;
goto v_resetjp_1014_;
}
else
{
lean_inc(v_map_1012_);
lean_dec(v_o_1009_);
v___x_1015_ = lean_box(0);
v_isShared_1016_ = v_isSharedCheck_1027_;
goto v_resetjp_1014_;
}
v_resetjp_1014_:
{
lean_object* v___x_1017_; lean_object* v___x_1018_; 
v___x_1017_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1017_, 0, v_v_1011_);
lean_inc(v_k_1010_);
v___x_1018_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_1010_, v___x_1017_, v_map_1012_);
if (v_hasTrace_1013_ == 0)
{
lean_object* v___x_1019_; uint8_t v___x_1020_; lean_object* v___x_1022_; 
v___x_1019_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__3_spec__4___closed__1));
v___x_1020_ = l_Lean_Name_isPrefixOf(v___x_1019_, v_k_1010_);
lean_dec(v_k_1010_);
if (v_isShared_1016_ == 0)
{
lean_ctor_set(v___x_1015_, 0, v___x_1018_);
v___x_1022_ = v___x_1015_;
goto v_reusejp_1021_;
}
else
{
lean_object* v_reuseFailAlloc_1023_; 
v_reuseFailAlloc_1023_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1023_, 0, v___x_1018_);
v___x_1022_ = v_reuseFailAlloc_1023_;
goto v_reusejp_1021_;
}
v_reusejp_1021_:
{
lean_ctor_set_uint8(v___x_1022_, sizeof(void*)*1, v___x_1020_);
return v___x_1022_;
}
}
else
{
lean_object* v___x_1025_; 
lean_dec(v_k_1010_);
if (v_isShared_1016_ == 0)
{
lean_ctor_set(v___x_1015_, 0, v___x_1018_);
v___x_1025_ = v___x_1015_;
goto v_reusejp_1024_;
}
else
{
lean_object* v_reuseFailAlloc_1026_; 
v_reuseFailAlloc_1026_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1026_, 0, v___x_1018_);
lean_ctor_set_uint8(v_reuseFailAlloc_1026_, sizeof(void*)*1, v_hasTrace_1013_);
v___x_1025_ = v_reuseFailAlloc_1026_;
goto v_reusejp_1024_;
}
v_reusejp_1024_:
{
return v___x_1025_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00main_spec__5(lean_object* v_opts_1028_, lean_object* v_opt_1029_, lean_object* v_val_1030_){
_start:
{
lean_object* v_name_1031_; lean_object* v___x_1032_; 
v_name_1031_ = lean_ctor_get(v_opt_1029_, 0);
lean_inc(v_name_1031_);
lean_dec_ref(v_opt_1029_);
v___x_1032_ = l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__5_spec__7(v_opts_1028_, v_name_1031_, v_val_1030_);
return v___x_1032_;
}
}
LEAN_EXPORT lean_object* l_IO_eprint___at___00IO_eprintln___at___00main_spec__8_spec__13(lean_object* v_s_1033_){
_start:
{
lean_object* v___x_1035_; lean_object* v_putStr_1036_; lean_object* v___x_1037_; 
v___x_1035_ = lean_get_stderr();
v_putStr_1036_ = lean_ctor_get(v___x_1035_, 4);
lean_inc_ref(v_putStr_1036_);
lean_dec_ref(v___x_1035_);
v___x_1037_ = lean_apply_2(v_putStr_1036_, v_s_1033_, lean_box(0));
return v___x_1037_;
}
}
LEAN_EXPORT lean_object* l_IO_eprint___at___00IO_eprintln___at___00main_spec__8_spec__13___boxed(lean_object* v_s_1038_, lean_object* v_a_1039_){
_start:
{
lean_object* v_res_1040_; 
v_res_1040_ = l_IO_eprint___at___00IO_eprintln___at___00main_spec__8_spec__13(v_s_1038_);
return v_res_1040_;
}
}
LEAN_EXPORT lean_object* l_IO_eprintln___at___00main_spec__8(lean_object* v_s_1041_){
_start:
{
uint32_t v___x_1043_; lean_object* v___x_1044_; lean_object* v___x_1045_; 
v___x_1043_ = 10;
v___x_1044_ = lean_string_push(v_s_1041_, v___x_1043_);
v___x_1045_ = l_IO_eprint___at___00IO_eprintln___at___00main_spec__8_spec__13(v___x_1044_);
return v___x_1045_;
}
}
LEAN_EXPORT lean_object* l_IO_eprintln___at___00main_spec__8___boxed(lean_object* v_s_1046_, lean_object* v_a_1047_){
_start:
{
lean_object* v_res_1048_; 
v_res_1048_ = l_IO_eprintln___at___00main_spec__8(v_s_1046_);
return v_res_1048_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__19(lean_object* v_as_1049_, size_t v_i_1050_, size_t v_stop_1051_, lean_object* v_b_1052_){
_start:
{
uint8_t v___x_1053_; 
v___x_1053_ = lean_usize_dec_eq(v_i_1050_, v_stop_1051_);
if (v___x_1053_ == 0)
{
lean_object* v___x_1054_; lean_object* v_name_1055_; lean_object* v___x_1056_; size_t v___x_1057_; size_t v___x_1058_; 
v___x_1054_ = lean_array_uget_borrowed(v_as_1049_, v_i_1050_);
v_name_1055_ = lean_ctor_get(v___x_1054_, 0);
lean_inc(v_name_1055_);
v___x_1056_ = l_Lean_Compiler_LCNF_setDeclPublic(v_b_1052_, v_name_1055_);
v___x_1057_ = ((size_t)1ULL);
v___x_1058_ = lean_usize_add(v_i_1050_, v___x_1057_);
v_i_1050_ = v___x_1058_;
v_b_1052_ = v___x_1056_;
goto _start;
}
else
{
return v_b_1052_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__19___boxed(lean_object* v_as_1060_, lean_object* v_i_1061_, lean_object* v_stop_1062_, lean_object* v_b_1063_){
_start:
{
size_t v_i_boxed_1064_; size_t v_stop_boxed_1065_; lean_object* v_res_1066_; 
v_i_boxed_1064_ = lean_unbox_usize(v_i_1061_);
lean_dec(v_i_1061_);
v_stop_boxed_1065_ = lean_unbox_usize(v_stop_1062_);
lean_dec(v_stop_1062_);
v_res_1066_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__19(v_as_1060_, v_i_boxed_1064_, v_stop_boxed_1065_, v_b_1063_);
lean_dec_ref(v_as_1060_);
return v_res_1066_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0(uint8_t v_suppressElabErrors_1074_, lean_object* v_x_1075_){
_start:
{
if (lean_obj_tag(v_x_1075_) == 1)
{
lean_object* v_pre_1076_; 
v_pre_1076_ = lean_ctor_get(v_x_1075_, 0);
switch(lean_obj_tag(v_pre_1076_))
{
case 1:
{
lean_object* v_pre_1077_; 
v_pre_1077_ = lean_ctor_get(v_pre_1076_, 0);
switch(lean_obj_tag(v_pre_1077_))
{
case 0:
{
lean_object* v_str_1078_; lean_object* v_str_1079_; lean_object* v___x_1080_; uint8_t v___x_1081_; 
v_str_1078_ = lean_ctor_get(v_x_1075_, 1);
v_str_1079_ = lean_ctor_get(v_pre_1076_, 1);
v___x_1080_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__0));
v___x_1081_ = lean_string_dec_eq(v_str_1079_, v___x_1080_);
if (v___x_1081_ == 0)
{
lean_object* v___x_1082_; uint8_t v___x_1083_; 
v___x_1082_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__1));
v___x_1083_ = lean_string_dec_eq(v_str_1079_, v___x_1082_);
if (v___x_1083_ == 0)
{
return v___x_1083_;
}
else
{
lean_object* v___x_1084_; uint8_t v___x_1085_; 
v___x_1084_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__2));
v___x_1085_ = lean_string_dec_eq(v_str_1078_, v___x_1084_);
if (v___x_1085_ == 0)
{
return v___x_1085_;
}
else
{
return v_suppressElabErrors_1074_;
}
}
}
else
{
lean_object* v___x_1086_; uint8_t v___x_1087_; 
v___x_1086_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__3));
v___x_1087_ = lean_string_dec_eq(v_str_1078_, v___x_1086_);
if (v___x_1087_ == 0)
{
return v___x_1087_;
}
else
{
return v_suppressElabErrors_1074_;
}
}
}
case 1:
{
lean_object* v_pre_1088_; 
v_pre_1088_ = lean_ctor_get(v_pre_1077_, 0);
if (lean_obj_tag(v_pre_1088_) == 0)
{
lean_object* v_str_1089_; lean_object* v_str_1090_; lean_object* v_str_1091_; lean_object* v___x_1092_; uint8_t v___x_1093_; 
v_str_1089_ = lean_ctor_get(v_x_1075_, 1);
v_str_1090_ = lean_ctor_get(v_pre_1076_, 1);
v_str_1091_ = lean_ctor_get(v_pre_1077_, 1);
v___x_1092_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__4));
v___x_1093_ = lean_string_dec_eq(v_str_1091_, v___x_1092_);
if (v___x_1093_ == 0)
{
return v___x_1093_;
}
else
{
lean_object* v___x_1094_; uint8_t v___x_1095_; 
v___x_1094_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__5));
v___x_1095_ = lean_string_dec_eq(v_str_1090_, v___x_1094_);
if (v___x_1095_ == 0)
{
return v___x_1095_;
}
else
{
lean_object* v___x_1096_; uint8_t v___x_1097_; 
v___x_1096_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__6));
v___x_1097_ = lean_string_dec_eq(v_str_1089_, v___x_1096_);
if (v___x_1097_ == 0)
{
return v___x_1097_;
}
else
{
return v_suppressElabErrors_1074_;
}
}
}
}
else
{
uint8_t v___x_1098_; 
v___x_1098_ = 0;
return v___x_1098_;
}
}
default: 
{
uint8_t v___x_1099_; 
v___x_1099_ = 0;
return v___x_1099_;
}
}
}
case 0:
{
lean_object* v_str_1100_; lean_object* v___x_1101_; uint8_t v___x_1102_; 
v_str_1100_ = lean_ctor_get(v_x_1075_, 1);
v___x_1101_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__3_spec__4___closed__0));
v___x_1102_ = lean_string_dec_eq(v_str_1100_, v___x_1101_);
if (v___x_1102_ == 0)
{
return v___x_1102_;
}
else
{
return v_suppressElabErrors_1074_;
}
}
default: 
{
uint8_t v___x_1103_; 
v___x_1103_ = 0;
return v___x_1103_;
}
}
}
else
{
uint8_t v___x_1104_; 
v___x_1104_ = 0;
return v___x_1104_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___boxed(lean_object* v_suppressElabErrors_1105_, lean_object* v_x_1106_){
_start:
{
uint8_t v_suppressElabErrors_boxed_1107_; uint8_t v_res_1108_; lean_object* v_r_1109_; 
v_suppressElabErrors_boxed_1107_ = lean_unbox(v_suppressElabErrors_1105_);
v_res_1108_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0(v_suppressElabErrors_boxed_1107_, v_x_1106_);
lean_dec(v_x_1106_);
v_r_1109_ = lean_box(v_res_1108_);
return v_r_1109_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__20(lean_object* v_opts_1110_, lean_object* v_opt_1111_){
_start:
{
lean_object* v_name_1112_; lean_object* v_defValue_1113_; lean_object* v_map_1114_; lean_object* v___x_1115_; 
v_name_1112_ = lean_ctor_get(v_opt_1111_, 0);
v_defValue_1113_ = lean_ctor_get(v_opt_1111_, 1);
v_map_1114_ = lean_ctor_get(v_opts_1110_, 0);
v___x_1115_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1114_, v_name_1112_);
if (lean_obj_tag(v___x_1115_) == 0)
{
uint8_t v___x_1116_; 
v___x_1116_ = lean_unbox(v_defValue_1113_);
return v___x_1116_;
}
else
{
lean_object* v_val_1117_; 
v_val_1117_ = lean_ctor_get(v___x_1115_, 0);
lean_inc(v_val_1117_);
lean_dec_ref_known(v___x_1115_, 1);
if (lean_obj_tag(v_val_1117_) == 1)
{
uint8_t v_v_1118_; 
v_v_1118_ = lean_ctor_get_uint8(v_val_1117_, 0);
lean_dec_ref_known(v_val_1117_, 0);
return v_v_1118_;
}
else
{
uint8_t v___x_1119_; 
lean_dec(v_val_1117_);
v___x_1119_ = lean_unbox(v_defValue_1113_);
return v___x_1119_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__20___boxed(lean_object* v_opts_1120_, lean_object* v_opt_1121_){
_start:
{
uint8_t v_res_1122_; lean_object* v_r_1123_; 
v_res_1122_ = l_Lean_Option_get___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__20(v_opts_1120_, v_opt_1121_);
lean_dec_ref(v_opt_1121_);
lean_dec_ref(v_opts_1120_);
v_r_1123_ = lean_box(v_res_1122_);
return v_r_1123_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__0(void){
_start:
{
lean_object* v___x_1124_; 
v___x_1124_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1124_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__1(void){
_start:
{
lean_object* v___x_1125_; lean_object* v___x_1126_; 
v___x_1125_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__0);
v___x_1126_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1126_, 0, v___x_1125_);
return v___x_1126_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__2(void){
_start:
{
lean_object* v___x_1127_; lean_object* v___x_1128_; lean_object* v___x_1129_; 
v___x_1127_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__1);
v___x_1128_ = lean_unsigned_to_nat(0u);
v___x_1129_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_1129_, 0, v___x_1128_);
lean_ctor_set(v___x_1129_, 1, v___x_1128_);
lean_ctor_set(v___x_1129_, 2, v___x_1128_);
lean_ctor_set(v___x_1129_, 3, v___x_1128_);
lean_ctor_set(v___x_1129_, 4, v___x_1127_);
lean_ctor_set(v___x_1129_, 5, v___x_1127_);
lean_ctor_set(v___x_1129_, 6, v___x_1127_);
lean_ctor_set(v___x_1129_, 7, v___x_1127_);
lean_ctor_set(v___x_1129_, 8, v___x_1127_);
lean_ctor_set(v___x_1129_, 9, v___x_1127_);
lean_ctor_set(v___x_1129_, 10, v___x_1127_);
return v___x_1129_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__3(void){
_start:
{
lean_object* v___x_1130_; lean_object* v___x_1131_; lean_object* v___x_1132_; 
v___x_1130_ = lean_unsigned_to_nat(32u);
v___x_1131_ = lean_mk_empty_array_with_capacity(v___x_1130_);
v___x_1132_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1132_, 0, v___x_1131_);
return v___x_1132_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__4(void){
_start:
{
size_t v___x_1133_; lean_object* v___x_1134_; lean_object* v___x_1135_; lean_object* v___x_1136_; lean_object* v___x_1137_; lean_object* v___x_1138_; 
v___x_1133_ = ((size_t)5ULL);
v___x_1134_ = lean_unsigned_to_nat(0u);
v___x_1135_ = lean_unsigned_to_nat(32u);
v___x_1136_ = lean_mk_empty_array_with_capacity(v___x_1135_);
v___x_1137_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__3);
v___x_1138_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1138_, 0, v___x_1137_);
lean_ctor_set(v___x_1138_, 1, v___x_1136_);
lean_ctor_set(v___x_1138_, 2, v___x_1134_);
lean_ctor_set(v___x_1138_, 3, v___x_1134_);
lean_ctor_set_usize(v___x_1138_, 4, v___x_1133_);
return v___x_1138_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__5(void){
_start:
{
lean_object* v___x_1139_; lean_object* v___x_1140_; lean_object* v___x_1141_; lean_object* v___x_1142_; 
v___x_1139_ = lean_box(1);
v___x_1140_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__4);
v___x_1141_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__1);
v___x_1142_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1142_, 0, v___x_1141_);
lean_ctor_set(v___x_1142_, 1, v___x_1140_);
lean_ctor_set(v___x_1142_, 2, v___x_1139_);
return v___x_1142_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62(lean_object* v_msgData_1143_, lean_object* v___y_1144_, lean_object* v___y_1145_){
_start:
{
lean_object* v___x_1147_; lean_object* v_toCold_1148_; lean_object* v_env_1149_; lean_object* v_options_1150_; uint8_t v___x_1151_; lean_object* v_env_1152_; lean_object* v___x_1153_; lean_object* v___x_1154_; lean_object* v___x_1155_; lean_object* v___x_1156_; lean_object* v___x_1157_; 
v___x_1147_ = lean_st_ref_get(v___y_1145_);
v_toCold_1148_ = lean_ctor_get(v___y_1144_, 0);
v_env_1149_ = lean_ctor_get(v___x_1147_, 0);
lean_inc_ref(v_env_1149_);
lean_dec(v___x_1147_);
v_options_1150_ = lean_ctor_get(v_toCold_1148_, 2);
v___x_1151_ = 0;
v_env_1152_ = l_Lean_Environment_setRecordingDeps(v_env_1149_, v___x_1151_);
v___x_1153_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__2);
v___x_1154_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__5, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__5);
lean_inc_ref(v_options_1150_);
v___x_1155_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1155_, 0, v_env_1152_);
lean_ctor_set(v___x_1155_, 1, v___x_1153_);
lean_ctor_set(v___x_1155_, 2, v___x_1154_);
lean_ctor_set(v___x_1155_, 3, v_options_1150_);
v___x_1156_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1156_, 0, v___x_1155_);
lean_ctor_set(v___x_1156_, 1, v_msgData_1143_);
v___x_1157_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1157_, 0, v___x_1156_);
return v___x_1157_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___boxed(lean_object* v_msgData_1158_, lean_object* v___y_1159_, lean_object* v___y_1160_, lean_object* v___y_1161_){
_start:
{
lean_object* v_res_1162_; 
v_res_1162_ = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62(v_msgData_1158_, v___y_1159_, v___y_1160_);
lean_dec(v___y_1160_);
lean_dec_ref(v___y_1159_);
return v_res_1162_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49(lean_object* v_ref_1164_, lean_object* v_msgData_1165_, uint8_t v_severity_1166_, uint8_t v_isSilent_1167_, lean_object* v___y_1168_, lean_object* v___y_1169_){
_start:
{
lean_object* v___y_1172_; uint8_t v___y_1173_; lean_object* v___y_1174_; uint8_t v___y_1175_; lean_object* v___y_1176_; lean_object* v___y_1177_; lean_object* v___y_1178_; lean_object* v_toCold_1179_; lean_object* v___y_1180_; lean_object* v___y_1209_; lean_object* v___y_1210_; uint8_t v___y_1211_; uint8_t v___y_1212_; uint8_t v___y_1213_; lean_object* v___y_1214_; lean_object* v___y_1215_; lean_object* v___y_1216_; uint8_t v___y_1236_; lean_object* v___y_1237_; lean_object* v___y_1238_; uint8_t v___y_1239_; uint8_t v___y_1240_; lean_object* v___y_1241_; lean_object* v___y_1242_; uint8_t v___y_1246_; uint8_t v___y_1247_; uint8_t v___x_1257_; uint8_t v___y_1259_; uint8_t v___x_1265_; 
v___x_1257_ = 2;
v___x_1265_ = l_Lean_instBEqMessageSeverity_beq(v_severity_1166_, v___x_1257_);
if (v___x_1265_ == 0)
{
v___y_1259_ = v___x_1265_;
goto v___jp_1258_;
}
else
{
uint8_t v___x_1266_; 
lean_inc_ref(v_msgData_1165_);
v___x_1266_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_1165_);
if (v___x_1266_ == 0)
{
v___y_1259_ = v___x_1266_;
goto v___jp_1258_;
}
else
{
lean_object* v___x_1267_; lean_object* v___x_1268_; 
lean_dec_ref(v_msgData_1165_);
v___x_1267_ = lean_box(0);
v___x_1268_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1268_, 0, v___x_1267_);
return v___x_1268_;
}
}
v___jp_1171_:
{
lean_object* v_currNamespace_1181_; lean_object* v_openDecls_1182_; lean_object* v___x_1183_; lean_object* v___x_1184_; lean_object* v___x_1185_; lean_object* v___x_1186_; lean_object* v_env_1187_; lean_object* v_nextMacroScope_1188_; lean_object* v_ngen_1189_; lean_object* v_auxDeclNGen_1190_; lean_object* v_traceState_1191_; lean_object* v_cache_1192_; lean_object* v_recordedDeps_1193_; lean_object* v_messages_1194_; lean_object* v_infoState_1195_; lean_object* v_snapshotTasks_1196_; lean_object* v___x_1198_; uint8_t v_isShared_1199_; uint8_t v_isSharedCheck_1207_; 
v_currNamespace_1181_ = lean_ctor_get(v_toCold_1179_, 4);
v_openDecls_1182_ = lean_ctor_get(v_toCold_1179_, 5);
lean_inc(v_openDecls_1182_);
lean_inc(v_currNamespace_1181_);
v___x_1183_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1183_, 0, v_currNamespace_1181_);
lean_ctor_set(v___x_1183_, 1, v_openDecls_1182_);
v___x_1184_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1184_, 0, v___x_1183_);
lean_ctor_set(v___x_1184_, 1, v___y_1174_);
lean_inc_ref(v___y_1172_);
lean_inc_ref(v___y_1177_);
v___x_1185_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_1185_, 0, v___y_1177_);
lean_ctor_set(v___x_1185_, 1, v___y_1178_);
lean_ctor_set(v___x_1185_, 2, v___y_1176_);
lean_ctor_set(v___x_1185_, 3, v___y_1172_);
lean_ctor_set(v___x_1185_, 4, v___x_1184_);
lean_ctor_set_uint8(v___x_1185_, sizeof(void*)*5, v___y_1173_);
lean_ctor_set_uint8(v___x_1185_, sizeof(void*)*5 + 1, v___y_1175_);
lean_ctor_set_uint8(v___x_1185_, sizeof(void*)*5 + 2, v_isSilent_1167_);
v___x_1186_ = lean_st_ref_take(v___y_1180_);
v_env_1187_ = lean_ctor_get(v___x_1186_, 0);
v_nextMacroScope_1188_ = lean_ctor_get(v___x_1186_, 1);
v_ngen_1189_ = lean_ctor_get(v___x_1186_, 2);
v_auxDeclNGen_1190_ = lean_ctor_get(v___x_1186_, 3);
v_traceState_1191_ = lean_ctor_get(v___x_1186_, 4);
v_cache_1192_ = lean_ctor_get(v___x_1186_, 5);
v_recordedDeps_1193_ = lean_ctor_get(v___x_1186_, 6);
v_messages_1194_ = lean_ctor_get(v___x_1186_, 7);
v_infoState_1195_ = lean_ctor_get(v___x_1186_, 8);
v_snapshotTasks_1196_ = lean_ctor_get(v___x_1186_, 9);
v_isSharedCheck_1207_ = !lean_is_exclusive(v___x_1186_);
if (v_isSharedCheck_1207_ == 0)
{
v___x_1198_ = v___x_1186_;
v_isShared_1199_ = v_isSharedCheck_1207_;
goto v_resetjp_1197_;
}
else
{
lean_inc(v_snapshotTasks_1196_);
lean_inc(v_infoState_1195_);
lean_inc(v_messages_1194_);
lean_inc(v_recordedDeps_1193_);
lean_inc(v_cache_1192_);
lean_inc(v_traceState_1191_);
lean_inc(v_auxDeclNGen_1190_);
lean_inc(v_ngen_1189_);
lean_inc(v_nextMacroScope_1188_);
lean_inc(v_env_1187_);
lean_dec(v___x_1186_);
v___x_1198_ = lean_box(0);
v_isShared_1199_ = v_isSharedCheck_1207_;
goto v_resetjp_1197_;
}
v_resetjp_1197_:
{
lean_object* v___x_1200_; lean_object* v___x_1201_; lean_object* v___x_1203_; 
v___x_1200_ = lean_box(0);
v___x_1201_ = l_Lean_MessageLog_add(v___x_1185_, v_messages_1194_);
if (v_isShared_1199_ == 0)
{
lean_ctor_set(v___x_1198_, 7, v___x_1201_);
v___x_1203_ = v___x_1198_;
goto v_reusejp_1202_;
}
else
{
lean_object* v_reuseFailAlloc_1206_; 
v_reuseFailAlloc_1206_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1206_, 0, v_env_1187_);
lean_ctor_set(v_reuseFailAlloc_1206_, 1, v_nextMacroScope_1188_);
lean_ctor_set(v_reuseFailAlloc_1206_, 2, v_ngen_1189_);
lean_ctor_set(v_reuseFailAlloc_1206_, 3, v_auxDeclNGen_1190_);
lean_ctor_set(v_reuseFailAlloc_1206_, 4, v_traceState_1191_);
lean_ctor_set(v_reuseFailAlloc_1206_, 5, v_cache_1192_);
lean_ctor_set(v_reuseFailAlloc_1206_, 6, v_recordedDeps_1193_);
lean_ctor_set(v_reuseFailAlloc_1206_, 7, v___x_1201_);
lean_ctor_set(v_reuseFailAlloc_1206_, 8, v_infoState_1195_);
lean_ctor_set(v_reuseFailAlloc_1206_, 9, v_snapshotTasks_1196_);
v___x_1203_ = v_reuseFailAlloc_1206_;
goto v_reusejp_1202_;
}
v_reusejp_1202_:
{
lean_object* v___x_1204_; lean_object* v___x_1205_; 
v___x_1204_ = lean_st_ref_put(v___y_1180_, v___x_1203_);
v___x_1205_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1205_, 0, v___x_1200_);
return v___x_1205_;
}
}
}
v___jp_1208_:
{
lean_object* v_fileName_1217_; lean_object* v_fileMap_1218_; lean_object* v___x_1219_; lean_object* v___x_1220_; lean_object* v_a_1221_; lean_object* v___x_1223_; uint8_t v_isShared_1224_; uint8_t v_isSharedCheck_1234_; 
v_fileName_1217_ = lean_ctor_get(v___y_1214_, 0);
v_fileMap_1218_ = lean_ctor_get(v___y_1214_, 1);
v___x_1219_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_1165_);
v___x_1220_ = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62(v___x_1219_, v___y_1168_, v___y_1169_);
v_a_1221_ = lean_ctor_get(v___x_1220_, 0);
v_isSharedCheck_1234_ = !lean_is_exclusive(v___x_1220_);
if (v_isSharedCheck_1234_ == 0)
{
v___x_1223_ = v___x_1220_;
v_isShared_1224_ = v_isSharedCheck_1234_;
goto v_resetjp_1222_;
}
else
{
lean_inc(v_a_1221_);
lean_dec(v___x_1220_);
v___x_1223_ = lean_box(0);
v_isShared_1224_ = v_isSharedCheck_1234_;
goto v_resetjp_1222_;
}
v_resetjp_1222_:
{
lean_object* v___x_1225_; lean_object* v___x_1226_; lean_object* v___x_1227_; lean_object* v___x_1228_; 
lean_inc_ref_n(v_fileMap_1218_, 2);
v___x_1225_ = l_Lean_FileMap_toPosition(v_fileMap_1218_, v___y_1215_);
lean_dec(v___y_1215_);
v___x_1226_ = l_Lean_FileMap_toPosition(v_fileMap_1218_, v___y_1216_);
lean_dec(v___y_1216_);
v___x_1227_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1227_, 0, v___x_1226_);
v___x_1228_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___closed__0));
if (v___y_1211_ == 0)
{
lean_del_object(v___x_1223_);
lean_dec_ref(v___y_1210_);
v___y_1172_ = v___x_1228_;
v___y_1173_ = v___y_1212_;
v___y_1174_ = v_a_1221_;
v___y_1175_ = v___y_1213_;
v___y_1176_ = v___x_1227_;
v___y_1177_ = v_fileName_1217_;
v___y_1178_ = v___x_1225_;
v_toCold_1179_ = v___y_1209_;
v___y_1180_ = v___y_1169_;
goto v___jp_1171_;
}
else
{
uint8_t v___x_1229_; 
lean_inc(v_a_1221_);
v___x_1229_ = l_Lean_MessageData_hasTag(v___y_1210_, v_a_1221_);
if (v___x_1229_ == 0)
{
lean_object* v___x_1230_; lean_object* v___x_1232_; 
lean_dec_ref_known(v___x_1227_, 1);
lean_dec_ref(v___x_1225_);
lean_dec(v_a_1221_);
v___x_1230_ = lean_box(0);
if (v_isShared_1224_ == 0)
{
lean_ctor_set(v___x_1223_, 0, v___x_1230_);
v___x_1232_ = v___x_1223_;
goto v_reusejp_1231_;
}
else
{
lean_object* v_reuseFailAlloc_1233_; 
v_reuseFailAlloc_1233_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1233_, 0, v___x_1230_);
v___x_1232_ = v_reuseFailAlloc_1233_;
goto v_reusejp_1231_;
}
v_reusejp_1231_:
{
return v___x_1232_;
}
}
else
{
lean_del_object(v___x_1223_);
v___y_1172_ = v___x_1228_;
v___y_1173_ = v___y_1212_;
v___y_1174_ = v_a_1221_;
v___y_1175_ = v___y_1213_;
v___y_1176_ = v___x_1227_;
v___y_1177_ = v_fileName_1217_;
v___y_1178_ = v___x_1225_;
v_toCold_1179_ = v___y_1209_;
v___y_1180_ = v___y_1169_;
goto v___jp_1171_;
}
}
}
}
v___jp_1235_:
{
lean_object* v___x_1243_; 
v___x_1243_ = l_Lean_Syntax_getTailPos_x3f(v___y_1241_, v___y_1239_);
lean_dec(v___y_1241_);
if (lean_obj_tag(v___x_1243_) == 0)
{
lean_inc(v___y_1242_);
v___y_1209_ = v___y_1237_;
v___y_1210_ = v___y_1238_;
v___y_1211_ = v___y_1236_;
v___y_1212_ = v___y_1239_;
v___y_1213_ = v___y_1240_;
v___y_1214_ = v___y_1237_;
v___y_1215_ = v___y_1242_;
v___y_1216_ = v___y_1242_;
goto v___jp_1208_;
}
else
{
lean_object* v_val_1244_; 
v_val_1244_ = lean_ctor_get(v___x_1243_, 0);
lean_inc(v_val_1244_);
lean_dec_ref_known(v___x_1243_, 1);
v___y_1209_ = v___y_1237_;
v___y_1210_ = v___y_1238_;
v___y_1211_ = v___y_1236_;
v___y_1212_ = v___y_1239_;
v___y_1213_ = v___y_1240_;
v___y_1214_ = v___y_1237_;
v___y_1215_ = v___y_1242_;
v___y_1216_ = v_val_1244_;
goto v___jp_1208_;
}
}
v___jp_1245_:
{
lean_object* v_toCold_1248_; lean_object* v_ref_1249_; uint8_t v_suppressElabErrors_1250_; lean_object* v___x_1251_; lean_object* v___f_1252_; lean_object* v_ref_1253_; lean_object* v___x_1254_; 
v_toCold_1248_ = lean_ctor_get(v___y_1168_, 0);
v_ref_1249_ = lean_ctor_get(v___y_1168_, 2);
v_suppressElabErrors_1250_ = lean_ctor_get_uint8(v___y_1168_, sizeof(void*)*3 + 2);
v___x_1251_ = lean_box(v_suppressElabErrors_1250_);
v___f_1252_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1252_, 0, v___x_1251_);
v_ref_1253_ = l_Lean_replaceRef(v_ref_1164_, v_ref_1249_);
v___x_1254_ = l_Lean_Syntax_getPos_x3f(v_ref_1253_, v___y_1246_);
if (lean_obj_tag(v___x_1254_) == 0)
{
lean_object* v___x_1255_; 
v___x_1255_ = lean_unsigned_to_nat(0u);
v___y_1236_ = v_suppressElabErrors_1250_;
v___y_1237_ = v_toCold_1248_;
v___y_1238_ = v___f_1252_;
v___y_1239_ = v___y_1246_;
v___y_1240_ = v___y_1247_;
v___y_1241_ = v_ref_1253_;
v___y_1242_ = v___x_1255_;
goto v___jp_1235_;
}
else
{
lean_object* v_val_1256_; 
v_val_1256_ = lean_ctor_get(v___x_1254_, 0);
lean_inc(v_val_1256_);
lean_dec_ref_known(v___x_1254_, 1);
v___y_1236_ = v_suppressElabErrors_1250_;
v___y_1237_ = v_toCold_1248_;
v___y_1238_ = v___f_1252_;
v___y_1239_ = v___y_1246_;
v___y_1240_ = v___y_1247_;
v___y_1241_ = v_ref_1253_;
v___y_1242_ = v_val_1256_;
goto v___jp_1235_;
}
}
v___jp_1258_:
{
uint8_t v___x_1260_; uint8_t v___x_1261_; 
v___x_1260_ = 1;
v___x_1261_ = l_Lean_instBEqMessageSeverity_beq(v_severity_1166_, v___x_1260_);
if (v___x_1261_ == 0)
{
v___y_1246_ = v___y_1259_;
v___y_1247_ = v_severity_1166_;
goto v___jp_1245_;
}
else
{
lean_object* v___x_1262_; lean_object* v___x_1263_; uint8_t v___x_1264_; 
v___x_1262_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1168_);
v___x_1263_ = l_Lean_warningAsError;
v___x_1264_ = l_Lean_Option_get___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__20(v___x_1262_, v___x_1263_);
lean_dec_ref(v___x_1262_);
if (v___x_1264_ == 0)
{
v___y_1246_ = v___y_1259_;
v___y_1247_ = v_severity_1166_;
goto v___jp_1245_;
}
else
{
v___y_1246_ = v___y_1259_;
v___y_1247_ = v___x_1257_;
goto v___jp_1245_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___boxed(lean_object* v_ref_1269_, lean_object* v_msgData_1270_, lean_object* v_severity_1271_, lean_object* v_isSilent_1272_, lean_object* v___y_1273_, lean_object* v___y_1274_, lean_object* v___y_1275_){
_start:
{
uint8_t v_severity_boxed_1276_; uint8_t v_isSilent_boxed_1277_; lean_object* v_res_1278_; 
v_severity_boxed_1276_ = lean_unbox(v_severity_1271_);
v_isSilent_boxed_1277_ = lean_unbox(v_isSilent_1272_);
v_res_1278_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49(v_ref_1269_, v_msgData_1270_, v_severity_boxed_1276_, v_isSilent_boxed_1277_, v___y_1273_, v___y_1274_);
lean_dec(v___y_1274_);
lean_dec_ref(v___y_1273_);
lean_dec(v_ref_1269_);
return v_res_1278_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35(lean_object* v_msgData_1279_, uint8_t v_severity_1280_, uint8_t v_isSilent_1281_, lean_object* v___y_1282_, lean_object* v___y_1283_){
_start:
{
lean_object* v_ref_1285_; lean_object* v___x_1286_; 
v_ref_1285_ = lean_ctor_get(v___y_1282_, 2);
v___x_1286_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49(v_ref_1285_, v_msgData_1279_, v_severity_1280_, v_isSilent_1281_, v___y_1282_, v___y_1283_);
return v___x_1286_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35___boxed(lean_object* v_msgData_1287_, lean_object* v_severity_1288_, lean_object* v_isSilent_1289_, lean_object* v___y_1290_, lean_object* v___y_1291_, lean_object* v___y_1292_){
_start:
{
uint8_t v_severity_boxed_1293_; uint8_t v_isSilent_boxed_1294_; lean_object* v_res_1295_; 
v_severity_boxed_1293_ = lean_unbox(v_severity_1288_);
v_isSilent_boxed_1294_ = lean_unbox(v_isSilent_1289_);
v_res_1295_ = l_Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35(v_msgData_1287_, v_severity_boxed_1293_, v_isSilent_boxed_1294_, v___y_1290_, v___y_1291_);
lean_dec(v___y_1291_);
lean_dec_ref(v___y_1290_);
return v_res_1295_;
}
}
LEAN_EXPORT lean_object* l_Lean_logError___at___00main_spec__15(lean_object* v_msgData_1296_, lean_object* v___y_1297_, lean_object* v___y_1298_){
_start:
{
uint8_t v___x_1300_; uint8_t v___x_1301_; lean_object* v___x_1302_; 
v___x_1300_ = 2;
v___x_1301_ = 0;
v___x_1302_ = l_Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35(v_msgData_1296_, v___x_1300_, v___x_1301_, v___y_1297_, v___y_1298_);
return v___x_1302_;
}
}
LEAN_EXPORT lean_object* l_Lean_logError___at___00main_spec__15___boxed(lean_object* v_msgData_1303_, lean_object* v___y_1304_, lean_object* v___y_1305_, lean_object* v___y_1306_){
_start:
{
lean_object* v_res_1307_; 
v_res_1307_ = l_Lean_logError___at___00main_spec__15(v_msgData_1303_, v___y_1304_, v___y_1305_);
lean_dec(v___y_1305_);
lean_dec_ref(v___y_1304_);
return v_res_1307_;
}
}
LEAN_EXPORT lean_object* l_IO_print___at___00IO_println___at___00main_spec__1_spec__1(lean_object* v_s_1308_){
_start:
{
lean_object* v___x_1310_; lean_object* v_putStr_1311_; lean_object* v___x_1312_; 
v___x_1310_ = lean_get_stdout();
v_putStr_1311_ = lean_ctor_get(v___x_1310_, 4);
lean_inc_ref(v_putStr_1311_);
lean_dec_ref(v___x_1310_);
v___x_1312_ = lean_apply_2(v_putStr_1311_, v_s_1308_, lean_box(0));
return v___x_1312_;
}
}
LEAN_EXPORT lean_object* l_IO_print___at___00IO_println___at___00main_spec__1_spec__1___boxed(lean_object* v_s_1313_, lean_object* v_a_1314_){
_start:
{
lean_object* v_res_1315_; 
v_res_1315_ = l_IO_print___at___00IO_println___at___00main_spec__1_spec__1(v_s_1313_);
return v_res_1315_;
}
}
LEAN_EXPORT lean_object* l_IO_println___at___00main_spec__1(lean_object* v_s_1316_){
_start:
{
uint32_t v___x_1318_; lean_object* v___x_1319_; lean_object* v___x_1320_; 
v___x_1318_ = 10;
v___x_1319_ = lean_string_push(v_s_1316_, v___x_1318_);
v___x_1320_ = l_IO_print___at___00IO_println___at___00main_spec__1_spec__1(v___x_1319_);
return v___x_1320_;
}
}
LEAN_EXPORT lean_object* l_IO_println___at___00main_spec__1___boxed(lean_object* v_s_1321_, lean_object* v_a_1322_){
_start:
{
lean_object* v_res_1323_; 
v_res_1323_ = l_IO_println___at___00main_spec__1(v_s_1321_);
return v_res_1323_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18_spec__33(lean_object* v_as_1327_, size_t v_sz_1328_, size_t v_i_1329_, lean_object* v_b_1330_){
_start:
{
uint8_t v___x_1332_; 
v___x_1332_ = lean_usize_dec_lt(v_i_1329_, v_sz_1328_);
if (v___x_1332_ == 0)
{
lean_object* v___x_1333_; 
v___x_1333_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1333_, 0, v_b_1330_);
return v___x_1333_;
}
else
{
uint8_t v___x_1334_; lean_object* v_a_1335_; lean_object* v___x_1336_; lean_object* v___x_1337_; 
lean_dec_ref(v_b_1330_);
v___x_1334_ = 0;
v_a_1335_ = lean_array_uget_borrowed(v_as_1327_, v_i_1329_);
lean_inc(v_a_1335_);
v___x_1336_ = l_Lean_Message_toString(v_a_1335_, v___x_1334_);
v___x_1337_ = l_IO_eprintln___at___00main_spec__8(v___x_1336_);
if (lean_obj_tag(v___x_1337_) == 0)
{
lean_object* v___x_1338_; size_t v___x_1339_; size_t v___x_1340_; 
lean_dec_ref_known(v___x_1337_, 1);
v___x_1338_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18_spec__33___closed__0));
v___x_1339_ = ((size_t)1ULL);
v___x_1340_ = lean_usize_add(v_i_1329_, v___x_1339_);
v_i_1329_ = v___x_1340_;
v_b_1330_ = v___x_1338_;
goto _start;
}
else
{
lean_object* v_a_1342_; lean_object* v___x_1344_; uint8_t v_isShared_1345_; uint8_t v_isSharedCheck_1349_; 
v_a_1342_ = lean_ctor_get(v___x_1337_, 0);
v_isSharedCheck_1349_ = !lean_is_exclusive(v___x_1337_);
if (v_isSharedCheck_1349_ == 0)
{
v___x_1344_ = v___x_1337_;
v_isShared_1345_ = v_isSharedCheck_1349_;
goto v_resetjp_1343_;
}
else
{
lean_inc(v_a_1342_);
lean_dec(v___x_1337_);
v___x_1344_ = lean_box(0);
v_isShared_1345_ = v_isSharedCheck_1349_;
goto v_resetjp_1343_;
}
v_resetjp_1343_:
{
lean_object* v___x_1347_; 
if (v_isShared_1345_ == 0)
{
v___x_1347_ = v___x_1344_;
goto v_reusejp_1346_;
}
else
{
lean_object* v_reuseFailAlloc_1348_; 
v_reuseFailAlloc_1348_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1348_, 0, v_a_1342_);
v___x_1347_ = v_reuseFailAlloc_1348_;
goto v_reusejp_1346_;
}
v_reusejp_1346_:
{
return v___x_1347_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18_spec__33___boxed(lean_object* v_as_1350_, lean_object* v_sz_1351_, lean_object* v_i_1352_, lean_object* v_b_1353_, lean_object* v___y_1354_){
_start:
{
size_t v_sz_boxed_1355_; size_t v_i_boxed_1356_; lean_object* v_res_1357_; 
v_sz_boxed_1355_ = lean_unbox_usize(v_sz_1351_);
lean_dec(v_sz_1351_);
v_i_boxed_1356_ = lean_unbox_usize(v_i_1352_);
lean_dec(v_i_1352_);
v_res_1357_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18_spec__33(v_as_1350_, v_sz_boxed_1355_, v_i_boxed_1356_, v_b_1353_);
lean_dec_ref(v_as_1350_);
return v_res_1357_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18(lean_object* v_as_1358_, size_t v_sz_1359_, size_t v_i_1360_, lean_object* v_b_1361_){
_start:
{
uint8_t v___x_1363_; 
v___x_1363_ = lean_usize_dec_lt(v_i_1360_, v_sz_1359_);
if (v___x_1363_ == 0)
{
lean_object* v___x_1364_; 
v___x_1364_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1364_, 0, v_b_1361_);
return v___x_1364_;
}
else
{
uint8_t v___x_1365_; lean_object* v_a_1366_; lean_object* v___x_1367_; lean_object* v___x_1368_; 
lean_dec_ref(v_b_1361_);
v___x_1365_ = 0;
v_a_1366_ = lean_array_uget_borrowed(v_as_1358_, v_i_1360_);
lean_inc(v_a_1366_);
v___x_1367_ = l_Lean_Message_toString(v_a_1366_, v___x_1365_);
v___x_1368_ = l_IO_eprintln___at___00main_spec__8(v___x_1367_);
if (lean_obj_tag(v___x_1368_) == 0)
{
lean_object* v___x_1369_; size_t v___x_1370_; size_t v___x_1371_; lean_object* v___x_1372_; 
lean_dec_ref_known(v___x_1368_, 1);
v___x_1369_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18_spec__33___closed__0));
v___x_1370_ = ((size_t)1ULL);
v___x_1371_ = lean_usize_add(v_i_1360_, v___x_1370_);
v___x_1372_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18_spec__33(v_as_1358_, v_sz_1359_, v___x_1371_, v___x_1369_);
return v___x_1372_;
}
else
{
lean_object* v_a_1373_; lean_object* v___x_1375_; uint8_t v_isShared_1376_; uint8_t v_isSharedCheck_1380_; 
v_a_1373_ = lean_ctor_get(v___x_1368_, 0);
v_isSharedCheck_1380_ = !lean_is_exclusive(v___x_1368_);
if (v_isSharedCheck_1380_ == 0)
{
v___x_1375_ = v___x_1368_;
v_isShared_1376_ = v_isSharedCheck_1380_;
goto v_resetjp_1374_;
}
else
{
lean_inc(v_a_1373_);
lean_dec(v___x_1368_);
v___x_1375_ = lean_box(0);
v_isShared_1376_ = v_isSharedCheck_1380_;
goto v_resetjp_1374_;
}
v_resetjp_1374_:
{
lean_object* v___x_1378_; 
if (v_isShared_1376_ == 0)
{
v___x_1378_ = v___x_1375_;
goto v_reusejp_1377_;
}
else
{
lean_object* v_reuseFailAlloc_1379_; 
v_reuseFailAlloc_1379_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1379_, 0, v_a_1373_);
v___x_1378_ = v_reuseFailAlloc_1379_;
goto v_reusejp_1377_;
}
v_reusejp_1377_:
{
return v___x_1378_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18___boxed(lean_object* v_as_1381_, lean_object* v_sz_1382_, lean_object* v_i_1383_, lean_object* v_b_1384_, lean_object* v___y_1385_){
_start:
{
size_t v_sz_boxed_1386_; size_t v_i_boxed_1387_; lean_object* v_res_1388_; 
v_sz_boxed_1386_ = lean_unbox_usize(v_sz_1382_);
lean_dec(v_sz_1382_);
v_i_boxed_1387_ = lean_unbox_usize(v_i_1383_);
lean_dec(v_i_1383_);
v_res_1388_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18(v_as_1381_, v_sz_boxed_1386_, v_i_boxed_1387_, v_b_1384_);
lean_dec_ref(v_as_1381_);
return v_res_1388_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15(lean_object* v_init_1389_, lean_object* v_n_1390_, lean_object* v_b_1391_){
_start:
{
if (lean_obj_tag(v_n_1390_) == 0)
{
lean_object* v_cs_1393_; lean_object* v___x_1394_; lean_object* v___x_1395_; size_t v_sz_1396_; size_t v___x_1397_; lean_object* v___x_1398_; 
v_cs_1393_ = lean_ctor_get(v_n_1390_, 0);
v___x_1394_ = lean_box(0);
v___x_1395_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1395_, 0, v___x_1394_);
lean_ctor_set(v___x_1395_, 1, v_b_1391_);
v_sz_1396_ = lean_array_size(v_cs_1393_);
v___x_1397_ = ((size_t)0ULL);
v___x_1398_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__17(v_init_1389_, v_cs_1393_, v_sz_1396_, v___x_1397_, v___x_1395_);
if (lean_obj_tag(v___x_1398_) == 0)
{
lean_object* v_a_1399_; lean_object* v___x_1401_; uint8_t v_isShared_1402_; uint8_t v_isSharedCheck_1413_; 
v_a_1399_ = lean_ctor_get(v___x_1398_, 0);
v_isSharedCheck_1413_ = !lean_is_exclusive(v___x_1398_);
if (v_isSharedCheck_1413_ == 0)
{
v___x_1401_ = v___x_1398_;
v_isShared_1402_ = v_isSharedCheck_1413_;
goto v_resetjp_1400_;
}
else
{
lean_inc(v_a_1399_);
lean_dec(v___x_1398_);
v___x_1401_ = lean_box(0);
v_isShared_1402_ = v_isSharedCheck_1413_;
goto v_resetjp_1400_;
}
v_resetjp_1400_:
{
lean_object* v_fst_1403_; 
v_fst_1403_ = lean_ctor_get(v_a_1399_, 0);
if (lean_obj_tag(v_fst_1403_) == 0)
{
lean_object* v_snd_1404_; lean_object* v___x_1405_; lean_object* v___x_1407_; 
v_snd_1404_ = lean_ctor_get(v_a_1399_, 1);
lean_inc(v_snd_1404_);
lean_dec(v_a_1399_);
v___x_1405_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1405_, 0, v_snd_1404_);
if (v_isShared_1402_ == 0)
{
lean_ctor_set(v___x_1401_, 0, v___x_1405_);
v___x_1407_ = v___x_1401_;
goto v_reusejp_1406_;
}
else
{
lean_object* v_reuseFailAlloc_1408_; 
v_reuseFailAlloc_1408_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1408_, 0, v___x_1405_);
v___x_1407_ = v_reuseFailAlloc_1408_;
goto v_reusejp_1406_;
}
v_reusejp_1406_:
{
return v___x_1407_;
}
}
else
{
lean_object* v_val_1409_; lean_object* v___x_1411_; 
lean_inc_ref(v_fst_1403_);
lean_dec(v_a_1399_);
v_val_1409_ = lean_ctor_get(v_fst_1403_, 0);
lean_inc(v_val_1409_);
lean_dec_ref_known(v_fst_1403_, 1);
if (v_isShared_1402_ == 0)
{
lean_ctor_set(v___x_1401_, 0, v_val_1409_);
v___x_1411_ = v___x_1401_;
goto v_reusejp_1410_;
}
else
{
lean_object* v_reuseFailAlloc_1412_; 
v_reuseFailAlloc_1412_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1412_, 0, v_val_1409_);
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
lean_object* v_a_1414_; lean_object* v___x_1416_; uint8_t v_isShared_1417_; uint8_t v_isSharedCheck_1421_; 
v_a_1414_ = lean_ctor_get(v___x_1398_, 0);
v_isSharedCheck_1421_ = !lean_is_exclusive(v___x_1398_);
if (v_isSharedCheck_1421_ == 0)
{
v___x_1416_ = v___x_1398_;
v_isShared_1417_ = v_isSharedCheck_1421_;
goto v_resetjp_1415_;
}
else
{
lean_inc(v_a_1414_);
lean_dec(v___x_1398_);
v___x_1416_ = lean_box(0);
v_isShared_1417_ = v_isSharedCheck_1421_;
goto v_resetjp_1415_;
}
v_resetjp_1415_:
{
lean_object* v___x_1419_; 
if (v_isShared_1417_ == 0)
{
v___x_1419_ = v___x_1416_;
goto v_reusejp_1418_;
}
else
{
lean_object* v_reuseFailAlloc_1420_; 
v_reuseFailAlloc_1420_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1420_, 0, v_a_1414_);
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
else
{
lean_object* v_vs_1422_; lean_object* v___x_1423_; lean_object* v___x_1424_; size_t v_sz_1425_; size_t v___x_1426_; lean_object* v___x_1427_; 
v_vs_1422_ = lean_ctor_get(v_n_1390_, 0);
v___x_1423_ = lean_box(0);
v___x_1424_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1424_, 0, v___x_1423_);
lean_ctor_set(v___x_1424_, 1, v_b_1391_);
v_sz_1425_ = lean_array_size(v_vs_1422_);
v___x_1426_ = ((size_t)0ULL);
v___x_1427_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18(v_vs_1422_, v_sz_1425_, v___x_1426_, v___x_1424_);
if (lean_obj_tag(v___x_1427_) == 0)
{
lean_object* v_a_1428_; lean_object* v___x_1430_; uint8_t v_isShared_1431_; uint8_t v_isSharedCheck_1442_; 
v_a_1428_ = lean_ctor_get(v___x_1427_, 0);
v_isSharedCheck_1442_ = !lean_is_exclusive(v___x_1427_);
if (v_isSharedCheck_1442_ == 0)
{
v___x_1430_ = v___x_1427_;
v_isShared_1431_ = v_isSharedCheck_1442_;
goto v_resetjp_1429_;
}
else
{
lean_inc(v_a_1428_);
lean_dec(v___x_1427_);
v___x_1430_ = lean_box(0);
v_isShared_1431_ = v_isSharedCheck_1442_;
goto v_resetjp_1429_;
}
v_resetjp_1429_:
{
lean_object* v_fst_1432_; 
v_fst_1432_ = lean_ctor_get(v_a_1428_, 0);
if (lean_obj_tag(v_fst_1432_) == 0)
{
lean_object* v_snd_1433_; lean_object* v___x_1434_; lean_object* v___x_1436_; 
v_snd_1433_ = lean_ctor_get(v_a_1428_, 1);
lean_inc(v_snd_1433_);
lean_dec(v_a_1428_);
v___x_1434_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1434_, 0, v_snd_1433_);
if (v_isShared_1431_ == 0)
{
lean_ctor_set(v___x_1430_, 0, v___x_1434_);
v___x_1436_ = v___x_1430_;
goto v_reusejp_1435_;
}
else
{
lean_object* v_reuseFailAlloc_1437_; 
v_reuseFailAlloc_1437_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1437_, 0, v___x_1434_);
v___x_1436_ = v_reuseFailAlloc_1437_;
goto v_reusejp_1435_;
}
v_reusejp_1435_:
{
return v___x_1436_;
}
}
else
{
lean_object* v_val_1438_; lean_object* v___x_1440_; 
lean_inc_ref(v_fst_1432_);
lean_dec(v_a_1428_);
v_val_1438_ = lean_ctor_get(v_fst_1432_, 0);
lean_inc(v_val_1438_);
lean_dec_ref_known(v_fst_1432_, 1);
if (v_isShared_1431_ == 0)
{
lean_ctor_set(v___x_1430_, 0, v_val_1438_);
v___x_1440_ = v___x_1430_;
goto v_reusejp_1439_;
}
else
{
lean_object* v_reuseFailAlloc_1441_; 
v_reuseFailAlloc_1441_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1441_, 0, v_val_1438_);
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
lean_object* v_a_1443_; lean_object* v___x_1445_; uint8_t v_isShared_1446_; uint8_t v_isSharedCheck_1450_; 
v_a_1443_ = lean_ctor_get(v___x_1427_, 0);
v_isSharedCheck_1450_ = !lean_is_exclusive(v___x_1427_);
if (v_isSharedCheck_1450_ == 0)
{
v___x_1445_ = v___x_1427_;
v_isShared_1446_ = v_isSharedCheck_1450_;
goto v_resetjp_1444_;
}
else
{
lean_inc(v_a_1443_);
lean_dec(v___x_1427_);
v___x_1445_ = lean_box(0);
v_isShared_1446_ = v_isSharedCheck_1450_;
goto v_resetjp_1444_;
}
v_resetjp_1444_:
{
lean_object* v___x_1448_; 
if (v_isShared_1446_ == 0)
{
v___x_1448_ = v___x_1445_;
goto v_reusejp_1447_;
}
else
{
lean_object* v_reuseFailAlloc_1449_; 
v_reuseFailAlloc_1449_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1449_, 0, v_a_1443_);
v___x_1448_ = v_reuseFailAlloc_1449_;
goto v_reusejp_1447_;
}
v_reusejp_1447_:
{
return v___x_1448_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__17(lean_object* v_init_1451_, lean_object* v_as_1452_, size_t v_sz_1453_, size_t v_i_1454_, lean_object* v_b_1455_){
_start:
{
uint8_t v___x_1457_; 
v___x_1457_ = lean_usize_dec_lt(v_i_1454_, v_sz_1453_);
if (v___x_1457_ == 0)
{
lean_object* v___x_1458_; 
v___x_1458_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1458_, 0, v_b_1455_);
return v___x_1458_;
}
else
{
lean_object* v_snd_1459_; lean_object* v___x_1461_; uint8_t v_isShared_1462_; uint8_t v_isSharedCheck_1493_; 
v_snd_1459_ = lean_ctor_get(v_b_1455_, 1);
v_isSharedCheck_1493_ = !lean_is_exclusive(v_b_1455_);
if (v_isSharedCheck_1493_ == 0)
{
lean_object* v_unused_1494_; 
v_unused_1494_ = lean_ctor_get(v_b_1455_, 0);
lean_dec(v_unused_1494_);
v___x_1461_ = v_b_1455_;
v_isShared_1462_ = v_isSharedCheck_1493_;
goto v_resetjp_1460_;
}
else
{
lean_inc(v_snd_1459_);
lean_dec(v_b_1455_);
v___x_1461_ = lean_box(0);
v_isShared_1462_ = v_isSharedCheck_1493_;
goto v_resetjp_1460_;
}
v_resetjp_1460_:
{
lean_object* v___x_1463_; lean_object* v_a_1464_; lean_object* v___x_1465_; 
v___x_1463_ = lean_box(0);
v_a_1464_ = lean_array_uget_borrowed(v_as_1452_, v_i_1454_);
lean_inc(v_snd_1459_);
v___x_1465_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15(v_init_1451_, v_a_1464_, v_snd_1459_);
if (lean_obj_tag(v___x_1465_) == 0)
{
lean_object* v_a_1466_; lean_object* v___x_1468_; uint8_t v_isShared_1469_; uint8_t v_isSharedCheck_1484_; 
v_a_1466_ = lean_ctor_get(v___x_1465_, 0);
v_isSharedCheck_1484_ = !lean_is_exclusive(v___x_1465_);
if (v_isSharedCheck_1484_ == 0)
{
v___x_1468_ = v___x_1465_;
v_isShared_1469_ = v_isSharedCheck_1484_;
goto v_resetjp_1467_;
}
else
{
lean_inc(v_a_1466_);
lean_dec(v___x_1465_);
v___x_1468_ = lean_box(0);
v_isShared_1469_ = v_isSharedCheck_1484_;
goto v_resetjp_1467_;
}
v_resetjp_1467_:
{
if (lean_obj_tag(v_a_1466_) == 0)
{
lean_object* v___x_1470_; lean_object* v___x_1472_; 
v___x_1470_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1470_, 0, v_a_1466_);
if (v_isShared_1462_ == 0)
{
lean_ctor_set(v___x_1461_, 0, v___x_1470_);
v___x_1472_ = v___x_1461_;
goto v_reusejp_1471_;
}
else
{
lean_object* v_reuseFailAlloc_1476_; 
v_reuseFailAlloc_1476_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1476_, 0, v___x_1470_);
lean_ctor_set(v_reuseFailAlloc_1476_, 1, v_snd_1459_);
v___x_1472_ = v_reuseFailAlloc_1476_;
goto v_reusejp_1471_;
}
v_reusejp_1471_:
{
lean_object* v___x_1474_; 
if (v_isShared_1469_ == 0)
{
lean_ctor_set(v___x_1468_, 0, v___x_1472_);
v___x_1474_ = v___x_1468_;
goto v_reusejp_1473_;
}
else
{
lean_object* v_reuseFailAlloc_1475_; 
v_reuseFailAlloc_1475_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1475_, 0, v___x_1472_);
v___x_1474_ = v_reuseFailAlloc_1475_;
goto v_reusejp_1473_;
}
v_reusejp_1473_:
{
return v___x_1474_;
}
}
}
else
{
lean_object* v_a_1477_; lean_object* v___x_1479_; 
lean_del_object(v___x_1468_);
lean_dec(v_snd_1459_);
v_a_1477_ = lean_ctor_get(v_a_1466_, 0);
lean_inc(v_a_1477_);
lean_dec_ref_known(v_a_1466_, 1);
if (v_isShared_1462_ == 0)
{
lean_ctor_set(v___x_1461_, 1, v_a_1477_);
lean_ctor_set(v___x_1461_, 0, v___x_1463_);
v___x_1479_ = v___x_1461_;
goto v_reusejp_1478_;
}
else
{
lean_object* v_reuseFailAlloc_1483_; 
v_reuseFailAlloc_1483_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1483_, 0, v___x_1463_);
lean_ctor_set(v_reuseFailAlloc_1483_, 1, v_a_1477_);
v___x_1479_ = v_reuseFailAlloc_1483_;
goto v_reusejp_1478_;
}
v_reusejp_1478_:
{
size_t v___x_1480_; size_t v___x_1481_; 
v___x_1480_ = ((size_t)1ULL);
v___x_1481_ = lean_usize_add(v_i_1454_, v___x_1480_);
v_i_1454_ = v___x_1481_;
v_b_1455_ = v___x_1479_;
goto _start;
}
}
}
}
else
{
lean_object* v_a_1485_; lean_object* v___x_1487_; uint8_t v_isShared_1488_; uint8_t v_isSharedCheck_1492_; 
lean_del_object(v___x_1461_);
lean_dec(v_snd_1459_);
v_a_1485_ = lean_ctor_get(v___x_1465_, 0);
v_isSharedCheck_1492_ = !lean_is_exclusive(v___x_1465_);
if (v_isSharedCheck_1492_ == 0)
{
v___x_1487_ = v___x_1465_;
v_isShared_1488_ = v_isSharedCheck_1492_;
goto v_resetjp_1486_;
}
else
{
lean_inc(v_a_1485_);
lean_dec(v___x_1465_);
v___x_1487_ = lean_box(0);
v_isShared_1488_ = v_isSharedCheck_1492_;
goto v_resetjp_1486_;
}
v_resetjp_1486_:
{
lean_object* v___x_1490_; 
if (v_isShared_1488_ == 0)
{
v___x_1490_ = v___x_1487_;
goto v_reusejp_1489_;
}
else
{
lean_object* v_reuseFailAlloc_1491_; 
v_reuseFailAlloc_1491_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1491_, 0, v_a_1485_);
v___x_1490_ = v_reuseFailAlloc_1491_;
goto v_reusejp_1489_;
}
v_reusejp_1489_:
{
return v___x_1490_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__17___boxed(lean_object* v_init_1495_, lean_object* v_as_1496_, lean_object* v_sz_1497_, lean_object* v_i_1498_, lean_object* v_b_1499_, lean_object* v___y_1500_){
_start:
{
size_t v_sz_boxed_1501_; size_t v_i_boxed_1502_; lean_object* v_res_1503_; 
v_sz_boxed_1501_ = lean_unbox_usize(v_sz_1497_);
lean_dec(v_sz_1497_);
v_i_boxed_1502_ = lean_unbox_usize(v_i_1498_);
lean_dec(v_i_1498_);
v_res_1503_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__17(v_init_1495_, v_as_1496_, v_sz_boxed_1501_, v_i_boxed_1502_, v_b_1499_);
lean_dec_ref(v_as_1496_);
return v_res_1503_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15___boxed(lean_object* v_init_1504_, lean_object* v_n_1505_, lean_object* v_b_1506_, lean_object* v___y_1507_){
_start:
{
lean_object* v_res_1508_; 
v_res_1508_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15(v_init_1504_, v_n_1505_, v_b_1506_);
lean_dec_ref(v_n_1505_);
return v_res_1508_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16_spec__20(lean_object* v_as_1512_, size_t v_sz_1513_, size_t v_i_1514_, lean_object* v_b_1515_){
_start:
{
uint8_t v___x_1517_; 
v___x_1517_ = lean_usize_dec_lt(v_i_1514_, v_sz_1513_);
if (v___x_1517_ == 0)
{
lean_object* v___x_1518_; 
v___x_1518_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1518_, 0, v_b_1515_);
return v___x_1518_;
}
else
{
uint8_t v___x_1519_; lean_object* v_a_1520_; lean_object* v___x_1521_; lean_object* v___x_1522_; 
lean_dec_ref(v_b_1515_);
v___x_1519_ = 0;
v_a_1520_ = lean_array_uget_borrowed(v_as_1512_, v_i_1514_);
lean_inc(v_a_1520_);
v___x_1521_ = l_Lean_Message_toString(v_a_1520_, v___x_1519_);
v___x_1522_ = l_IO_eprintln___at___00main_spec__8(v___x_1521_);
if (lean_obj_tag(v___x_1522_) == 0)
{
lean_object* v___x_1523_; size_t v___x_1524_; size_t v___x_1525_; 
lean_dec_ref_known(v___x_1522_, 1);
v___x_1523_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16_spec__20___closed__0));
v___x_1524_ = ((size_t)1ULL);
v___x_1525_ = lean_usize_add(v_i_1514_, v___x_1524_);
v_i_1514_ = v___x_1525_;
v_b_1515_ = v___x_1523_;
goto _start;
}
else
{
lean_object* v_a_1527_; lean_object* v___x_1529_; uint8_t v_isShared_1530_; uint8_t v_isSharedCheck_1534_; 
v_a_1527_ = lean_ctor_get(v___x_1522_, 0);
v_isSharedCheck_1534_ = !lean_is_exclusive(v___x_1522_);
if (v_isSharedCheck_1534_ == 0)
{
v___x_1529_ = v___x_1522_;
v_isShared_1530_ = v_isSharedCheck_1534_;
goto v_resetjp_1528_;
}
else
{
lean_inc(v_a_1527_);
lean_dec(v___x_1522_);
v___x_1529_ = lean_box(0);
v_isShared_1530_ = v_isSharedCheck_1534_;
goto v_resetjp_1528_;
}
v_resetjp_1528_:
{
lean_object* v___x_1532_; 
if (v_isShared_1530_ == 0)
{
v___x_1532_ = v___x_1529_;
goto v_reusejp_1531_;
}
else
{
lean_object* v_reuseFailAlloc_1533_; 
v_reuseFailAlloc_1533_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1533_, 0, v_a_1527_);
v___x_1532_ = v_reuseFailAlloc_1533_;
goto v_reusejp_1531_;
}
v_reusejp_1531_:
{
return v___x_1532_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16_spec__20___boxed(lean_object* v_as_1535_, lean_object* v_sz_1536_, lean_object* v_i_1537_, lean_object* v_b_1538_, lean_object* v___y_1539_){
_start:
{
size_t v_sz_boxed_1540_; size_t v_i_boxed_1541_; lean_object* v_res_1542_; 
v_sz_boxed_1540_ = lean_unbox_usize(v_sz_1536_);
lean_dec(v_sz_1536_);
v_i_boxed_1541_ = lean_unbox_usize(v_i_1537_);
lean_dec(v_i_1537_);
v_res_1542_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16_spec__20(v_as_1535_, v_sz_boxed_1540_, v_i_boxed_1541_, v_b_1538_);
lean_dec_ref(v_as_1535_);
return v_res_1542_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16(lean_object* v_as_1543_, size_t v_sz_1544_, size_t v_i_1545_, lean_object* v_b_1546_){
_start:
{
uint8_t v___x_1548_; 
v___x_1548_ = lean_usize_dec_lt(v_i_1545_, v_sz_1544_);
if (v___x_1548_ == 0)
{
lean_object* v___x_1549_; 
v___x_1549_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1549_, 0, v_b_1546_);
return v___x_1549_;
}
else
{
uint8_t v___x_1550_; lean_object* v_a_1551_; lean_object* v___x_1552_; lean_object* v___x_1553_; 
lean_dec_ref(v_b_1546_);
v___x_1550_ = 0;
v_a_1551_ = lean_array_uget_borrowed(v_as_1543_, v_i_1545_);
lean_inc(v_a_1551_);
v___x_1552_ = l_Lean_Message_toString(v_a_1551_, v___x_1550_);
v___x_1553_ = l_IO_eprintln___at___00main_spec__8(v___x_1552_);
if (lean_obj_tag(v___x_1553_) == 0)
{
lean_object* v___x_1554_; size_t v___x_1555_; size_t v___x_1556_; lean_object* v___x_1557_; 
lean_dec_ref_known(v___x_1553_, 1);
v___x_1554_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16_spec__20___closed__0));
v___x_1555_ = ((size_t)1ULL);
v___x_1556_ = lean_usize_add(v_i_1545_, v___x_1555_);
v___x_1557_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16_spec__20(v_as_1543_, v_sz_1544_, v___x_1556_, v___x_1554_);
return v___x_1557_;
}
else
{
lean_object* v_a_1558_; lean_object* v___x_1560_; uint8_t v_isShared_1561_; uint8_t v_isSharedCheck_1565_; 
v_a_1558_ = lean_ctor_get(v___x_1553_, 0);
v_isSharedCheck_1565_ = !lean_is_exclusive(v___x_1553_);
if (v_isSharedCheck_1565_ == 0)
{
v___x_1560_ = v___x_1553_;
v_isShared_1561_ = v_isSharedCheck_1565_;
goto v_resetjp_1559_;
}
else
{
lean_inc(v_a_1558_);
lean_dec(v___x_1553_);
v___x_1560_ = lean_box(0);
v_isShared_1561_ = v_isSharedCheck_1565_;
goto v_resetjp_1559_;
}
v_resetjp_1559_:
{
lean_object* v___x_1563_; 
if (v_isShared_1561_ == 0)
{
v___x_1563_ = v___x_1560_;
goto v_reusejp_1562_;
}
else
{
lean_object* v_reuseFailAlloc_1564_; 
v_reuseFailAlloc_1564_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1564_, 0, v_a_1558_);
v___x_1563_ = v_reuseFailAlloc_1564_;
goto v_reusejp_1562_;
}
v_reusejp_1562_:
{
return v___x_1563_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16___boxed(lean_object* v_as_1566_, lean_object* v_sz_1567_, lean_object* v_i_1568_, lean_object* v_b_1569_, lean_object* v___y_1570_){
_start:
{
size_t v_sz_boxed_1571_; size_t v_i_boxed_1572_; lean_object* v_res_1573_; 
v_sz_boxed_1571_ = lean_unbox_usize(v_sz_1567_);
lean_dec(v_sz_1567_);
v_i_boxed_1572_ = lean_unbox_usize(v_i_1568_);
lean_dec(v_i_1568_);
v_res_1573_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16(v_as_1566_, v_sz_boxed_1571_, v_i_boxed_1572_, v_b_1569_);
lean_dec_ref(v_as_1566_);
return v_res_1573_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00main_spec__9(lean_object* v_t_1574_, lean_object* v_init_1575_){
_start:
{
lean_object* v_root_1577_; lean_object* v_tail_1578_; lean_object* v___x_1579_; 
v_root_1577_ = lean_ctor_get(v_t_1574_, 0);
v_tail_1578_ = lean_ctor_get(v_t_1574_, 1);
v___x_1579_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15(v_init_1575_, v_root_1577_, v_init_1575_);
if (lean_obj_tag(v___x_1579_) == 0)
{
lean_object* v_a_1580_; lean_object* v___x_1582_; uint8_t v_isShared_1583_; uint8_t v_isSharedCheck_1616_; 
v_a_1580_ = lean_ctor_get(v___x_1579_, 0);
v_isSharedCheck_1616_ = !lean_is_exclusive(v___x_1579_);
if (v_isSharedCheck_1616_ == 0)
{
v___x_1582_ = v___x_1579_;
v_isShared_1583_ = v_isSharedCheck_1616_;
goto v_resetjp_1581_;
}
else
{
lean_inc(v_a_1580_);
lean_dec(v___x_1579_);
v___x_1582_ = lean_box(0);
v_isShared_1583_ = v_isSharedCheck_1616_;
goto v_resetjp_1581_;
}
v_resetjp_1581_:
{
if (lean_obj_tag(v_a_1580_) == 0)
{
lean_object* v_a_1584_; lean_object* v___x_1586_; 
v_a_1584_ = lean_ctor_get(v_a_1580_, 0);
lean_inc(v_a_1584_);
lean_dec_ref_known(v_a_1580_, 1);
if (v_isShared_1583_ == 0)
{
lean_ctor_set(v___x_1582_, 0, v_a_1584_);
v___x_1586_ = v___x_1582_;
goto v_reusejp_1585_;
}
else
{
lean_object* v_reuseFailAlloc_1587_; 
v_reuseFailAlloc_1587_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1587_, 0, v_a_1584_);
v___x_1586_ = v_reuseFailAlloc_1587_;
goto v_reusejp_1585_;
}
v_reusejp_1585_:
{
return v___x_1586_;
}
}
else
{
lean_object* v_a_1588_; lean_object* v___x_1589_; lean_object* v___x_1590_; size_t v_sz_1591_; size_t v___x_1592_; lean_object* v___x_1593_; 
lean_del_object(v___x_1582_);
v_a_1588_ = lean_ctor_get(v_a_1580_, 0);
lean_inc(v_a_1588_);
lean_dec_ref_known(v_a_1580_, 1);
v___x_1589_ = lean_box(0);
v___x_1590_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1590_, 0, v___x_1589_);
lean_ctor_set(v___x_1590_, 1, v_a_1588_);
v_sz_1591_ = lean_array_size(v_tail_1578_);
v___x_1592_ = ((size_t)0ULL);
v___x_1593_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16(v_tail_1578_, v_sz_1591_, v___x_1592_, v___x_1590_);
if (lean_obj_tag(v___x_1593_) == 0)
{
lean_object* v_a_1594_; lean_object* v___x_1596_; uint8_t v_isShared_1597_; uint8_t v_isSharedCheck_1607_; 
v_a_1594_ = lean_ctor_get(v___x_1593_, 0);
v_isSharedCheck_1607_ = !lean_is_exclusive(v___x_1593_);
if (v_isSharedCheck_1607_ == 0)
{
v___x_1596_ = v___x_1593_;
v_isShared_1597_ = v_isSharedCheck_1607_;
goto v_resetjp_1595_;
}
else
{
lean_inc(v_a_1594_);
lean_dec(v___x_1593_);
v___x_1596_ = lean_box(0);
v_isShared_1597_ = v_isSharedCheck_1607_;
goto v_resetjp_1595_;
}
v_resetjp_1595_:
{
lean_object* v_fst_1598_; 
v_fst_1598_ = lean_ctor_get(v_a_1594_, 0);
if (lean_obj_tag(v_fst_1598_) == 0)
{
lean_object* v_snd_1599_; lean_object* v___x_1601_; 
v_snd_1599_ = lean_ctor_get(v_a_1594_, 1);
lean_inc(v_snd_1599_);
lean_dec(v_a_1594_);
if (v_isShared_1597_ == 0)
{
lean_ctor_set(v___x_1596_, 0, v_snd_1599_);
v___x_1601_ = v___x_1596_;
goto v_reusejp_1600_;
}
else
{
lean_object* v_reuseFailAlloc_1602_; 
v_reuseFailAlloc_1602_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1602_, 0, v_snd_1599_);
v___x_1601_ = v_reuseFailAlloc_1602_;
goto v_reusejp_1600_;
}
v_reusejp_1600_:
{
return v___x_1601_;
}
}
else
{
lean_object* v_val_1603_; lean_object* v___x_1605_; 
lean_inc_ref(v_fst_1598_);
lean_dec(v_a_1594_);
v_val_1603_ = lean_ctor_get(v_fst_1598_, 0);
lean_inc(v_val_1603_);
lean_dec_ref_known(v_fst_1598_, 1);
if (v_isShared_1597_ == 0)
{
lean_ctor_set(v___x_1596_, 0, v_val_1603_);
v___x_1605_ = v___x_1596_;
goto v_reusejp_1604_;
}
else
{
lean_object* v_reuseFailAlloc_1606_; 
v_reuseFailAlloc_1606_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1606_, 0, v_val_1603_);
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
lean_object* v_a_1608_; lean_object* v___x_1610_; uint8_t v_isShared_1611_; uint8_t v_isSharedCheck_1615_; 
v_a_1608_ = lean_ctor_get(v___x_1593_, 0);
v_isSharedCheck_1615_ = !lean_is_exclusive(v___x_1593_);
if (v_isSharedCheck_1615_ == 0)
{
v___x_1610_ = v___x_1593_;
v_isShared_1611_ = v_isSharedCheck_1615_;
goto v_resetjp_1609_;
}
else
{
lean_inc(v_a_1608_);
lean_dec(v___x_1593_);
v___x_1610_ = lean_box(0);
v_isShared_1611_ = v_isSharedCheck_1615_;
goto v_resetjp_1609_;
}
v_resetjp_1609_:
{
lean_object* v___x_1613_; 
if (v_isShared_1611_ == 0)
{
v___x_1613_ = v___x_1610_;
goto v_reusejp_1612_;
}
else
{
lean_object* v_reuseFailAlloc_1614_; 
v_reuseFailAlloc_1614_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1614_, 0, v_a_1608_);
v___x_1613_ = v_reuseFailAlloc_1614_;
goto v_reusejp_1612_;
}
v_reusejp_1612_:
{
return v___x_1613_;
}
}
}
}
}
}
else
{
lean_object* v_a_1617_; lean_object* v___x_1619_; uint8_t v_isShared_1620_; uint8_t v_isSharedCheck_1624_; 
v_a_1617_ = lean_ctor_get(v___x_1579_, 0);
v_isSharedCheck_1624_ = !lean_is_exclusive(v___x_1579_);
if (v_isSharedCheck_1624_ == 0)
{
v___x_1619_ = v___x_1579_;
v_isShared_1620_ = v_isSharedCheck_1624_;
goto v_resetjp_1618_;
}
else
{
lean_inc(v_a_1617_);
lean_dec(v___x_1579_);
v___x_1619_ = lean_box(0);
v_isShared_1620_ = v_isSharedCheck_1624_;
goto v_resetjp_1618_;
}
v_resetjp_1618_:
{
lean_object* v___x_1622_; 
if (v_isShared_1620_ == 0)
{
v___x_1622_ = v___x_1619_;
goto v_reusejp_1621_;
}
else
{
lean_object* v_reuseFailAlloc_1623_; 
v_reuseFailAlloc_1623_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1623_, 0, v_a_1617_);
v___x_1622_ = v_reuseFailAlloc_1623_;
goto v_reusejp_1621_;
}
v_reusejp_1621_:
{
return v___x_1622_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00main_spec__9___boxed(lean_object* v_t_1625_, lean_object* v_init_1626_, lean_object* v___y_1627_){
_start:
{
lean_object* v_res_1628_; 
v_res_1628_ = l_Lean_PersistentArray_forIn___at___00main_spec__9(v_t_1625_, v_init_1626_);
lean_dec_ref(v_t_1625_);
return v_res_1628_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32_spec__45___redArg(lean_object* v_as_1629_, size_t v_sz_1630_, size_t v_i_1631_, lean_object* v_b_1632_, lean_object* v___y_1633_){
_start:
{
uint8_t v___x_1635_; 
v___x_1635_ = lean_usize_dec_lt(v_i_1631_, v_sz_1630_);
if (v___x_1635_ == 0)
{
lean_object* v___x_1636_; 
v___x_1636_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1636_, 0, v_b_1632_);
return v___x_1636_;
}
else
{
uint8_t v___x_1637_; lean_object* v_a_1638_; lean_object* v___x_1639_; lean_object* v_ref_1640_; lean_object* v___x_1641_; 
lean_dec_ref(v_b_1632_);
v___x_1637_ = 0;
v_a_1638_ = lean_array_uget_borrowed(v_as_1629_, v_i_1631_);
lean_inc(v_a_1638_);
v___x_1639_ = l_Lean_Message_toString(v_a_1638_, v___x_1637_);
v_ref_1640_ = lean_ctor_get(v___y_1633_, 2);
v___x_1641_ = l_IO_eprintln___at___00main_spec__8(v___x_1639_);
if (lean_obj_tag(v___x_1641_) == 0)
{
lean_object* v___x_1642_; size_t v___x_1643_; size_t v___x_1644_; 
lean_dec_ref_known(v___x_1641_, 1);
v___x_1642_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16_spec__20___closed__0));
v___x_1643_ = ((size_t)1ULL);
v___x_1644_ = lean_usize_add(v_i_1631_, v___x_1643_);
v_i_1631_ = v___x_1644_;
v_b_1632_ = v___x_1642_;
goto _start;
}
else
{
lean_object* v_a_1646_; lean_object* v___x_1648_; uint8_t v_isShared_1649_; uint8_t v_isSharedCheck_1657_; 
v_a_1646_ = lean_ctor_get(v___x_1641_, 0);
v_isSharedCheck_1657_ = !lean_is_exclusive(v___x_1641_);
if (v_isSharedCheck_1657_ == 0)
{
v___x_1648_ = v___x_1641_;
v_isShared_1649_ = v_isSharedCheck_1657_;
goto v_resetjp_1647_;
}
else
{
lean_inc(v_a_1646_);
lean_dec(v___x_1641_);
v___x_1648_ = lean_box(0);
v_isShared_1649_ = v_isSharedCheck_1657_;
goto v_resetjp_1647_;
}
v_resetjp_1647_:
{
lean_object* v___x_1650_; lean_object* v___x_1651_; lean_object* v___x_1652_; lean_object* v___x_1653_; lean_object* v___x_1655_; 
v___x_1650_ = lean_io_error_to_string(v_a_1646_);
v___x_1651_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1651_, 0, v___x_1650_);
v___x_1652_ = l_Lean_MessageData_ofFormat(v___x_1651_);
lean_inc(v_ref_1640_);
v___x_1653_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1653_, 0, v_ref_1640_);
lean_ctor_set(v___x_1653_, 1, v___x_1652_);
if (v_isShared_1649_ == 0)
{
lean_ctor_set(v___x_1648_, 0, v___x_1653_);
v___x_1655_ = v___x_1648_;
goto v_reusejp_1654_;
}
else
{
lean_object* v_reuseFailAlloc_1656_; 
v_reuseFailAlloc_1656_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1656_, 0, v___x_1653_);
v___x_1655_ = v_reuseFailAlloc_1656_;
goto v_reusejp_1654_;
}
v_reusejp_1654_:
{
return v___x_1655_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32_spec__45___redArg___boxed(lean_object* v_as_1658_, lean_object* v_sz_1659_, lean_object* v_i_1660_, lean_object* v_b_1661_, lean_object* v___y_1662_, lean_object* v___y_1663_){
_start:
{
size_t v_sz_boxed_1664_; size_t v_i_boxed_1665_; lean_object* v_res_1666_; 
v_sz_boxed_1664_ = lean_unbox_usize(v_sz_1659_);
lean_dec(v_sz_1659_);
v_i_boxed_1665_ = lean_unbox_usize(v_i_1660_);
lean_dec(v_i_1660_);
v_res_1666_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32_spec__45___redArg(v_as_1658_, v_sz_boxed_1664_, v_i_boxed_1665_, v_b_1661_, v___y_1662_);
lean_dec_ref(v___y_1662_);
lean_dec_ref(v_as_1658_);
return v_res_1666_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32(lean_object* v_as_1667_, size_t v_sz_1668_, size_t v_i_1669_, lean_object* v_b_1670_, lean_object* v___y_1671_, lean_object* v___y_1672_){
_start:
{
uint8_t v___x_1674_; 
v___x_1674_ = lean_usize_dec_lt(v_i_1669_, v_sz_1668_);
if (v___x_1674_ == 0)
{
lean_object* v___x_1675_; 
v___x_1675_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1675_, 0, v_b_1670_);
return v___x_1675_;
}
else
{
uint8_t v___x_1676_; lean_object* v_a_1677_; lean_object* v___x_1678_; lean_object* v_ref_1679_; lean_object* v___x_1680_; 
lean_dec_ref(v_b_1670_);
v___x_1676_ = 0;
v_a_1677_ = lean_array_uget_borrowed(v_as_1667_, v_i_1669_);
lean_inc(v_a_1677_);
v___x_1678_ = l_Lean_Message_toString(v_a_1677_, v___x_1676_);
v_ref_1679_ = lean_ctor_get(v___y_1671_, 2);
v___x_1680_ = l_IO_eprintln___at___00main_spec__8(v___x_1678_);
if (lean_obj_tag(v___x_1680_) == 0)
{
lean_object* v___x_1681_; size_t v___x_1682_; size_t v___x_1683_; lean_object* v___x_1684_; 
lean_dec_ref_known(v___x_1680_, 1);
v___x_1681_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__16_spec__20___closed__0));
v___x_1682_ = ((size_t)1ULL);
v___x_1683_ = lean_usize_add(v_i_1669_, v___x_1682_);
v___x_1684_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32_spec__45___redArg(v_as_1667_, v_sz_1668_, v___x_1683_, v___x_1681_, v___y_1671_);
return v___x_1684_;
}
else
{
lean_object* v_a_1685_; lean_object* v___x_1687_; uint8_t v_isShared_1688_; uint8_t v_isSharedCheck_1696_; 
v_a_1685_ = lean_ctor_get(v___x_1680_, 0);
v_isSharedCheck_1696_ = !lean_is_exclusive(v___x_1680_);
if (v_isSharedCheck_1696_ == 0)
{
v___x_1687_ = v___x_1680_;
v_isShared_1688_ = v_isSharedCheck_1696_;
goto v_resetjp_1686_;
}
else
{
lean_inc(v_a_1685_);
lean_dec(v___x_1680_);
v___x_1687_ = lean_box(0);
v_isShared_1688_ = v_isSharedCheck_1696_;
goto v_resetjp_1686_;
}
v_resetjp_1686_:
{
lean_object* v___x_1689_; lean_object* v___x_1690_; lean_object* v___x_1691_; lean_object* v___x_1692_; lean_object* v___x_1694_; 
v___x_1689_ = lean_io_error_to_string(v_a_1685_);
v___x_1690_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1690_, 0, v___x_1689_);
v___x_1691_ = l_Lean_MessageData_ofFormat(v___x_1690_);
lean_inc(v_ref_1679_);
v___x_1692_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1692_, 0, v_ref_1679_);
lean_ctor_set(v___x_1692_, 1, v___x_1691_);
if (v_isShared_1688_ == 0)
{
lean_ctor_set(v___x_1687_, 0, v___x_1692_);
v___x_1694_ = v___x_1687_;
goto v_reusejp_1693_;
}
else
{
lean_object* v_reuseFailAlloc_1695_; 
v_reuseFailAlloc_1695_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1695_, 0, v___x_1692_);
v___x_1694_ = v_reuseFailAlloc_1695_;
goto v_reusejp_1693_;
}
v_reusejp_1693_:
{
return v___x_1694_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32___boxed(lean_object* v_as_1697_, lean_object* v_sz_1698_, lean_object* v_i_1699_, lean_object* v_b_1700_, lean_object* v___y_1701_, lean_object* v___y_1702_, lean_object* v___y_1703_){
_start:
{
size_t v_sz_boxed_1704_; size_t v_i_boxed_1705_; lean_object* v_res_1706_; 
v_sz_boxed_1704_ = lean_unbox_usize(v_sz_1698_);
lean_dec(v_sz_1698_);
v_i_boxed_1705_ = lean_unbox_usize(v_i_1699_);
lean_dec(v_i_1699_);
v_res_1706_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32(v_as_1697_, v_sz_boxed_1704_, v_i_boxed_1705_, v_b_1700_, v___y_1701_, v___y_1702_);
lean_dec(v___y_1702_);
lean_dec_ref(v___y_1701_);
lean_dec_ref(v_as_1697_);
return v_res_1706_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__43_spec__57___redArg(lean_object* v_as_1707_, size_t v_sz_1708_, size_t v_i_1709_, lean_object* v_b_1710_, lean_object* v___y_1711_){
_start:
{
uint8_t v___x_1713_; 
v___x_1713_ = lean_usize_dec_lt(v_i_1709_, v_sz_1708_);
if (v___x_1713_ == 0)
{
lean_object* v___x_1714_; 
v___x_1714_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1714_, 0, v_b_1710_);
return v___x_1714_;
}
else
{
uint8_t v___x_1715_; lean_object* v_a_1716_; lean_object* v___x_1717_; lean_object* v_ref_1718_; lean_object* v___x_1719_; 
lean_dec_ref(v_b_1710_);
v___x_1715_ = 0;
v_a_1716_ = lean_array_uget_borrowed(v_as_1707_, v_i_1709_);
lean_inc(v_a_1716_);
v___x_1717_ = l_Lean_Message_toString(v_a_1716_, v___x_1715_);
v_ref_1718_ = lean_ctor_get(v___y_1711_, 2);
v___x_1719_ = l_IO_eprintln___at___00main_spec__8(v___x_1717_);
if (lean_obj_tag(v___x_1719_) == 0)
{
lean_object* v___x_1720_; size_t v___x_1721_; size_t v___x_1722_; 
lean_dec_ref_known(v___x_1719_, 1);
v___x_1720_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18_spec__33___closed__0));
v___x_1721_ = ((size_t)1ULL);
v___x_1722_ = lean_usize_add(v_i_1709_, v___x_1721_);
v_i_1709_ = v___x_1722_;
v_b_1710_ = v___x_1720_;
goto _start;
}
else
{
lean_object* v_a_1724_; lean_object* v___x_1726_; uint8_t v_isShared_1727_; uint8_t v_isSharedCheck_1735_; 
v_a_1724_ = lean_ctor_get(v___x_1719_, 0);
v_isSharedCheck_1735_ = !lean_is_exclusive(v___x_1719_);
if (v_isSharedCheck_1735_ == 0)
{
v___x_1726_ = v___x_1719_;
v_isShared_1727_ = v_isSharedCheck_1735_;
goto v_resetjp_1725_;
}
else
{
lean_inc(v_a_1724_);
lean_dec(v___x_1719_);
v___x_1726_ = lean_box(0);
v_isShared_1727_ = v_isSharedCheck_1735_;
goto v_resetjp_1725_;
}
v_resetjp_1725_:
{
lean_object* v___x_1728_; lean_object* v___x_1729_; lean_object* v___x_1730_; lean_object* v___x_1731_; lean_object* v___x_1733_; 
v___x_1728_ = lean_io_error_to_string(v_a_1724_);
v___x_1729_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1729_, 0, v___x_1728_);
v___x_1730_ = l_Lean_MessageData_ofFormat(v___x_1729_);
lean_inc(v_ref_1718_);
v___x_1731_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1731_, 0, v_ref_1718_);
lean_ctor_set(v___x_1731_, 1, v___x_1730_);
if (v_isShared_1727_ == 0)
{
lean_ctor_set(v___x_1726_, 0, v___x_1731_);
v___x_1733_ = v___x_1726_;
goto v_reusejp_1732_;
}
else
{
lean_object* v_reuseFailAlloc_1734_; 
v_reuseFailAlloc_1734_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1734_, 0, v___x_1731_);
v___x_1733_ = v_reuseFailAlloc_1734_;
goto v_reusejp_1732_;
}
v_reusejp_1732_:
{
return v___x_1733_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__43_spec__57___redArg___boxed(lean_object* v_as_1736_, lean_object* v_sz_1737_, lean_object* v_i_1738_, lean_object* v_b_1739_, lean_object* v___y_1740_, lean_object* v___y_1741_){
_start:
{
size_t v_sz_boxed_1742_; size_t v_i_boxed_1743_; lean_object* v_res_1744_; 
v_sz_boxed_1742_ = lean_unbox_usize(v_sz_1737_);
lean_dec(v_sz_1737_);
v_i_boxed_1743_ = lean_unbox_usize(v_i_1738_);
lean_dec(v_i_1738_);
v_res_1744_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__43_spec__57___redArg(v_as_1736_, v_sz_boxed_1742_, v_i_boxed_1743_, v_b_1739_, v___y_1740_);
lean_dec_ref(v___y_1740_);
lean_dec_ref(v_as_1736_);
return v_res_1744_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__43(lean_object* v_as_1745_, size_t v_sz_1746_, size_t v_i_1747_, lean_object* v_b_1748_, lean_object* v___y_1749_, lean_object* v___y_1750_){
_start:
{
uint8_t v___x_1752_; 
v___x_1752_ = lean_usize_dec_lt(v_i_1747_, v_sz_1746_);
if (v___x_1752_ == 0)
{
lean_object* v___x_1753_; 
v___x_1753_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1753_, 0, v_b_1748_);
return v___x_1753_;
}
else
{
uint8_t v___x_1754_; lean_object* v_a_1755_; lean_object* v___x_1756_; lean_object* v_ref_1757_; lean_object* v___x_1758_; 
lean_dec_ref(v_b_1748_);
v___x_1754_ = 0;
v_a_1755_ = lean_array_uget_borrowed(v_as_1745_, v_i_1747_);
lean_inc(v_a_1755_);
v___x_1756_ = l_Lean_Message_toString(v_a_1755_, v___x_1754_);
v_ref_1757_ = lean_ctor_get(v___y_1749_, 2);
v___x_1758_ = l_IO_eprintln___at___00main_spec__8(v___x_1756_);
if (lean_obj_tag(v___x_1758_) == 0)
{
lean_object* v___x_1759_; size_t v___x_1760_; size_t v___x_1761_; lean_object* v___x_1762_; 
lean_dec_ref_known(v___x_1758_, 1);
v___x_1759_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__9_spec__15_spec__18_spec__33___closed__0));
v___x_1760_ = ((size_t)1ULL);
v___x_1761_ = lean_usize_add(v_i_1747_, v___x_1760_);
v___x_1762_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__43_spec__57___redArg(v_as_1745_, v_sz_1746_, v___x_1761_, v___x_1759_, v___y_1749_);
return v___x_1762_;
}
else
{
lean_object* v_a_1763_; lean_object* v___x_1765_; uint8_t v_isShared_1766_; uint8_t v_isSharedCheck_1774_; 
v_a_1763_ = lean_ctor_get(v___x_1758_, 0);
v_isSharedCheck_1774_ = !lean_is_exclusive(v___x_1758_);
if (v_isSharedCheck_1774_ == 0)
{
v___x_1765_ = v___x_1758_;
v_isShared_1766_ = v_isSharedCheck_1774_;
goto v_resetjp_1764_;
}
else
{
lean_inc(v_a_1763_);
lean_dec(v___x_1758_);
v___x_1765_ = lean_box(0);
v_isShared_1766_ = v_isSharedCheck_1774_;
goto v_resetjp_1764_;
}
v_resetjp_1764_:
{
lean_object* v___x_1767_; lean_object* v___x_1768_; lean_object* v___x_1769_; lean_object* v___x_1770_; lean_object* v___x_1772_; 
v___x_1767_ = lean_io_error_to_string(v_a_1763_);
v___x_1768_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1768_, 0, v___x_1767_);
v___x_1769_ = l_Lean_MessageData_ofFormat(v___x_1768_);
lean_inc(v_ref_1757_);
v___x_1770_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1770_, 0, v_ref_1757_);
lean_ctor_set(v___x_1770_, 1, v___x_1769_);
if (v_isShared_1766_ == 0)
{
lean_ctor_set(v___x_1765_, 0, v___x_1770_);
v___x_1772_ = v___x_1765_;
goto v_reusejp_1771_;
}
else
{
lean_object* v_reuseFailAlloc_1773_; 
v_reuseFailAlloc_1773_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1773_, 0, v___x_1770_);
v___x_1772_ = v_reuseFailAlloc_1773_;
goto v_reusejp_1771_;
}
v_reusejp_1771_:
{
return v___x_1772_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__43___boxed(lean_object* v_as_1775_, lean_object* v_sz_1776_, lean_object* v_i_1777_, lean_object* v_b_1778_, lean_object* v___y_1779_, lean_object* v___y_1780_, lean_object* v___y_1781_){
_start:
{
size_t v_sz_boxed_1782_; size_t v_i_boxed_1783_; lean_object* v_res_1784_; 
v_sz_boxed_1782_ = lean_unbox_usize(v_sz_1776_);
lean_dec(v_sz_1776_);
v_i_boxed_1783_ = lean_unbox_usize(v_i_1777_);
lean_dec(v_i_1777_);
v_res_1784_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__43(v_as_1775_, v_sz_boxed_1782_, v_i_boxed_1783_, v_b_1778_, v___y_1779_, v___y_1780_);
lean_dec(v___y_1780_);
lean_dec_ref(v___y_1779_);
lean_dec_ref(v_as_1775_);
return v_res_1784_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31(lean_object* v_init_1785_, lean_object* v_n_1786_, lean_object* v_b_1787_, lean_object* v___y_1788_, lean_object* v___y_1789_){
_start:
{
if (lean_obj_tag(v_n_1786_) == 0)
{
lean_object* v_cs_1791_; lean_object* v___x_1792_; lean_object* v___x_1793_; size_t v_sz_1794_; size_t v___x_1795_; lean_object* v___x_1796_; 
v_cs_1791_ = lean_ctor_get(v_n_1786_, 0);
v___x_1792_ = lean_box(0);
v___x_1793_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1793_, 0, v___x_1792_);
lean_ctor_set(v___x_1793_, 1, v_b_1787_);
v_sz_1794_ = lean_array_size(v_cs_1791_);
v___x_1795_ = ((size_t)0ULL);
v___x_1796_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__42(v_init_1785_, v_cs_1791_, v_sz_1794_, v___x_1795_, v___x_1793_, v___y_1788_, v___y_1789_);
if (lean_obj_tag(v___x_1796_) == 0)
{
lean_object* v_a_1797_; lean_object* v___x_1799_; uint8_t v_isShared_1800_; uint8_t v_isSharedCheck_1811_; 
v_a_1797_ = lean_ctor_get(v___x_1796_, 0);
v_isSharedCheck_1811_ = !lean_is_exclusive(v___x_1796_);
if (v_isSharedCheck_1811_ == 0)
{
v___x_1799_ = v___x_1796_;
v_isShared_1800_ = v_isSharedCheck_1811_;
goto v_resetjp_1798_;
}
else
{
lean_inc(v_a_1797_);
lean_dec(v___x_1796_);
v___x_1799_ = lean_box(0);
v_isShared_1800_ = v_isSharedCheck_1811_;
goto v_resetjp_1798_;
}
v_resetjp_1798_:
{
lean_object* v_fst_1801_; 
v_fst_1801_ = lean_ctor_get(v_a_1797_, 0);
if (lean_obj_tag(v_fst_1801_) == 0)
{
lean_object* v_snd_1802_; lean_object* v___x_1803_; lean_object* v___x_1805_; 
v_snd_1802_ = lean_ctor_get(v_a_1797_, 1);
lean_inc(v_snd_1802_);
lean_dec(v_a_1797_);
v___x_1803_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1803_, 0, v_snd_1802_);
if (v_isShared_1800_ == 0)
{
lean_ctor_set(v___x_1799_, 0, v___x_1803_);
v___x_1805_ = v___x_1799_;
goto v_reusejp_1804_;
}
else
{
lean_object* v_reuseFailAlloc_1806_; 
v_reuseFailAlloc_1806_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1806_, 0, v___x_1803_);
v___x_1805_ = v_reuseFailAlloc_1806_;
goto v_reusejp_1804_;
}
v_reusejp_1804_:
{
return v___x_1805_;
}
}
else
{
lean_object* v_val_1807_; lean_object* v___x_1809_; 
lean_inc_ref(v_fst_1801_);
lean_dec(v_a_1797_);
v_val_1807_ = lean_ctor_get(v_fst_1801_, 0);
lean_inc(v_val_1807_);
lean_dec_ref_known(v_fst_1801_, 1);
if (v_isShared_1800_ == 0)
{
lean_ctor_set(v___x_1799_, 0, v_val_1807_);
v___x_1809_ = v___x_1799_;
goto v_reusejp_1808_;
}
else
{
lean_object* v_reuseFailAlloc_1810_; 
v_reuseFailAlloc_1810_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1810_, 0, v_val_1807_);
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
lean_object* v_a_1812_; lean_object* v___x_1814_; uint8_t v_isShared_1815_; uint8_t v_isSharedCheck_1819_; 
v_a_1812_ = lean_ctor_get(v___x_1796_, 0);
v_isSharedCheck_1819_ = !lean_is_exclusive(v___x_1796_);
if (v_isSharedCheck_1819_ == 0)
{
v___x_1814_ = v___x_1796_;
v_isShared_1815_ = v_isSharedCheck_1819_;
goto v_resetjp_1813_;
}
else
{
lean_inc(v_a_1812_);
lean_dec(v___x_1796_);
v___x_1814_ = lean_box(0);
v_isShared_1815_ = v_isSharedCheck_1819_;
goto v_resetjp_1813_;
}
v_resetjp_1813_:
{
lean_object* v___x_1817_; 
if (v_isShared_1815_ == 0)
{
v___x_1817_ = v___x_1814_;
goto v_reusejp_1816_;
}
else
{
lean_object* v_reuseFailAlloc_1818_; 
v_reuseFailAlloc_1818_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1818_, 0, v_a_1812_);
v___x_1817_ = v_reuseFailAlloc_1818_;
goto v_reusejp_1816_;
}
v_reusejp_1816_:
{
return v___x_1817_;
}
}
}
}
else
{
lean_object* v_vs_1820_; lean_object* v___x_1821_; lean_object* v___x_1822_; size_t v_sz_1823_; size_t v___x_1824_; lean_object* v___x_1825_; 
v_vs_1820_ = lean_ctor_get(v_n_1786_, 0);
v___x_1821_ = lean_box(0);
v___x_1822_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1822_, 0, v___x_1821_);
lean_ctor_set(v___x_1822_, 1, v_b_1787_);
v_sz_1823_ = lean_array_size(v_vs_1820_);
v___x_1824_ = ((size_t)0ULL);
v___x_1825_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__43(v_vs_1820_, v_sz_1823_, v___x_1824_, v___x_1822_, v___y_1788_, v___y_1789_);
if (lean_obj_tag(v___x_1825_) == 0)
{
lean_object* v_a_1826_; lean_object* v___x_1828_; uint8_t v_isShared_1829_; uint8_t v_isSharedCheck_1840_; 
v_a_1826_ = lean_ctor_get(v___x_1825_, 0);
v_isSharedCheck_1840_ = !lean_is_exclusive(v___x_1825_);
if (v_isSharedCheck_1840_ == 0)
{
v___x_1828_ = v___x_1825_;
v_isShared_1829_ = v_isSharedCheck_1840_;
goto v_resetjp_1827_;
}
else
{
lean_inc(v_a_1826_);
lean_dec(v___x_1825_);
v___x_1828_ = lean_box(0);
v_isShared_1829_ = v_isSharedCheck_1840_;
goto v_resetjp_1827_;
}
v_resetjp_1827_:
{
lean_object* v_fst_1830_; 
v_fst_1830_ = lean_ctor_get(v_a_1826_, 0);
if (lean_obj_tag(v_fst_1830_) == 0)
{
lean_object* v_snd_1831_; lean_object* v___x_1832_; lean_object* v___x_1834_; 
v_snd_1831_ = lean_ctor_get(v_a_1826_, 1);
lean_inc(v_snd_1831_);
lean_dec(v_a_1826_);
v___x_1832_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1832_, 0, v_snd_1831_);
if (v_isShared_1829_ == 0)
{
lean_ctor_set(v___x_1828_, 0, v___x_1832_);
v___x_1834_ = v___x_1828_;
goto v_reusejp_1833_;
}
else
{
lean_object* v_reuseFailAlloc_1835_; 
v_reuseFailAlloc_1835_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1835_, 0, v___x_1832_);
v___x_1834_ = v_reuseFailAlloc_1835_;
goto v_reusejp_1833_;
}
v_reusejp_1833_:
{
return v___x_1834_;
}
}
else
{
lean_object* v_val_1836_; lean_object* v___x_1838_; 
lean_inc_ref(v_fst_1830_);
lean_dec(v_a_1826_);
v_val_1836_ = lean_ctor_get(v_fst_1830_, 0);
lean_inc(v_val_1836_);
lean_dec_ref_known(v_fst_1830_, 1);
if (v_isShared_1829_ == 0)
{
lean_ctor_set(v___x_1828_, 0, v_val_1836_);
v___x_1838_ = v___x_1828_;
goto v_reusejp_1837_;
}
else
{
lean_object* v_reuseFailAlloc_1839_; 
v_reuseFailAlloc_1839_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1839_, 0, v_val_1836_);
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
lean_object* v_a_1841_; lean_object* v___x_1843_; uint8_t v_isShared_1844_; uint8_t v_isSharedCheck_1848_; 
v_a_1841_ = lean_ctor_get(v___x_1825_, 0);
v_isSharedCheck_1848_ = !lean_is_exclusive(v___x_1825_);
if (v_isSharedCheck_1848_ == 0)
{
v___x_1843_ = v___x_1825_;
v_isShared_1844_ = v_isSharedCheck_1848_;
goto v_resetjp_1842_;
}
else
{
lean_inc(v_a_1841_);
lean_dec(v___x_1825_);
v___x_1843_ = lean_box(0);
v_isShared_1844_ = v_isSharedCheck_1848_;
goto v_resetjp_1842_;
}
v_resetjp_1842_:
{
lean_object* v___x_1846_; 
if (v_isShared_1844_ == 0)
{
v___x_1846_ = v___x_1843_;
goto v_reusejp_1845_;
}
else
{
lean_object* v_reuseFailAlloc_1847_; 
v_reuseFailAlloc_1847_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1847_, 0, v_a_1841_);
v___x_1846_ = v_reuseFailAlloc_1847_;
goto v_reusejp_1845_;
}
v_reusejp_1845_:
{
return v___x_1846_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__42(lean_object* v_init_1849_, lean_object* v_as_1850_, size_t v_sz_1851_, size_t v_i_1852_, lean_object* v_b_1853_, lean_object* v___y_1854_, lean_object* v___y_1855_){
_start:
{
uint8_t v___x_1857_; 
v___x_1857_ = lean_usize_dec_lt(v_i_1852_, v_sz_1851_);
if (v___x_1857_ == 0)
{
lean_object* v___x_1858_; 
v___x_1858_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1858_, 0, v_b_1853_);
return v___x_1858_;
}
else
{
lean_object* v_snd_1859_; lean_object* v___x_1861_; uint8_t v_isShared_1862_; uint8_t v_isSharedCheck_1893_; 
v_snd_1859_ = lean_ctor_get(v_b_1853_, 1);
v_isSharedCheck_1893_ = !lean_is_exclusive(v_b_1853_);
if (v_isSharedCheck_1893_ == 0)
{
lean_object* v_unused_1894_; 
v_unused_1894_ = lean_ctor_get(v_b_1853_, 0);
lean_dec(v_unused_1894_);
v___x_1861_ = v_b_1853_;
v_isShared_1862_ = v_isSharedCheck_1893_;
goto v_resetjp_1860_;
}
else
{
lean_inc(v_snd_1859_);
lean_dec(v_b_1853_);
v___x_1861_ = lean_box(0);
v_isShared_1862_ = v_isSharedCheck_1893_;
goto v_resetjp_1860_;
}
v_resetjp_1860_:
{
lean_object* v___x_1863_; lean_object* v_a_1864_; lean_object* v___x_1865_; 
v___x_1863_ = lean_box(0);
v_a_1864_ = lean_array_uget_borrowed(v_as_1850_, v_i_1852_);
lean_inc(v_snd_1859_);
v___x_1865_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31(v_init_1849_, v_a_1864_, v_snd_1859_, v___y_1854_, v___y_1855_);
if (lean_obj_tag(v___x_1865_) == 0)
{
lean_object* v_a_1866_; lean_object* v___x_1868_; uint8_t v_isShared_1869_; uint8_t v_isSharedCheck_1884_; 
v_a_1866_ = lean_ctor_get(v___x_1865_, 0);
v_isSharedCheck_1884_ = !lean_is_exclusive(v___x_1865_);
if (v_isSharedCheck_1884_ == 0)
{
v___x_1868_ = v___x_1865_;
v_isShared_1869_ = v_isSharedCheck_1884_;
goto v_resetjp_1867_;
}
else
{
lean_inc(v_a_1866_);
lean_dec(v___x_1865_);
v___x_1868_ = lean_box(0);
v_isShared_1869_ = v_isSharedCheck_1884_;
goto v_resetjp_1867_;
}
v_resetjp_1867_:
{
if (lean_obj_tag(v_a_1866_) == 0)
{
lean_object* v___x_1870_; lean_object* v___x_1872_; 
v___x_1870_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1870_, 0, v_a_1866_);
if (v_isShared_1862_ == 0)
{
lean_ctor_set(v___x_1861_, 0, v___x_1870_);
v___x_1872_ = v___x_1861_;
goto v_reusejp_1871_;
}
else
{
lean_object* v_reuseFailAlloc_1876_; 
v_reuseFailAlloc_1876_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1876_, 0, v___x_1870_);
lean_ctor_set(v_reuseFailAlloc_1876_, 1, v_snd_1859_);
v___x_1872_ = v_reuseFailAlloc_1876_;
goto v_reusejp_1871_;
}
v_reusejp_1871_:
{
lean_object* v___x_1874_; 
if (v_isShared_1869_ == 0)
{
lean_ctor_set(v___x_1868_, 0, v___x_1872_);
v___x_1874_ = v___x_1868_;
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
else
{
lean_object* v_a_1877_; lean_object* v___x_1879_; 
lean_del_object(v___x_1868_);
lean_dec(v_snd_1859_);
v_a_1877_ = lean_ctor_get(v_a_1866_, 0);
lean_inc(v_a_1877_);
lean_dec_ref_known(v_a_1866_, 1);
if (v_isShared_1862_ == 0)
{
lean_ctor_set(v___x_1861_, 1, v_a_1877_);
lean_ctor_set(v___x_1861_, 0, v___x_1863_);
v___x_1879_ = v___x_1861_;
goto v_reusejp_1878_;
}
else
{
lean_object* v_reuseFailAlloc_1883_; 
v_reuseFailAlloc_1883_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1883_, 0, v___x_1863_);
lean_ctor_set(v_reuseFailAlloc_1883_, 1, v_a_1877_);
v___x_1879_ = v_reuseFailAlloc_1883_;
goto v_reusejp_1878_;
}
v_reusejp_1878_:
{
size_t v___x_1880_; size_t v___x_1881_; 
v___x_1880_ = ((size_t)1ULL);
v___x_1881_ = lean_usize_add(v_i_1852_, v___x_1880_);
v_i_1852_ = v___x_1881_;
v_b_1853_ = v___x_1879_;
goto _start;
}
}
}
}
else
{
lean_object* v_a_1885_; lean_object* v___x_1887_; uint8_t v_isShared_1888_; uint8_t v_isSharedCheck_1892_; 
lean_del_object(v___x_1861_);
lean_dec(v_snd_1859_);
v_a_1885_ = lean_ctor_get(v___x_1865_, 0);
v_isSharedCheck_1892_ = !lean_is_exclusive(v___x_1865_);
if (v_isSharedCheck_1892_ == 0)
{
v___x_1887_ = v___x_1865_;
v_isShared_1888_ = v_isSharedCheck_1892_;
goto v_resetjp_1886_;
}
else
{
lean_inc(v_a_1885_);
lean_dec(v___x_1865_);
v___x_1887_ = lean_box(0);
v_isShared_1888_ = v_isSharedCheck_1892_;
goto v_resetjp_1886_;
}
v_resetjp_1886_:
{
lean_object* v___x_1890_; 
if (v_isShared_1888_ == 0)
{
v___x_1890_ = v___x_1887_;
goto v_reusejp_1889_;
}
else
{
lean_object* v_reuseFailAlloc_1891_; 
v_reuseFailAlloc_1891_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1891_, 0, v_a_1885_);
v___x_1890_ = v_reuseFailAlloc_1891_;
goto v_reusejp_1889_;
}
v_reusejp_1889_:
{
return v___x_1890_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__42___boxed(lean_object* v_init_1895_, lean_object* v_as_1896_, lean_object* v_sz_1897_, lean_object* v_i_1898_, lean_object* v_b_1899_, lean_object* v___y_1900_, lean_object* v___y_1901_, lean_object* v___y_1902_){
_start:
{
size_t v_sz_boxed_1903_; size_t v_i_boxed_1904_; lean_object* v_res_1905_; 
v_sz_boxed_1903_ = lean_unbox_usize(v_sz_1897_);
lean_dec(v_sz_1897_);
v_i_boxed_1904_ = lean_unbox_usize(v_i_1898_);
lean_dec(v_i_1898_);
v_res_1905_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__42(v_init_1895_, v_as_1896_, v_sz_boxed_1903_, v_i_boxed_1904_, v_b_1899_, v___y_1900_, v___y_1901_);
lean_dec(v___y_1901_);
lean_dec_ref(v___y_1900_);
lean_dec_ref(v_as_1896_);
return v_res_1905_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31___boxed(lean_object* v_init_1906_, lean_object* v_n_1907_, lean_object* v_b_1908_, lean_object* v___y_1909_, lean_object* v___y_1910_, lean_object* v___y_1911_){
_start:
{
lean_object* v_res_1912_; 
v_res_1912_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31(v_init_1906_, v_n_1907_, v_b_1908_, v___y_1909_, v___y_1910_);
lean_dec(v___y_1910_);
lean_dec_ref(v___y_1909_);
lean_dec_ref(v_n_1907_);
return v_res_1912_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00main_spec__13(lean_object* v_t_1913_, lean_object* v_init_1914_, lean_object* v___y_1915_, lean_object* v___y_1916_){
_start:
{
lean_object* v_root_1918_; lean_object* v_tail_1919_; lean_object* v___x_1920_; 
v_root_1918_ = lean_ctor_get(v_t_1913_, 0);
v_tail_1919_ = lean_ctor_get(v_t_1913_, 1);
v___x_1920_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31(v_init_1914_, v_root_1918_, v_init_1914_, v___y_1915_, v___y_1916_);
if (lean_obj_tag(v___x_1920_) == 0)
{
lean_object* v_a_1921_; lean_object* v___x_1923_; uint8_t v_isShared_1924_; uint8_t v_isSharedCheck_1957_; 
v_a_1921_ = lean_ctor_get(v___x_1920_, 0);
v_isSharedCheck_1957_ = !lean_is_exclusive(v___x_1920_);
if (v_isSharedCheck_1957_ == 0)
{
v___x_1923_ = v___x_1920_;
v_isShared_1924_ = v_isSharedCheck_1957_;
goto v_resetjp_1922_;
}
else
{
lean_inc(v_a_1921_);
lean_dec(v___x_1920_);
v___x_1923_ = lean_box(0);
v_isShared_1924_ = v_isSharedCheck_1957_;
goto v_resetjp_1922_;
}
v_resetjp_1922_:
{
if (lean_obj_tag(v_a_1921_) == 0)
{
lean_object* v_a_1925_; lean_object* v___x_1927_; 
v_a_1925_ = lean_ctor_get(v_a_1921_, 0);
lean_inc(v_a_1925_);
lean_dec_ref_known(v_a_1921_, 1);
if (v_isShared_1924_ == 0)
{
lean_ctor_set(v___x_1923_, 0, v_a_1925_);
v___x_1927_ = v___x_1923_;
goto v_reusejp_1926_;
}
else
{
lean_object* v_reuseFailAlloc_1928_; 
v_reuseFailAlloc_1928_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1928_, 0, v_a_1925_);
v___x_1927_ = v_reuseFailAlloc_1928_;
goto v_reusejp_1926_;
}
v_reusejp_1926_:
{
return v___x_1927_;
}
}
else
{
lean_object* v_a_1929_; lean_object* v___x_1930_; lean_object* v___x_1931_; size_t v_sz_1932_; size_t v___x_1933_; lean_object* v___x_1934_; 
lean_del_object(v___x_1923_);
v_a_1929_ = lean_ctor_get(v_a_1921_, 0);
lean_inc(v_a_1929_);
lean_dec_ref_known(v_a_1921_, 1);
v___x_1930_ = lean_box(0);
v___x_1931_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1931_, 0, v___x_1930_);
lean_ctor_set(v___x_1931_, 1, v_a_1929_);
v_sz_1932_ = lean_array_size(v_tail_1919_);
v___x_1933_ = ((size_t)0ULL);
v___x_1934_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32(v_tail_1919_, v_sz_1932_, v___x_1933_, v___x_1931_, v___y_1915_, v___y_1916_);
if (lean_obj_tag(v___x_1934_) == 0)
{
lean_object* v_a_1935_; lean_object* v___x_1937_; uint8_t v_isShared_1938_; uint8_t v_isSharedCheck_1948_; 
v_a_1935_ = lean_ctor_get(v___x_1934_, 0);
v_isSharedCheck_1948_ = !lean_is_exclusive(v___x_1934_);
if (v_isSharedCheck_1948_ == 0)
{
v___x_1937_ = v___x_1934_;
v_isShared_1938_ = v_isSharedCheck_1948_;
goto v_resetjp_1936_;
}
else
{
lean_inc(v_a_1935_);
lean_dec(v___x_1934_);
v___x_1937_ = lean_box(0);
v_isShared_1938_ = v_isSharedCheck_1948_;
goto v_resetjp_1936_;
}
v_resetjp_1936_:
{
lean_object* v_fst_1939_; 
v_fst_1939_ = lean_ctor_get(v_a_1935_, 0);
if (lean_obj_tag(v_fst_1939_) == 0)
{
lean_object* v_snd_1940_; lean_object* v___x_1942_; 
v_snd_1940_ = lean_ctor_get(v_a_1935_, 1);
lean_inc(v_snd_1940_);
lean_dec(v_a_1935_);
if (v_isShared_1938_ == 0)
{
lean_ctor_set(v___x_1937_, 0, v_snd_1940_);
v___x_1942_ = v___x_1937_;
goto v_reusejp_1941_;
}
else
{
lean_object* v_reuseFailAlloc_1943_; 
v_reuseFailAlloc_1943_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1943_, 0, v_snd_1940_);
v___x_1942_ = v_reuseFailAlloc_1943_;
goto v_reusejp_1941_;
}
v_reusejp_1941_:
{
return v___x_1942_;
}
}
else
{
lean_object* v_val_1944_; lean_object* v___x_1946_; 
lean_inc_ref(v_fst_1939_);
lean_dec(v_a_1935_);
v_val_1944_ = lean_ctor_get(v_fst_1939_, 0);
lean_inc(v_val_1944_);
lean_dec_ref_known(v_fst_1939_, 1);
if (v_isShared_1938_ == 0)
{
lean_ctor_set(v___x_1937_, 0, v_val_1944_);
v___x_1946_ = v___x_1937_;
goto v_reusejp_1945_;
}
else
{
lean_object* v_reuseFailAlloc_1947_; 
v_reuseFailAlloc_1947_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1947_, 0, v_val_1944_);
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
lean_object* v_a_1949_; lean_object* v___x_1951_; uint8_t v_isShared_1952_; uint8_t v_isSharedCheck_1956_; 
v_a_1949_ = lean_ctor_get(v___x_1934_, 0);
v_isSharedCheck_1956_ = !lean_is_exclusive(v___x_1934_);
if (v_isSharedCheck_1956_ == 0)
{
v___x_1951_ = v___x_1934_;
v_isShared_1952_ = v_isSharedCheck_1956_;
goto v_resetjp_1950_;
}
else
{
lean_inc(v_a_1949_);
lean_dec(v___x_1934_);
v___x_1951_ = lean_box(0);
v_isShared_1952_ = v_isSharedCheck_1956_;
goto v_resetjp_1950_;
}
v_resetjp_1950_:
{
lean_object* v___x_1954_; 
if (v_isShared_1952_ == 0)
{
v___x_1954_ = v___x_1951_;
goto v_reusejp_1953_;
}
else
{
lean_object* v_reuseFailAlloc_1955_; 
v_reuseFailAlloc_1955_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1955_, 0, v_a_1949_);
v___x_1954_ = v_reuseFailAlloc_1955_;
goto v_reusejp_1953_;
}
v_reusejp_1953_:
{
return v___x_1954_;
}
}
}
}
}
}
else
{
lean_object* v_a_1958_; lean_object* v___x_1960_; uint8_t v_isShared_1961_; uint8_t v_isSharedCheck_1965_; 
v_a_1958_ = lean_ctor_get(v___x_1920_, 0);
v_isSharedCheck_1965_ = !lean_is_exclusive(v___x_1920_);
if (v_isSharedCheck_1965_ == 0)
{
v___x_1960_ = v___x_1920_;
v_isShared_1961_ = v_isSharedCheck_1965_;
goto v_resetjp_1959_;
}
else
{
lean_inc(v_a_1958_);
lean_dec(v___x_1920_);
v___x_1960_ = lean_box(0);
v_isShared_1961_ = v_isSharedCheck_1965_;
goto v_resetjp_1959_;
}
v_resetjp_1959_:
{
lean_object* v___x_1963_; 
if (v_isShared_1961_ == 0)
{
v___x_1963_ = v___x_1960_;
goto v_reusejp_1962_;
}
else
{
lean_object* v_reuseFailAlloc_1964_; 
v_reuseFailAlloc_1964_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1964_, 0, v_a_1958_);
v___x_1963_ = v_reuseFailAlloc_1964_;
goto v_reusejp_1962_;
}
v_reusejp_1962_:
{
return v___x_1963_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00main_spec__13___boxed(lean_object* v_t_1966_, lean_object* v_init_1967_, lean_object* v___y_1968_, lean_object* v___y_1969_, lean_object* v___y_1970_){
_start:
{
lean_object* v_res_1971_; 
v_res_1971_ = l_Lean_PersistentArray_forIn___at___00main_spec__13(v_t_1966_, v_init_1967_, v___y_1968_, v___y_1969_);
lean_dec(v___y_1969_);
lean_dec_ref(v___y_1968_);
lean_dec_ref(v_t_1966_);
return v_res_1971_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__25___lam__0(uint8_t v_suppressElabErrors_1972_, uint8_t v___x_1973_, lean_object* v___x_1974_, lean_object* v_x_1975_){
_start:
{
if (lean_obj_tag(v_x_1975_) == 1)
{
lean_object* v_pre_1976_; 
v_pre_1976_ = lean_ctor_get(v_x_1975_, 0);
switch(lean_obj_tag(v_pre_1976_))
{
case 1:
{
lean_object* v_pre_1977_; 
v_pre_1977_ = lean_ctor_get(v_pre_1976_, 0);
switch(lean_obj_tag(v_pre_1977_))
{
case 0:
{
lean_object* v_str_1978_; lean_object* v_str_1979_; lean_object* v___x_1980_; uint8_t v___x_1981_; 
v_str_1978_ = lean_ctor_get(v_x_1975_, 1);
v_str_1979_ = lean_ctor_get(v_pre_1976_, 1);
v___x_1980_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__0));
v___x_1981_ = lean_string_dec_eq(v_str_1979_, v___x_1980_);
if (v___x_1981_ == 0)
{
lean_object* v___x_1982_; uint8_t v___x_1983_; 
v___x_1982_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__1));
v___x_1983_ = lean_string_dec_eq(v_str_1979_, v___x_1982_);
if (v___x_1983_ == 0)
{
return v___x_1983_;
}
else
{
lean_object* v___x_1984_; uint8_t v___x_1985_; 
v___x_1984_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__2));
v___x_1985_ = lean_string_dec_eq(v_str_1978_, v___x_1984_);
if (v___x_1985_ == 0)
{
return v___x_1985_;
}
else
{
return v_suppressElabErrors_1972_;
}
}
}
else
{
lean_object* v___x_1986_; uint8_t v___x_1987_; 
v___x_1986_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__3));
v___x_1987_ = lean_string_dec_eq(v_str_1978_, v___x_1986_);
if (v___x_1987_ == 0)
{
return v___x_1987_;
}
else
{
return v_suppressElabErrors_1972_;
}
}
}
case 1:
{
lean_object* v_pre_1988_; 
v_pre_1988_ = lean_ctor_get(v_pre_1977_, 0);
if (lean_obj_tag(v_pre_1988_) == 0)
{
lean_object* v_str_1989_; lean_object* v_str_1990_; lean_object* v_str_1991_; lean_object* v___x_1992_; uint8_t v___x_1993_; 
v_str_1989_ = lean_ctor_get(v_x_1975_, 1);
v_str_1990_ = lean_ctor_get(v_pre_1976_, 1);
v_str_1991_ = lean_ctor_get(v_pre_1977_, 1);
v___x_1992_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__4));
v___x_1993_ = lean_string_dec_eq(v_str_1991_, v___x_1992_);
if (v___x_1993_ == 0)
{
return v___x_1993_;
}
else
{
lean_object* v___x_1994_; uint8_t v___x_1995_; 
v___x_1994_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__5));
v___x_1995_ = lean_string_dec_eq(v_str_1990_, v___x_1994_);
if (v___x_1995_ == 0)
{
return v___x_1995_;
}
else
{
lean_object* v___x_1996_; uint8_t v___x_1997_; 
v___x_1996_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___lam__0___closed__6));
v___x_1997_ = lean_string_dec_eq(v_str_1989_, v___x_1996_);
if (v___x_1997_ == 0)
{
return v___x_1997_;
}
else
{
return v_suppressElabErrors_1972_;
}
}
}
}
else
{
return v___x_1973_;
}
}
default: 
{
return v___x_1973_;
}
}
}
case 0:
{
lean_object* v_str_1998_; uint8_t v___x_1999_; 
v_str_1998_ = lean_ctor_get(v_x_1975_, 1);
v___x_1999_ = lean_string_dec_eq(v_str_1998_, v___x_1974_);
if (v___x_1999_ == 0)
{
return v___x_1999_;
}
else
{
return v_suppressElabErrors_1972_;
}
}
default: 
{
return v___x_1973_;
}
}
}
else
{
return v___x_1973_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__25___lam__0___boxed(lean_object* v_suppressElabErrors_2000_, lean_object* v___x_2001_, lean_object* v___x_2002_, lean_object* v_x_2003_){
_start:
{
uint8_t v_suppressElabErrors_boxed_2004_; uint8_t v___x_40455__boxed_2005_; uint8_t v_res_2006_; lean_object* v_r_2007_; 
v_suppressElabErrors_boxed_2004_ = lean_unbox(v_suppressElabErrors_2000_);
v___x_40455__boxed_2005_ = lean_unbox(v___x_2001_);
v_res_2006_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__25___lam__0(v_suppressElabErrors_boxed_2004_, v___x_40455__boxed_2005_, v___x_2002_, v_x_2003_);
lean_dec(v_x_2003_);
lean_dec_ref(v___x_2002_);
v_r_2007_ = lean_box(v_res_2006_);
return v_r_2007_;
}
}
static double _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__25___closed__0(void){
_start:
{
lean_object* v___x_2008_; double v___x_2009_; 
v___x_2008_ = lean_unsigned_to_nat(0u);
v___x_2009_ = lean_float_of_nat(v___x_2008_);
return v___x_2009_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__25(uint8_t v___x_2010_, lean_object* v_as_2011_, size_t v_sz_2012_, size_t v_i_2013_, lean_object* v_b_2014_, lean_object* v___y_2015_, lean_object* v___y_2016_){
_start:
{
lean_object* v_a_2019_; uint8_t v___x_2023_; 
v___x_2023_ = lean_usize_dec_lt(v_i_2013_, v_sz_2012_);
if (v___x_2023_ == 0)
{
lean_object* v___x_2024_; 
v___x_2024_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2024_, 0, v_b_2014_);
return v___x_2024_;
}
else
{
lean_object* v_a_2025_; lean_object* v_fst_2026_; lean_object* v_snd_2027_; lean_object* v___x_2029_; uint8_t v_isShared_2030_; uint8_t v_isSharedCheck_2106_; 
v_a_2025_ = lean_array_uget(v_as_2011_, v_i_2013_);
v_fst_2026_ = lean_ctor_get(v_a_2025_, 0);
v_snd_2027_ = lean_ctor_get(v_a_2025_, 1);
v_isSharedCheck_2106_ = !lean_is_exclusive(v_a_2025_);
if (v_isSharedCheck_2106_ == 0)
{
v___x_2029_ = v_a_2025_;
v_isShared_2030_ = v_isSharedCheck_2106_;
goto v_resetjp_2028_;
}
else
{
lean_inc(v_snd_2027_);
lean_inc(v_fst_2026_);
lean_dec(v_a_2025_);
v___x_2029_ = lean_box(0);
v_isShared_2030_ = v_isSharedCheck_2106_;
goto v_resetjp_2028_;
}
v_resetjp_2028_:
{
lean_object* v_fst_2031_; lean_object* v_snd_2032_; lean_object* v___x_2034_; uint8_t v_isShared_2035_; uint8_t v_isSharedCheck_2105_; 
v_fst_2031_ = lean_ctor_get(v_fst_2026_, 0);
v_snd_2032_ = lean_ctor_get(v_fst_2026_, 1);
v_isSharedCheck_2105_ = !lean_is_exclusive(v_fst_2026_);
if (v_isSharedCheck_2105_ == 0)
{
v___x_2034_ = v_fst_2026_;
v_isShared_2035_ = v_isSharedCheck_2105_;
goto v_resetjp_2033_;
}
else
{
lean_inc(v_snd_2032_);
lean_inc(v_fst_2031_);
lean_dec(v_fst_2026_);
v___x_2034_ = lean_box(0);
v_isShared_2035_ = v_isSharedCheck_2105_;
goto v_resetjp_2033_;
}
v_resetjp_2033_:
{
lean_object* v___x_2036_; lean_object* v___x_2037_; double v___x_2038_; lean_object* v___x_2039_; lean_object* v___x_2040_; lean_object* v_toCold_2041_; uint8_t v_suppressElabErrors_2042_; lean_object* v_fileName_2043_; lean_object* v_fileMap_2044_; lean_object* v___x_2045_; lean_object* v___x_2046_; lean_object* v___x_2047_; lean_object* v___x_2048_; lean_object* v___x_2049_; lean_object* v___x_2051_; 
v___x_2036_ = lean_box(0);
v___x_2037_ = lean_box(0);
v___x_2038_ = lean_float_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__25___closed__0, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__25___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__25___closed__0);
v___x_2039_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49___closed__0));
v___x_2040_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_2040_, 0, v___x_2036_);
lean_ctor_set(v___x_2040_, 1, v___x_2037_);
lean_ctor_set(v___x_2040_, 2, v___x_2039_);
lean_ctor_set_float(v___x_2040_, sizeof(void*)*3, v___x_2038_);
lean_ctor_set_float(v___x_2040_, sizeof(void*)*3 + 8, v___x_2038_);
lean_ctor_set_uint8(v___x_2040_, sizeof(void*)*3 + 16, v___x_2023_);
v_toCold_2041_ = lean_ctor_get(v___y_2015_, 0);
v_suppressElabErrors_2042_ = lean_ctor_get_uint8(v___y_2015_, sizeof(void*)*3 + 2);
v_fileName_2043_ = lean_ctor_get(v_toCold_2041_, 0);
v_fileMap_2044_ = lean_ctor_get(v_toCold_2041_, 1);
v___x_2045_ = lean_box(0);
v___x_2046_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__3_spec__4___closed__0));
v___x_2047_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__3_spec__4___closed__1));
v___x_2048_ = l_Lean_MessageData_nil;
v___x_2049_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_2049_, 0, v___x_2040_);
lean_ctor_set(v___x_2049_, 1, v___x_2048_);
lean_ctor_set(v___x_2049_, 2, v_snd_2027_);
if (v_isShared_2035_ == 0)
{
lean_ctor_set_tag(v___x_2034_, 8);
lean_ctor_set(v___x_2034_, 1, v___x_2049_);
lean_ctor_set(v___x_2034_, 0, v___x_2047_);
v___x_2051_ = v___x_2034_;
goto v_reusejp_2050_;
}
else
{
lean_object* v_reuseFailAlloc_2104_; 
v_reuseFailAlloc_2104_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2104_, 0, v___x_2047_);
lean_ctor_set(v_reuseFailAlloc_2104_, 1, v___x_2049_);
v___x_2051_ = v_reuseFailAlloc_2104_;
goto v_reusejp_2050_;
}
v_reusejp_2050_:
{
uint8_t v___x_2052_; lean_object* v___x_2053_; lean_object* v___y_2055_; lean_object* v___y_2056_; 
v___x_2052_ = 0;
lean_inc_ref(v_fileMap_2044_);
lean_inc_ref(v_fileName_2043_);
v___x_2053_ = l_Lean_Elab_mkMessageCore(v_fileName_2043_, v_fileMap_2044_, v___x_2051_, v___x_2052_, v_fst_2031_, v_snd_2032_);
lean_dec(v_snd_2032_);
lean_dec(v_fst_2031_);
if (v_suppressElabErrors_2042_ == 0)
{
v___y_2055_ = v___y_2015_;
v___y_2056_ = v___y_2016_;
goto v___jp_2054_;
}
else
{
lean_object* v_data_2099_; lean_object* v___x_2100_; lean_object* v___x_2101_; lean_object* v___f_2102_; uint8_t v___x_2103_; 
v_data_2099_ = lean_ctor_get(v___x_2053_, 4);
v___x_2100_ = lean_box(v_suppressElabErrors_2042_);
v___x_2101_ = lean_box(v___x_2010_);
v___f_2102_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__25___lam__0___boxed), 4, 3);
lean_closure_set(v___f_2102_, 0, v___x_2100_);
lean_closure_set(v___f_2102_, 1, v___x_2101_);
lean_closure_set(v___f_2102_, 2, v___x_2046_);
lean_inc(v_data_2099_);
v___x_2103_ = l_Lean_MessageData_hasTag(v___f_2102_, v_data_2099_);
if (v___x_2103_ == 0)
{
lean_dec_ref(v___x_2053_);
lean_del_object(v___x_2029_);
v_a_2019_ = v___x_2045_;
goto v___jp_2018_;
}
else
{
v___y_2055_ = v___y_2015_;
v___y_2056_ = v___y_2016_;
goto v___jp_2054_;
}
}
v___jp_2054_:
{
lean_object* v_toCold_2057_; lean_object* v_fileName_2058_; lean_object* v_pos_2059_; lean_object* v_endPos_2060_; uint8_t v_keepFullRange_2061_; uint8_t v_severity_2062_; uint8_t v_isSilent_2063_; lean_object* v_caption_2064_; lean_object* v_data_2065_; lean_object* v___x_2067_; uint8_t v_isShared_2068_; uint8_t v_isSharedCheck_2098_; 
v_toCold_2057_ = lean_ctor_get(v___y_2055_, 0);
v_fileName_2058_ = lean_ctor_get(v___x_2053_, 0);
v_pos_2059_ = lean_ctor_get(v___x_2053_, 1);
v_endPos_2060_ = lean_ctor_get(v___x_2053_, 2);
v_keepFullRange_2061_ = lean_ctor_get_uint8(v___x_2053_, sizeof(void*)*5);
v_severity_2062_ = lean_ctor_get_uint8(v___x_2053_, sizeof(void*)*5 + 1);
v_isSilent_2063_ = lean_ctor_get_uint8(v___x_2053_, sizeof(void*)*5 + 2);
v_caption_2064_ = lean_ctor_get(v___x_2053_, 3);
v_data_2065_ = lean_ctor_get(v___x_2053_, 4);
v_isSharedCheck_2098_ = !lean_is_exclusive(v___x_2053_);
if (v_isSharedCheck_2098_ == 0)
{
v___x_2067_ = v___x_2053_;
v_isShared_2068_ = v_isSharedCheck_2098_;
goto v_resetjp_2066_;
}
else
{
lean_inc(v_data_2065_);
lean_inc(v_caption_2064_);
lean_inc(v_endPos_2060_);
lean_inc(v_pos_2059_);
lean_inc(v_fileName_2058_);
lean_dec(v___x_2053_);
v___x_2067_ = lean_box(0);
v_isShared_2068_ = v_isSharedCheck_2098_;
goto v_resetjp_2066_;
}
v_resetjp_2066_:
{
lean_object* v_currNamespace_2069_; lean_object* v_openDecls_2070_; lean_object* v___x_2072_; 
v_currNamespace_2069_ = lean_ctor_get(v_toCold_2057_, 4);
v_openDecls_2070_ = lean_ctor_get(v_toCold_2057_, 5);
lean_inc(v_openDecls_2070_);
lean_inc(v_currNamespace_2069_);
if (v_isShared_2030_ == 0)
{
lean_ctor_set(v___x_2029_, 1, v_openDecls_2070_);
lean_ctor_set(v___x_2029_, 0, v_currNamespace_2069_);
v___x_2072_ = v___x_2029_;
goto v_reusejp_2071_;
}
else
{
lean_object* v_reuseFailAlloc_2097_; 
v_reuseFailAlloc_2097_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2097_, 0, v_currNamespace_2069_);
lean_ctor_set(v_reuseFailAlloc_2097_, 1, v_openDecls_2070_);
v___x_2072_ = v_reuseFailAlloc_2097_;
goto v_reusejp_2071_;
}
v_reusejp_2071_:
{
lean_object* v___x_2073_; lean_object* v___x_2075_; 
v___x_2073_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2073_, 0, v___x_2072_);
lean_ctor_set(v___x_2073_, 1, v_data_2065_);
if (v_isShared_2068_ == 0)
{
lean_ctor_set(v___x_2067_, 4, v___x_2073_);
v___x_2075_ = v___x_2067_;
goto v_reusejp_2074_;
}
else
{
lean_object* v_reuseFailAlloc_2096_; 
v_reuseFailAlloc_2096_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v_reuseFailAlloc_2096_, 0, v_fileName_2058_);
lean_ctor_set(v_reuseFailAlloc_2096_, 1, v_pos_2059_);
lean_ctor_set(v_reuseFailAlloc_2096_, 2, v_endPos_2060_);
lean_ctor_set(v_reuseFailAlloc_2096_, 3, v_caption_2064_);
lean_ctor_set(v_reuseFailAlloc_2096_, 4, v___x_2073_);
lean_ctor_set_uint8(v_reuseFailAlloc_2096_, sizeof(void*)*5, v_keepFullRange_2061_);
lean_ctor_set_uint8(v_reuseFailAlloc_2096_, sizeof(void*)*5 + 1, v_severity_2062_);
lean_ctor_set_uint8(v_reuseFailAlloc_2096_, sizeof(void*)*5 + 2, v_isSilent_2063_);
v___x_2075_ = v_reuseFailAlloc_2096_;
goto v_reusejp_2074_;
}
v_reusejp_2074_:
{
lean_object* v___x_2076_; lean_object* v_env_2077_; lean_object* v_nextMacroScope_2078_; lean_object* v_ngen_2079_; lean_object* v_auxDeclNGen_2080_; lean_object* v_traceState_2081_; lean_object* v_cache_2082_; lean_object* v_recordedDeps_2083_; lean_object* v_messages_2084_; lean_object* v_infoState_2085_; lean_object* v_snapshotTasks_2086_; lean_object* v___x_2088_; uint8_t v_isShared_2089_; uint8_t v_isSharedCheck_2095_; 
v___x_2076_ = lean_st_ref_take(v___y_2056_);
v_env_2077_ = lean_ctor_get(v___x_2076_, 0);
v_nextMacroScope_2078_ = lean_ctor_get(v___x_2076_, 1);
v_ngen_2079_ = lean_ctor_get(v___x_2076_, 2);
v_auxDeclNGen_2080_ = lean_ctor_get(v___x_2076_, 3);
v_traceState_2081_ = lean_ctor_get(v___x_2076_, 4);
v_cache_2082_ = lean_ctor_get(v___x_2076_, 5);
v_recordedDeps_2083_ = lean_ctor_get(v___x_2076_, 6);
v_messages_2084_ = lean_ctor_get(v___x_2076_, 7);
v_infoState_2085_ = lean_ctor_get(v___x_2076_, 8);
v_snapshotTasks_2086_ = lean_ctor_get(v___x_2076_, 9);
v_isSharedCheck_2095_ = !lean_is_exclusive(v___x_2076_);
if (v_isSharedCheck_2095_ == 0)
{
v___x_2088_ = v___x_2076_;
v_isShared_2089_ = v_isSharedCheck_2095_;
goto v_resetjp_2087_;
}
else
{
lean_inc(v_snapshotTasks_2086_);
lean_inc(v_infoState_2085_);
lean_inc(v_messages_2084_);
lean_inc(v_recordedDeps_2083_);
lean_inc(v_cache_2082_);
lean_inc(v_traceState_2081_);
lean_inc(v_auxDeclNGen_2080_);
lean_inc(v_ngen_2079_);
lean_inc(v_nextMacroScope_2078_);
lean_inc(v_env_2077_);
lean_dec(v___x_2076_);
v___x_2088_ = lean_box(0);
v_isShared_2089_ = v_isSharedCheck_2095_;
goto v_resetjp_2087_;
}
v_resetjp_2087_:
{
lean_object* v___x_2090_; lean_object* v___x_2092_; 
v___x_2090_ = l_Lean_MessageLog_add(v___x_2075_, v_messages_2084_);
if (v_isShared_2089_ == 0)
{
lean_ctor_set(v___x_2088_, 7, v___x_2090_);
v___x_2092_ = v___x_2088_;
goto v_reusejp_2091_;
}
else
{
lean_object* v_reuseFailAlloc_2094_; 
v_reuseFailAlloc_2094_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2094_, 0, v_env_2077_);
lean_ctor_set(v_reuseFailAlloc_2094_, 1, v_nextMacroScope_2078_);
lean_ctor_set(v_reuseFailAlloc_2094_, 2, v_ngen_2079_);
lean_ctor_set(v_reuseFailAlloc_2094_, 3, v_auxDeclNGen_2080_);
lean_ctor_set(v_reuseFailAlloc_2094_, 4, v_traceState_2081_);
lean_ctor_set(v_reuseFailAlloc_2094_, 5, v_cache_2082_);
lean_ctor_set(v_reuseFailAlloc_2094_, 6, v_recordedDeps_2083_);
lean_ctor_set(v_reuseFailAlloc_2094_, 7, v___x_2090_);
lean_ctor_set(v_reuseFailAlloc_2094_, 8, v_infoState_2085_);
lean_ctor_set(v_reuseFailAlloc_2094_, 9, v_snapshotTasks_2086_);
v___x_2092_ = v_reuseFailAlloc_2094_;
goto v_reusejp_2091_;
}
v_reusejp_2091_:
{
lean_object* v___x_2093_; 
v___x_2093_ = lean_st_ref_put(v___y_2056_, v___x_2092_);
v_a_2019_ = v___x_2045_;
goto v___jp_2018_;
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
v___jp_2018_:
{
size_t v___x_2020_; size_t v___x_2021_; 
v___x_2020_ = ((size_t)1ULL);
v___x_2021_ = lean_usize_add(v_i_2013_, v___x_2020_);
v_i_2013_ = v___x_2021_;
v_b_2014_ = v_a_2019_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__25___boxed(lean_object* v___x_2107_, lean_object* v_as_2108_, lean_object* v_sz_2109_, lean_object* v_i_2110_, lean_object* v_b_2111_, lean_object* v___y_2112_, lean_object* v___y_2113_, lean_object* v___y_2114_){
_start:
{
uint8_t v___x_40520__boxed_2115_; size_t v_sz_boxed_2116_; size_t v_i_boxed_2117_; lean_object* v_res_2118_; 
v___x_40520__boxed_2115_ = lean_unbox(v___x_2107_);
v_sz_boxed_2116_ = lean_unbox_usize(v_sz_2109_);
lean_dec(v_sz_2109_);
v_i_boxed_2117_ = lean_unbox_usize(v_i_2110_);
lean_dec(v_i_2110_);
v_res_2118_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__25(v___x_40520__boxed_2115_, v_as_2108_, v_sz_boxed_2116_, v_i_boxed_2117_, v_b_2111_, v___y_2112_, v___y_2113_);
lean_dec(v___y_2113_);
lean_dec_ref(v___y_2112_);
lean_dec_ref(v_as_2108_);
return v_res_2118_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22_spec__26___redArg(lean_object* v_a_2119_, lean_object* v_fallback_2120_, lean_object* v_x_2121_){
_start:
{
if (lean_obj_tag(v_x_2121_) == 0)
{
lean_inc(v_fallback_2120_);
return v_fallback_2120_;
}
else
{
lean_object* v_key_2122_; lean_object* v_value_2123_; lean_object* v_tail_2124_; lean_object* v_fst_2125_; lean_object* v_snd_2126_; lean_object* v_fst_2127_; lean_object* v_snd_2128_; uint8_t v_decide_2129_; 
v_key_2122_ = lean_ctor_get(v_x_2121_, 0);
v_value_2123_ = lean_ctor_get(v_x_2121_, 1);
v_tail_2124_ = lean_ctor_get(v_x_2121_, 2);
v_fst_2125_ = lean_ctor_get(v_key_2122_, 0);
v_snd_2126_ = lean_ctor_get(v_key_2122_, 1);
v_fst_2127_ = lean_ctor_get(v_a_2119_, 0);
v_snd_2128_ = lean_ctor_get(v_a_2119_, 1);
v_decide_2129_ = lean_nat_dec_eq(v_fst_2125_, v_fst_2127_);
if (v_decide_2129_ == 0)
{
v_x_2121_ = v_tail_2124_;
goto _start;
}
else
{
uint8_t v_decide_2131_; 
v_decide_2131_ = lean_nat_dec_eq(v_snd_2126_, v_snd_2128_);
if (v_decide_2131_ == 0)
{
v_x_2121_ = v_tail_2124_;
goto _start;
}
else
{
lean_inc(v_value_2123_);
return v_value_2123_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22_spec__26___redArg___boxed(lean_object* v_a_2133_, lean_object* v_fallback_2134_, lean_object* v_x_2135_){
_start:
{
lean_object* v_res_2136_; 
v_res_2136_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22_spec__26___redArg(v_a_2133_, v_fallback_2134_, v_x_2135_);
lean_dec(v_x_2135_);
lean_dec(v_fallback_2134_);
lean_dec_ref(v_a_2133_);
return v_res_2136_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22___redArg(lean_object* v_m_2137_, lean_object* v_a_2138_, lean_object* v_fallback_2139_){
_start:
{
lean_object* v_buckets_2140_; lean_object* v_fst_2141_; lean_object* v_snd_2142_; lean_object* v___x_2143_; uint64_t v___x_2144_; uint64_t v___x_2145_; uint64_t v___x_2146_; uint64_t v___x_2147_; uint64_t v___x_2148_; uint64_t v_fold_2149_; uint64_t v___x_2150_; uint64_t v___x_2151_; uint64_t v___x_2152_; size_t v___x_2153_; size_t v___x_2154_; size_t v___x_2155_; size_t v___x_2156_; size_t v___x_2157_; lean_object* v___x_2158_; lean_object* v___x_2159_; 
v_buckets_2140_ = lean_ctor_get(v_m_2137_, 1);
v_fst_2141_ = lean_ctor_get(v_a_2138_, 0);
v_snd_2142_ = lean_ctor_get(v_a_2138_, 1);
v___x_2143_ = lean_array_get_size(v_buckets_2140_);
v___x_2144_ = l_String_instHashableRaw_hash(v_fst_2141_);
v___x_2145_ = l_String_instHashableRaw_hash(v_snd_2142_);
v___x_2146_ = lean_uint64_mix_hash(v___x_2144_, v___x_2145_);
v___x_2147_ = 32ULL;
v___x_2148_ = lean_uint64_shift_right(v___x_2146_, v___x_2147_);
v_fold_2149_ = lean_uint64_xor(v___x_2146_, v___x_2148_);
v___x_2150_ = 16ULL;
v___x_2151_ = lean_uint64_shift_right(v_fold_2149_, v___x_2150_);
v___x_2152_ = lean_uint64_xor(v_fold_2149_, v___x_2151_);
v___x_2153_ = lean_uint64_to_usize(v___x_2152_);
v___x_2154_ = lean_usize_of_nat(v___x_2143_);
v___x_2155_ = ((size_t)1ULL);
v___x_2156_ = lean_usize_sub(v___x_2154_, v___x_2155_);
v___x_2157_ = lean_usize_land(v___x_2153_, v___x_2156_);
v___x_2158_ = lean_array_uget_borrowed(v_buckets_2140_, v___x_2157_);
v___x_2159_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22_spec__26___redArg(v_a_2138_, v_fallback_2139_, v___x_2158_);
return v___x_2159_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22___redArg___boxed(lean_object* v_m_2160_, lean_object* v_a_2161_, lean_object* v_fallback_2162_){
_start:
{
lean_object* v_res_2163_; 
v_res_2163_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22___redArg(v_m_2160_, v_a_2161_, v_fallback_2162_);
lean_dec(v_fallback_2162_);
lean_dec_ref(v_a_2161_);
lean_dec_ref(v_m_2160_);
return v_res_2163_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__28___redArg(lean_object* v_a_2164_, lean_object* v_x_2165_){
_start:
{
if (lean_obj_tag(v_x_2165_) == 0)
{
uint8_t v___x_2166_; 
v___x_2166_ = 0;
return v___x_2166_;
}
else
{
lean_object* v_key_2167_; lean_object* v_tail_2168_; lean_object* v_fst_2169_; lean_object* v_snd_2170_; lean_object* v_fst_2171_; lean_object* v_snd_2172_; uint8_t v_decide_2173_; 
v_key_2167_ = lean_ctor_get(v_x_2165_, 0);
v_tail_2168_ = lean_ctor_get(v_x_2165_, 2);
v_fst_2169_ = lean_ctor_get(v_key_2167_, 0);
v_snd_2170_ = lean_ctor_get(v_key_2167_, 1);
v_fst_2171_ = lean_ctor_get(v_a_2164_, 0);
v_snd_2172_ = lean_ctor_get(v_a_2164_, 1);
v_decide_2173_ = lean_nat_dec_eq(v_fst_2169_, v_fst_2171_);
if (v_decide_2173_ == 0)
{
v_x_2165_ = v_tail_2168_;
goto _start;
}
else
{
uint8_t v_decide_2175_; 
v_decide_2175_ = lean_nat_dec_eq(v_snd_2170_, v_snd_2172_);
if (v_decide_2175_ == 0)
{
v_x_2165_ = v_tail_2168_;
goto _start;
}
else
{
return v_decide_2175_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__28___redArg___boxed(lean_object* v_a_2177_, lean_object* v_x_2178_){
_start:
{
uint8_t v_res_2179_; lean_object* v_r_2180_; 
v_res_2179_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__28___redArg(v_a_2177_, v_x_2178_);
lean_dec(v_x_2178_);
lean_dec_ref(v_a_2177_);
v_r_2180_ = lean_box(v_res_2179_);
return v_r_2180_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29_spec__41_spec__51___redArg(lean_object* v_x_2181_, lean_object* v_x_2182_){
_start:
{
if (lean_obj_tag(v_x_2182_) == 0)
{
return v_x_2181_;
}
else
{
lean_object* v_key_2183_; lean_object* v_value_2184_; lean_object* v_tail_2185_; lean_object* v___x_2187_; uint8_t v_isShared_2188_; uint8_t v_isSharedCheck_2212_; 
v_key_2183_ = lean_ctor_get(v_x_2182_, 0);
v_value_2184_ = lean_ctor_get(v_x_2182_, 1);
v_tail_2185_ = lean_ctor_get(v_x_2182_, 2);
v_isSharedCheck_2212_ = !lean_is_exclusive(v_x_2182_);
if (v_isSharedCheck_2212_ == 0)
{
v___x_2187_ = v_x_2182_;
v_isShared_2188_ = v_isSharedCheck_2212_;
goto v_resetjp_2186_;
}
else
{
lean_inc(v_tail_2185_);
lean_inc(v_value_2184_);
lean_inc(v_key_2183_);
lean_dec(v_x_2182_);
v___x_2187_ = lean_box(0);
v_isShared_2188_ = v_isSharedCheck_2212_;
goto v_resetjp_2186_;
}
v_resetjp_2186_:
{
lean_object* v_fst_2189_; lean_object* v_snd_2190_; lean_object* v___x_2191_; uint64_t v___x_2192_; uint64_t v___x_2193_; uint64_t v___x_2194_; uint64_t v___x_2195_; uint64_t v___x_2196_; uint64_t v_fold_2197_; uint64_t v___x_2198_; uint64_t v___x_2199_; uint64_t v___x_2200_; size_t v___x_2201_; size_t v___x_2202_; size_t v___x_2203_; size_t v___x_2204_; size_t v___x_2205_; lean_object* v___x_2206_; lean_object* v___x_2208_; 
v_fst_2189_ = lean_ctor_get(v_key_2183_, 0);
v_snd_2190_ = lean_ctor_get(v_key_2183_, 1);
v___x_2191_ = lean_array_get_size(v_x_2181_);
v___x_2192_ = l_String_instHashableRaw_hash(v_fst_2189_);
v___x_2193_ = l_String_instHashableRaw_hash(v_snd_2190_);
v___x_2194_ = lean_uint64_mix_hash(v___x_2192_, v___x_2193_);
v___x_2195_ = 32ULL;
v___x_2196_ = lean_uint64_shift_right(v___x_2194_, v___x_2195_);
v_fold_2197_ = lean_uint64_xor(v___x_2194_, v___x_2196_);
v___x_2198_ = 16ULL;
v___x_2199_ = lean_uint64_shift_right(v_fold_2197_, v___x_2198_);
v___x_2200_ = lean_uint64_xor(v_fold_2197_, v___x_2199_);
v___x_2201_ = lean_uint64_to_usize(v___x_2200_);
v___x_2202_ = lean_usize_of_nat(v___x_2191_);
v___x_2203_ = ((size_t)1ULL);
v___x_2204_ = lean_usize_sub(v___x_2202_, v___x_2203_);
v___x_2205_ = lean_usize_land(v___x_2201_, v___x_2204_);
v___x_2206_ = lean_array_uget_borrowed(v_x_2181_, v___x_2205_);
lean_inc(v___x_2206_);
if (v_isShared_2188_ == 0)
{
lean_ctor_set(v___x_2187_, 2, v___x_2206_);
v___x_2208_ = v___x_2187_;
goto v_reusejp_2207_;
}
else
{
lean_object* v_reuseFailAlloc_2211_; 
v_reuseFailAlloc_2211_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2211_, 0, v_key_2183_);
lean_ctor_set(v_reuseFailAlloc_2211_, 1, v_value_2184_);
lean_ctor_set(v_reuseFailAlloc_2211_, 2, v___x_2206_);
v___x_2208_ = v_reuseFailAlloc_2211_;
goto v_reusejp_2207_;
}
v_reusejp_2207_:
{
lean_object* v___x_2209_; 
v___x_2209_ = lean_array_uset(v_x_2181_, v___x_2205_, v___x_2208_);
v_x_2181_ = v___x_2209_;
v_x_2182_ = v_tail_2185_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29_spec__41___redArg(lean_object* v_i_2213_, lean_object* v_source_2214_, lean_object* v_target_2215_){
_start:
{
lean_object* v___x_2216_; uint8_t v___x_2217_; 
v___x_2216_ = lean_array_get_size(v_source_2214_);
v___x_2217_ = lean_nat_dec_lt(v_i_2213_, v___x_2216_);
if (v___x_2217_ == 0)
{
lean_dec_ref(v_source_2214_);
lean_dec(v_i_2213_);
return v_target_2215_;
}
else
{
lean_object* v_es_2218_; lean_object* v___x_2219_; lean_object* v_source_2220_; lean_object* v_target_2221_; lean_object* v___x_2222_; lean_object* v___x_2223_; 
v_es_2218_ = lean_array_fget(v_source_2214_, v_i_2213_);
v___x_2219_ = lean_box(0);
v_source_2220_ = lean_array_fset(v_source_2214_, v_i_2213_, v___x_2219_);
v_target_2221_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29_spec__41_spec__51___redArg(v_target_2215_, v_es_2218_);
v___x_2222_ = lean_unsigned_to_nat(1u);
v___x_2223_ = lean_nat_add(v_i_2213_, v___x_2222_);
lean_dec(v_i_2213_);
v_i_2213_ = v___x_2223_;
v_source_2214_ = v_source_2220_;
v_target_2215_ = v_target_2221_;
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
if (lean_obj_tag(v_x_2236_) == 0)
{
lean_dec(v_b_2235_);
lean_dec_ref(v_a_2234_);
return v_x_2236_;
}
else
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
if (lean_obj_tag(v___x_2352_) == 0)
{
lean_object* v___x_2353_; 
v___x_2353_ = lean_unsigned_to_nat(0u);
v___y_2349_ = v___x_2353_;
goto v___jp_2348_;
}
else
{
lean_object* v_val_2354_; 
v_val_2354_ = lean_ctor_get(v___x_2352_, 0);
lean_inc(v_val_2354_);
lean_dec_ref_known(v___x_2352_, 1);
v___y_2349_ = v_val_2354_;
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
if (lean_obj_tag(v___x_2350_) == 0)
{
lean_inc(v___y_2349_);
v___y_2332_ = v___y_2349_;
v___y_2333_ = v___y_2349_;
goto v___jp_2331_;
}
else
{
lean_object* v_val_2351_; 
v_val_2351_ = lean_ctor_get(v___x_2350_, 0);
lean_inc(v_val_2351_);
lean_dec_ref_known(v___x_2350_, 1);
v___y_2332_ = v___y_2349_;
v___y_2333_ = v_val_2351_;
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
uint8_t v___x_40966__boxed_2365_; size_t v_sz_boxed_2366_; size_t v_i_boxed_2367_; lean_object* v_res_2368_; 
v___x_40966__boxed_2365_ = lean_unbox(v___x_2358_);
v_sz_boxed_2366_ = lean_unbox_usize(v_sz_2360_);
lean_dec(v_sz_2360_);
v_i_boxed_2367_ = lean_unbox_usize(v_i_2361_);
lean_dec(v_i_2361_);
v_res_2368_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56___redArg(v___x_40966__boxed_2365_, v_as_2359_, v_sz_boxed_2366_, v_i_boxed_2367_, v_b_2362_, v___y_2363_);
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
if (lean_obj_tag(v___x_2412_) == 0)
{
lean_object* v___x_2413_; 
v___x_2413_ = lean_unsigned_to_nat(0u);
v___y_2409_ = v___x_2413_;
goto v___jp_2408_;
}
else
{
lean_object* v_val_2414_; 
v_val_2414_ = lean_ctor_get(v___x_2412_, 0);
lean_inc(v_val_2414_);
lean_dec_ref_known(v___x_2412_, 1);
v___y_2409_ = v_val_2414_;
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
if (lean_obj_tag(v___x_2410_) == 0)
{
lean_inc(v___y_2409_);
v___y_2392_ = v___y_2409_;
v___y_2393_ = v___y_2409_;
goto v___jp_2391_;
}
else
{
lean_object* v_val_2411_; 
v_val_2411_ = lean_ctor_get(v___x_2410_, 0);
lean_inc(v_val_2411_);
lean_dec_ref_known(v___x_2410_, 1);
v___y_2392_ = v___y_2409_;
v___y_2393_ = v_val_2411_;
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
uint8_t v___x_41047__boxed_2426_; size_t v_sz_boxed_2427_; size_t v_i_boxed_2428_; lean_object* v_res_2429_; 
v___x_41047__boxed_2426_ = lean_unbox(v___x_2418_);
v_sz_boxed_2427_ = lean_unbox_usize(v_sz_2420_);
lean_dec(v_sz_2420_);
v_i_boxed_2428_ = lean_unbox_usize(v_i_2421_);
lean_dec(v_i_2421_);
v_res_2429_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46(v___x_41047__boxed_2426_, v_as_2419_, v_sz_boxed_2427_, v_i_boxed_2428_, v_b_2422_, v___y_2423_, v___y_2424_);
lean_dec(v___y_2424_);
lean_dec_ref(v___y_2423_);
lean_dec_ref(v_as_2419_);
return v_res_2429_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32(lean_object* v_init_2430_, uint8_t v___x_2431_, lean_object* v_n_2432_, lean_object* v_b_2433_, lean_object* v___y_2434_, lean_object* v___y_2435_){
_start:
{
if (lean_obj_tag(v_n_2432_) == 0)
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
if (lean_obj_tag(v___x_2442_) == 0)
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
if (lean_obj_tag(v_fst_2447_) == 0)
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
else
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
if (lean_obj_tag(v___x_2471_) == 0)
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
if (lean_obj_tag(v_fst_2476_) == 0)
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
else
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
if (lean_obj_tag(v___x_2512_) == 0)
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
uint8_t v___x_41128__boxed_2551_; size_t v_sz_boxed_2552_; size_t v_i_boxed_2553_; lean_object* v_res_2554_; 
v___x_41128__boxed_2551_ = lean_unbox(v___x_2543_);
v_sz_boxed_2552_ = lean_unbox_usize(v_sz_2545_);
lean_dec(v_sz_2545_);
v_i_boxed_2553_ = lean_unbox_usize(v_i_2546_);
lean_dec(v_i_2546_);
v_res_2554_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__45(v_init_2542_, v___x_41128__boxed_2551_, v_as_2544_, v_sz_boxed_2552_, v_i_boxed_2553_, v_b_2547_, v___y_2548_, v___y_2549_);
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
uint8_t v___x_41148__boxed_2562_; lean_object* v_res_2563_; 
v___x_41148__boxed_2562_ = lean_unbox(v___x_2556_);
v_res_2563_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32(v_init_2555_, v___x_41148__boxed_2562_, v_n_2557_, v_b_2558_, v___y_2559_, v___y_2560_);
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
if (lean_obj_tag(v___x_2606_) == 0)
{
lean_object* v___x_2607_; 
v___x_2607_ = lean_unsigned_to_nat(0u);
v___y_2603_ = v___x_2607_;
goto v___jp_2602_;
}
else
{
lean_object* v_val_2608_; 
v_val_2608_ = lean_ctor_get(v___x_2606_, 0);
lean_inc(v_val_2608_);
lean_dec_ref_known(v___x_2606_, 1);
v___y_2603_ = v_val_2608_;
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
if (lean_obj_tag(v___x_2604_) == 0)
{
lean_inc(v___y_2603_);
v___y_2586_ = v___y_2603_;
v___y_2587_ = v___y_2603_;
goto v___jp_2585_;
}
else
{
lean_object* v_val_2605_; 
v_val_2605_ = lean_ctor_get(v___x_2604_, 0);
lean_inc(v_val_2605_);
lean_dec_ref_known(v___x_2604_, 1);
v___y_2586_ = v___y_2603_;
v___y_2587_ = v_val_2605_;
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
uint8_t v___x_41331__boxed_2619_; size_t v_sz_boxed_2620_; size_t v_i_boxed_2621_; lean_object* v_res_2622_; 
v___x_41331__boxed_2619_ = lean_unbox(v___x_2612_);
v_sz_boxed_2620_ = lean_unbox_usize(v_sz_2614_);
lean_dec(v_sz_2614_);
v_i_boxed_2621_ = lean_unbox_usize(v_i_2615_);
lean_dec(v_i_2615_);
v_res_2622_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33_spec__48___redArg(v___x_41331__boxed_2619_, v_as_2613_, v_sz_boxed_2620_, v_i_boxed_2621_, v_b_2616_, v___y_2617_);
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
if (lean_obj_tag(v___x_2666_) == 0)
{
lean_object* v___x_2667_; 
v___x_2667_ = lean_unsigned_to_nat(0u);
v___y_2663_ = v___x_2667_;
goto v___jp_2662_;
}
else
{
lean_object* v_val_2668_; 
v_val_2668_ = lean_ctor_get(v___x_2666_, 0);
lean_inc(v_val_2668_);
lean_dec_ref_known(v___x_2666_, 1);
v___y_2663_ = v_val_2668_;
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
if (lean_obj_tag(v___x_2664_) == 0)
{
lean_inc(v___y_2663_);
v___y_2646_ = v___y_2663_;
v___y_2647_ = v___y_2663_;
goto v___jp_2645_;
}
else
{
lean_object* v_val_2665_; 
v_val_2665_ = lean_ctor_get(v___x_2664_, 0);
lean_inc(v_val_2665_);
lean_dec_ref_known(v___x_2664_, 1);
v___y_2646_ = v___y_2663_;
v___y_2647_ = v_val_2665_;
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
uint8_t v___x_41411__boxed_2680_; size_t v_sz_boxed_2681_; size_t v_i_boxed_2682_; lean_object* v_res_2683_; 
v___x_41411__boxed_2680_ = lean_unbox(v___x_2672_);
v_sz_boxed_2681_ = lean_unbox_usize(v_sz_2674_);
lean_dec(v_sz_2674_);
v_i_boxed_2682_ = lean_unbox_usize(v_i_2675_);
lean_dec(v_i_2675_);
v_res_2683_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33(v___x_41411__boxed_2680_, v_as_2673_, v_sz_boxed_2681_, v_i_boxed_2682_, v_b_2676_, v___y_2677_, v___y_2678_);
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
if (lean_obj_tag(v___x_2692_) == 0)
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
if (lean_obj_tag(v___x_2706_) == 0)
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
if (lean_obj_tag(v_fst_2711_) == 0)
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
else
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
uint8_t v___x_41492__boxed_2744_; lean_object* v_res_2745_; 
v___x_41492__boxed_2744_ = lean_unbox(v___x_2738_);
v_res_2745_ = l_Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24(v___x_41492__boxed_2744_, v_t_2739_, v_init_2740_, v___y_2741_, v___y_2742_);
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
if (lean_obj_tag(v_x_2794_) == 0)
{
return v_x_2793_;
}
else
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
if (lean_obj_tag(v___x_2825_) == 0)
{
lean_object* v___x_2826_; 
v___x_2826_ = lean_box(0);
return v___x_2826_;
}
else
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
lean_object* v_fst_2842_; lean_object* v_fst_2843_; lean_object* v_fst_2844_; lean_object* v_fst_2845_; lean_object* v___x_2846_; lean_object* v___x_2847_; uint8_t v___x_2848_; 
v_fst_2842_ = lean_ctor_get(v_x_2840_, 0);
v_fst_2843_ = lean_ctor_get(v_x_2841_, 0);
v_fst_2844_ = lean_ctor_get(v_fst_2842_, 0);
v_fst_2845_ = lean_ctor_get(v_fst_2843_, 0);
v___x_2846_ = lean_unsigned_to_nat(1u);
v___x_2847_ = lean_nat_add(v_fst_2844_, v___x_2846_);
v___x_2848_ = lean_nat_dec_le(v___x_2847_, v_fst_2845_);
lean_dec(v___x_2847_);
return v___x_2848_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26___redArg___lam__0___boxed(lean_object* v_x_2849_, lean_object* v_x_2850_){
_start:
{
uint8_t v_res_2851_; lean_object* v_r_2852_; 
v_res_2851_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26___redArg___lam__0(v_x_2849_, v_x_2850_);
lean_dec_ref(v_x_2850_);
lean_dec_ref(v_x_2849_);
v_r_2852_ = lean_box(v_res_2851_);
return v_r_2852_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26_spec__36___redArg(lean_object* v_hi_2853_, lean_object* v_pivot_2854_, lean_object* v_as_2855_, lean_object* v_i_2856_, lean_object* v_k_2857_){
_start:
{
uint8_t v___x_2858_; 
v___x_2858_ = lean_nat_dec_lt(v_k_2857_, v_hi_2853_);
if (v___x_2858_ == 0)
{
lean_object* v___x_2859_; lean_object* v___x_2860_; 
lean_dec(v_k_2857_);
v___x_2859_ = lean_array_fswap(v_as_2855_, v_i_2856_, v_hi_2853_);
v___x_2860_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2860_, 0, v_i_2856_);
lean_ctor_set(v___x_2860_, 1, v___x_2859_);
return v___x_2860_;
}
else
{
lean_object* v___x_2861_; lean_object* v_fst_2862_; lean_object* v_fst_2863_; lean_object* v_fst_2864_; lean_object* v_fst_2865_; lean_object* v___x_2866_; lean_object* v___x_2867_; uint8_t v___x_2868_; 
v___x_2861_ = lean_array_fget_borrowed(v_as_2855_, v_k_2857_);
v_fst_2862_ = lean_ctor_get(v___x_2861_, 0);
v_fst_2863_ = lean_ctor_get(v_pivot_2854_, 0);
v_fst_2864_ = lean_ctor_get(v_fst_2862_, 0);
v_fst_2865_ = lean_ctor_get(v_fst_2863_, 0);
v___x_2866_ = lean_unsigned_to_nat(1u);
v___x_2867_ = lean_nat_add(v_fst_2864_, v___x_2866_);
v___x_2868_ = lean_nat_dec_le(v___x_2867_, v_fst_2865_);
lean_dec(v___x_2867_);
if (v___x_2868_ == 0)
{
lean_object* v___x_2869_; 
v___x_2869_ = lean_nat_add(v_k_2857_, v___x_2866_);
lean_dec(v_k_2857_);
v_k_2857_ = v___x_2869_;
goto _start;
}
else
{
lean_object* v___x_2871_; lean_object* v___x_2872_; lean_object* v___x_2873_; 
v___x_2871_ = lean_array_fswap(v_as_2855_, v_i_2856_, v_k_2857_);
v___x_2872_ = lean_nat_add(v_i_2856_, v___x_2866_);
lean_dec(v_i_2856_);
v___x_2873_ = lean_nat_add(v_k_2857_, v___x_2866_);
lean_dec(v_k_2857_);
v_as_2855_ = v___x_2871_;
v_i_2856_ = v___x_2872_;
v_k_2857_ = v___x_2873_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26_spec__36___redArg___boxed(lean_object* v_hi_2875_, lean_object* v_pivot_2876_, lean_object* v_as_2877_, lean_object* v_i_2878_, lean_object* v_k_2879_){
_start:
{
lean_object* v_res_2880_; 
v_res_2880_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26_spec__36___redArg(v_hi_2875_, v_pivot_2876_, v_as_2877_, v_i_2878_, v_k_2879_);
lean_dec_ref(v_pivot_2876_);
lean_dec(v_hi_2875_);
return v_res_2880_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26___redArg(lean_object* v_n_2881_, lean_object* v_as_2882_, lean_object* v_lo_2883_, lean_object* v_hi_2884_){
_start:
{
lean_object* v___y_2886_; uint8_t v___x_2896_; 
v___x_2896_ = lean_nat_dec_lt(v_lo_2883_, v_hi_2884_);
if (v___x_2896_ == 0)
{
lean_dec(v_lo_2883_);
return v_as_2882_;
}
else
{
lean_object* v___x_2897_; lean_object* v___x_2898_; lean_object* v_mid_2899_; lean_object* v___y_2901_; lean_object* v___y_2907_; lean_object* v___x_2912_; lean_object* v___x_2913_; uint8_t v___x_2914_; 
v___x_2897_ = lean_nat_add(v_lo_2883_, v_hi_2884_);
v___x_2898_ = lean_unsigned_to_nat(1u);
v_mid_2899_ = lean_nat_shiftr(v___x_2897_, v___x_2898_);
lean_dec(v___x_2897_);
v___x_2912_ = lean_array_fget_borrowed(v_as_2882_, v_mid_2899_);
v___x_2913_ = lean_array_fget_borrowed(v_as_2882_, v_lo_2883_);
v___x_2914_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26___redArg___lam__0(v___x_2912_, v___x_2913_);
if (v___x_2914_ == 0)
{
v___y_2907_ = v_as_2882_;
goto v___jp_2906_;
}
else
{
lean_object* v___x_2915_; 
v___x_2915_ = lean_array_fswap(v_as_2882_, v_lo_2883_, v_mid_2899_);
v___y_2907_ = v___x_2915_;
goto v___jp_2906_;
}
v___jp_2900_:
{
lean_object* v___x_2902_; lean_object* v___x_2903_; uint8_t v___x_2904_; 
v___x_2902_ = lean_array_fget_borrowed(v___y_2901_, v_mid_2899_);
v___x_2903_ = lean_array_fget_borrowed(v___y_2901_, v_hi_2884_);
v___x_2904_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26___redArg___lam__0(v___x_2902_, v___x_2903_);
if (v___x_2904_ == 0)
{
lean_dec(v_mid_2899_);
v___y_2886_ = v___y_2901_;
goto v___jp_2885_;
}
else
{
lean_object* v___x_2905_; 
v___x_2905_ = lean_array_fswap(v___y_2901_, v_mid_2899_, v_hi_2884_);
lean_dec(v_mid_2899_);
v___y_2886_ = v___x_2905_;
goto v___jp_2885_;
}
}
v___jp_2906_:
{
lean_object* v___x_2908_; lean_object* v___x_2909_; uint8_t v___x_2910_; 
v___x_2908_ = lean_array_fget_borrowed(v___y_2907_, v_hi_2884_);
v___x_2909_ = lean_array_fget_borrowed(v___y_2907_, v_lo_2883_);
v___x_2910_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26___redArg___lam__0(v___x_2908_, v___x_2909_);
if (v___x_2910_ == 0)
{
v___y_2901_ = v___y_2907_;
goto v___jp_2900_;
}
else
{
lean_object* v___x_2911_; 
v___x_2911_ = lean_array_fswap(v___y_2907_, v_lo_2883_, v_hi_2884_);
v___y_2901_ = v___x_2911_;
goto v___jp_2900_;
}
}
}
v___jp_2885_:
{
lean_object* v_pivot_2887_; lean_object* v___x_2888_; lean_object* v_fst_2889_; lean_object* v_snd_2890_; uint8_t v___x_2891_; 
v_pivot_2887_ = lean_array_fget(v___y_2886_, v_hi_2884_);
lean_inc_n(v_lo_2883_, 2);
v___x_2888_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26_spec__36___redArg(v_hi_2884_, v_pivot_2887_, v___y_2886_, v_lo_2883_, v_lo_2883_);
lean_dec(v_pivot_2887_);
v_fst_2889_ = lean_ctor_get(v___x_2888_, 0);
lean_inc(v_fst_2889_);
v_snd_2890_ = lean_ctor_get(v___x_2888_, 1);
lean_inc(v_snd_2890_);
lean_dec_ref(v___x_2888_);
v___x_2891_ = lean_nat_dec_le(v_hi_2884_, v_fst_2889_);
if (v___x_2891_ == 0)
{
lean_object* v___x_2892_; lean_object* v___x_2893_; lean_object* v___x_2894_; 
v___x_2892_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26___redArg(v_n_2881_, v_snd_2890_, v_lo_2883_, v_fst_2889_);
v___x_2893_ = lean_unsigned_to_nat(1u);
v___x_2894_ = lean_nat_add(v_fst_2889_, v___x_2893_);
lean_dec(v_fst_2889_);
v_as_2882_ = v___x_2892_;
v_lo_2883_ = v___x_2894_;
goto _start;
}
else
{
lean_dec(v_fst_2889_);
lean_dec(v_lo_2883_);
return v_snd_2890_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26___redArg___boxed(lean_object* v_n_2916_, lean_object* v_as_2917_, lean_object* v_lo_2918_, lean_object* v_hi_2919_){
_start:
{
lean_object* v_res_2920_; 
v_res_2920_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26___redArg(v_n_2916_, v_as_2917_, v_lo_2918_, v_hi_2919_);
lean_dec(v_hi_2919_);
lean_dec(v_n_2916_);
return v_res_2920_;
}
}
static lean_object* _init_l_Lean_addTraceAsMessages___at___00main_spec__11___closed__0(void){
_start:
{
lean_object* v___x_2921_; lean_object* v___x_2922_; lean_object* v___x_2923_; 
v___x_2921_ = lean_box(0);
v___x_2922_ = lean_unsigned_to_nat(16u);
v___x_2923_ = lean_mk_array(v___x_2922_, v___x_2921_);
return v___x_2923_;
}
}
static lean_object* _init_l_Lean_addTraceAsMessages___at___00main_spec__11___closed__1(void){
_start:
{
lean_object* v___x_2924_; lean_object* v___x_2925_; lean_object* v_pos2traces_2926_; 
v___x_2924_ = lean_obj_once(&l_Lean_addTraceAsMessages___at___00main_spec__11___closed__0, &l_Lean_addTraceAsMessages___at___00main_spec__11___closed__0_once, _init_l_Lean_addTraceAsMessages___at___00main_spec__11___closed__0);
v___x_2925_ = lean_unsigned_to_nat(0u);
v_pos2traces_2926_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_pos2traces_2926_, 0, v___x_2925_);
lean_ctor_set(v_pos2traces_2926_, 1, v___x_2924_);
return v_pos2traces_2926_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___at___00main_spec__11(lean_object* v___y_2927_, lean_object* v___y_2928_){
_start:
{
lean_object* v_toCold_2933_; lean_object* v_options_2934_; lean_object* v___x_2935_; lean_object* v___x_2936_; 
v_toCold_2933_ = lean_ctor_get(v___y_2927_, 0);
v_options_2934_ = lean_ctor_get(v_toCold_2933_, 2);
v___x_2935_ = l_Lean_trace_profiler_output;
v___x_2936_ = l_Lean_Option_get_x3f___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__19(v_options_2934_, v___x_2935_);
if (lean_obj_tag(v___x_2936_) == 0)
{
lean_object* v___x_2937_; uint8_t v___x_2938_; 
v___x_2937_ = l_Lean_trace_profiler_serve;
v___x_2938_ = l_Lean_Option_get___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__20(v_options_2934_, v___x_2937_);
if (v___x_2938_ == 0)
{
lean_object* v___x_2939_; lean_object* v_a_2940_; lean_object* v___x_2942_; uint8_t v_isShared_2943_; uint8_t v_isSharedCheck_3002_; 
v___x_2939_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg(v___y_2928_);
v_a_2940_ = lean_ctor_get(v___x_2939_, 0);
v_isSharedCheck_3002_ = !lean_is_exclusive(v___x_2939_);
if (v_isSharedCheck_3002_ == 0)
{
v___x_2942_ = v___x_2939_;
v_isShared_2943_ = v_isSharedCheck_3002_;
goto v_resetjp_2941_;
}
else
{
lean_inc(v_a_2940_);
lean_dec(v___x_2939_);
v___x_2942_ = lean_box(0);
v_isShared_2943_ = v_isSharedCheck_3002_;
goto v_resetjp_2941_;
}
v_resetjp_2941_:
{
uint8_t v___x_2944_; 
v___x_2944_ = l_Lean_PersistentArray_isEmpty___redArg(v_a_2940_);
if (v___x_2944_ == 0)
{
lean_object* v___x_2945_; lean_object* v_pos2traces_2946_; lean_object* v___x_2947_; 
lean_del_object(v___x_2942_);
v___x_2945_ = lean_unsigned_to_nat(0u);
v_pos2traces_2946_ = lean_obj_once(&l_Lean_addTraceAsMessages___at___00main_spec__11___closed__1, &l_Lean_addTraceAsMessages___at___00main_spec__11___closed__1_once, _init_l_Lean_addTraceAsMessages___at___00main_spec__11___closed__1);
v___x_2947_ = l_Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24(v___x_2944_, v_a_2940_, v_pos2traces_2946_, v___y_2927_, v___y_2928_);
lean_dec(v_a_2940_);
if (lean_obj_tag(v___x_2947_) == 0)
{
lean_object* v_a_2948_; lean_object* v___y_2950_; lean_object* v___y_2964_; lean_object* v___y_2965_; lean_object* v___y_2966_; lean_object* v___y_2967_; lean_object* v___y_2970_; lean_object* v___y_2971_; lean_object* v___y_2972_; lean_object* v___y_2973_; lean_object* v___y_2976_; lean_object* v_size_2982_; lean_object* v_buckets_2983_; lean_object* v___x_2984_; lean_object* v___x_2985_; uint8_t v___x_2986_; 
v_a_2948_ = lean_ctor_get(v___x_2947_, 0);
lean_inc(v_a_2948_);
lean_dec_ref_known(v___x_2947_, 1);
v_size_2982_ = lean_ctor_get(v_a_2948_, 0);
lean_inc(v_size_2982_);
v_buckets_2983_ = lean_ctor_get(v_a_2948_, 1);
lean_inc_ref(v_buckets_2983_);
lean_dec(v_a_2948_);
v___x_2984_ = lean_mk_empty_array_with_capacity(v_size_2982_);
lean_dec(v_size_2982_);
v___x_2985_ = lean_array_get_size(v_buckets_2983_);
v___x_2986_ = lean_nat_dec_lt(v___x_2945_, v___x_2985_);
if (v___x_2986_ == 0)
{
lean_dec_ref(v_buckets_2983_);
v___y_2976_ = v___x_2984_;
goto v___jp_2975_;
}
else
{
size_t v___x_2987_; size_t v___x_2988_; lean_object* v___x_2989_; 
v___x_2987_ = ((size_t)0ULL);
v___x_2988_ = lean_usize_of_nat(v___x_2985_);
v___x_2989_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__28(v_buckets_2983_, v___x_2987_, v___x_2988_, v___x_2984_);
lean_dec_ref(v_buckets_2983_);
v___y_2976_ = v___x_2989_;
goto v___jp_2975_;
}
v___jp_2949_:
{
lean_object* v___x_2951_; size_t v_sz_2952_; size_t v___x_2953_; lean_object* v___x_2954_; 
v___x_2951_ = lean_box(0);
v_sz_2952_ = lean_array_size(v___y_2950_);
v___x_2953_ = ((size_t)0ULL);
v___x_2954_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__25(v___x_2938_, v___y_2950_, v_sz_2952_, v___x_2953_, v___x_2951_, v___y_2927_, v___y_2928_);
lean_dec_ref(v___y_2950_);
if (lean_obj_tag(v___x_2954_) == 0)
{
lean_object* v___x_2956_; uint8_t v_isShared_2957_; uint8_t v_isSharedCheck_2961_; 
v_isSharedCheck_2961_ = !lean_is_exclusive(v___x_2954_);
if (v_isSharedCheck_2961_ == 0)
{
lean_object* v_unused_2962_; 
v_unused_2962_ = lean_ctor_get(v___x_2954_, 0);
lean_dec(v_unused_2962_);
v___x_2956_ = v___x_2954_;
v_isShared_2957_ = v_isSharedCheck_2961_;
goto v_resetjp_2955_;
}
else
{
lean_dec(v___x_2954_);
v___x_2956_ = lean_box(0);
v_isShared_2957_ = v_isSharedCheck_2961_;
goto v_resetjp_2955_;
}
v_resetjp_2955_:
{
lean_object* v___x_2959_; 
if (v_isShared_2957_ == 0)
{
lean_ctor_set(v___x_2956_, 0, v___x_2951_);
v___x_2959_ = v___x_2956_;
goto v_reusejp_2958_;
}
else
{
lean_object* v_reuseFailAlloc_2960_; 
v_reuseFailAlloc_2960_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2960_, 0, v___x_2951_);
v___x_2959_ = v_reuseFailAlloc_2960_;
goto v_reusejp_2958_;
}
v_reusejp_2958_:
{
return v___x_2959_;
}
}
}
else
{
return v___x_2954_;
}
}
v___jp_2963_:
{
lean_object* v___x_2968_; 
v___x_2968_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26___redArg(v___y_2966_, v___y_2964_, v___y_2965_, v___y_2967_);
lean_dec(v___y_2967_);
lean_dec(v___y_2966_);
v___y_2950_ = v___x_2968_;
goto v___jp_2949_;
}
v___jp_2969_:
{
uint8_t v___x_2974_; 
v___x_2974_ = lean_nat_dec_le(v___y_2973_, v___y_2971_);
if (v___x_2974_ == 0)
{
lean_dec(v___y_2971_);
lean_inc(v___y_2973_);
v___y_2964_ = v___y_2970_;
v___y_2965_ = v___y_2973_;
v___y_2966_ = v___y_2972_;
v___y_2967_ = v___y_2973_;
goto v___jp_2963_;
}
else
{
v___y_2964_ = v___y_2970_;
v___y_2965_ = v___y_2973_;
v___y_2966_ = v___y_2972_;
v___y_2967_ = v___y_2971_;
goto v___jp_2963_;
}
}
v___jp_2975_:
{
lean_object* v___x_2977_; uint8_t v___x_2978_; 
v___x_2977_ = lean_array_get_size(v___y_2976_);
v___x_2978_ = lean_nat_dec_eq(v___x_2977_, v___x_2945_);
if (v___x_2978_ == 0)
{
lean_object* v___x_2979_; lean_object* v___x_2980_; uint8_t v___x_2981_; 
v___x_2979_ = lean_unsigned_to_nat(1u);
v___x_2980_ = lean_nat_sub(v___x_2977_, v___x_2979_);
v___x_2981_ = lean_nat_dec_le(v___x_2945_, v___x_2980_);
if (v___x_2981_ == 0)
{
lean_inc(v___x_2980_);
v___y_2970_ = v___y_2976_;
v___y_2971_ = v___x_2980_;
v___y_2972_ = v___x_2977_;
v___y_2973_ = v___x_2980_;
goto v___jp_2969_;
}
else
{
v___y_2970_ = v___y_2976_;
v___y_2971_ = v___x_2980_;
v___y_2972_ = v___x_2977_;
v___y_2973_ = v___x_2945_;
goto v___jp_2969_;
}
}
else
{
v___y_2950_ = v___y_2976_;
goto v___jp_2949_;
}
}
}
else
{
lean_object* v_a_2990_; lean_object* v___x_2992_; uint8_t v_isShared_2993_; uint8_t v_isSharedCheck_2997_; 
v_a_2990_ = lean_ctor_get(v___x_2947_, 0);
v_isSharedCheck_2997_ = !lean_is_exclusive(v___x_2947_);
if (v_isSharedCheck_2997_ == 0)
{
v___x_2992_ = v___x_2947_;
v_isShared_2993_ = v_isSharedCheck_2997_;
goto v_resetjp_2991_;
}
else
{
lean_inc(v_a_2990_);
lean_dec(v___x_2947_);
v___x_2992_ = lean_box(0);
v_isShared_2993_ = v_isSharedCheck_2997_;
goto v_resetjp_2991_;
}
v_resetjp_2991_:
{
lean_object* v___x_2995_; 
if (v_isShared_2993_ == 0)
{
v___x_2995_ = v___x_2992_;
goto v_reusejp_2994_;
}
else
{
lean_object* v_reuseFailAlloc_2996_; 
v_reuseFailAlloc_2996_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2996_, 0, v_a_2990_);
v___x_2995_ = v_reuseFailAlloc_2996_;
goto v_reusejp_2994_;
}
v_reusejp_2994_:
{
return v___x_2995_;
}
}
}
}
else
{
lean_object* v___x_2998_; lean_object* v___x_3000_; 
lean_dec(v_a_2940_);
v___x_2998_ = lean_box(0);
if (v_isShared_2943_ == 0)
{
lean_ctor_set(v___x_2942_, 0, v___x_2998_);
v___x_3000_ = v___x_2942_;
goto v_reusejp_2999_;
}
else
{
lean_object* v_reuseFailAlloc_3001_; 
v_reuseFailAlloc_3001_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3001_, 0, v___x_2998_);
v___x_3000_ = v_reuseFailAlloc_3001_;
goto v_reusejp_2999_;
}
v_reusejp_2999_:
{
return v___x_3000_;
}
}
}
}
else
{
goto v___jp_2930_;
}
}
else
{
lean_dec_ref_known(v___x_2936_, 1);
goto v___jp_2930_;
}
v___jp_2930_:
{
lean_object* v___x_2931_; lean_object* v___x_2932_; 
v___x_2931_ = lean_box(0);
v___x_2932_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2932_, 0, v___x_2931_);
return v___x_2932_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___at___00main_spec__11___boxed(lean_object* v___y_3003_, lean_object* v___y_3004_, lean_object* v___y_3005_){
_start:
{
lean_object* v_res_3006_; 
v_res_3006_ = l_Lean_addTraceAsMessages___at___00main_spec__11(v___y_3003_, v___y_3004_);
lean_dec(v___y_3004_);
lean_dec_ref(v___y_3003_);
return v_res_3006_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__12(lean_object* v_as_3007_, size_t v_sz_3008_, size_t v_i_3009_, lean_object* v_b_3010_, lean_object* v___y_3011_, lean_object* v___y_3012_){
_start:
{
uint8_t v___x_3014_; 
v___x_3014_ = lean_usize_dec_lt(v_i_3009_, v_sz_3008_);
if (v___x_3014_ == 0)
{
lean_object* v___x_3015_; 
v___x_3015_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3015_, 0, v_b_3010_);
return v___x_3015_;
}
else
{
lean_object* v___x_3016_; lean_object* v_a_3017_; lean_object* v___x_3018_; lean_object* v___x_3019_; 
v___x_3016_ = lean_box(0);
v_a_3017_ = lean_array_uget_borrowed(v_as_3007_, v_i_3009_);
v___x_3018_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_3011_);
lean_inc(v_a_3017_);
v___x_3019_ = l_Lean_Compiler_LCNF_resumeCompilation(v_a_3017_, v___x_3018_, v___y_3011_, v___y_3012_);
if (lean_obj_tag(v___x_3019_) == 0)
{
lean_object* v___x_3020_; 
lean_dec_ref_known(v___x_3019_, 1);
v___x_3020_ = l_Lean_addTraceAsMessages___at___00main_spec__11(v___y_3011_, v___y_3012_);
if (lean_obj_tag(v___x_3020_) == 0)
{
size_t v___x_3021_; size_t v___x_3022_; 
lean_dec_ref_known(v___x_3020_, 1);
v___x_3021_ = ((size_t)1ULL);
v___x_3022_ = lean_usize_add(v_i_3009_, v___x_3021_);
v_i_3009_ = v___x_3022_;
v_b_3010_ = v___x_3016_;
goto _start;
}
else
{
return v___x_3020_;
}
}
else
{
lean_object* v_a_3024_; lean_object* v___x_3025_; 
v_a_3024_ = lean_ctor_get(v___x_3019_, 0);
lean_inc(v_a_3024_);
lean_dec_ref_known(v___x_3019_, 1);
v___x_3025_ = l_Lean_addTraceAsMessages___at___00main_spec__11(v___y_3011_, v___y_3012_);
if (lean_obj_tag(v___x_3025_) == 0)
{
lean_object* v___x_3027_; uint8_t v_isShared_3028_; uint8_t v_isSharedCheck_3032_; 
v_isSharedCheck_3032_ = !lean_is_exclusive(v___x_3025_);
if (v_isSharedCheck_3032_ == 0)
{
lean_object* v_unused_3033_; 
v_unused_3033_ = lean_ctor_get(v___x_3025_, 0);
lean_dec(v_unused_3033_);
v___x_3027_ = v___x_3025_;
v_isShared_3028_ = v_isSharedCheck_3032_;
goto v_resetjp_3026_;
}
else
{
lean_dec(v___x_3025_);
v___x_3027_ = lean_box(0);
v_isShared_3028_ = v_isSharedCheck_3032_;
goto v_resetjp_3026_;
}
v_resetjp_3026_:
{
lean_object* v___x_3030_; 
if (v_isShared_3028_ == 0)
{
lean_ctor_set_tag(v___x_3027_, 1);
lean_ctor_set(v___x_3027_, 0, v_a_3024_);
v___x_3030_ = v___x_3027_;
goto v_reusejp_3029_;
}
else
{
lean_object* v_reuseFailAlloc_3031_; 
v_reuseFailAlloc_3031_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3031_, 0, v_a_3024_);
v___x_3030_ = v_reuseFailAlloc_3031_;
goto v_reusejp_3029_;
}
v_reusejp_3029_:
{
return v___x_3030_;
}
}
}
else
{
lean_dec(v_a_3024_);
return v___x_3025_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__12___boxed(lean_object* v_as_3034_, lean_object* v_sz_3035_, lean_object* v_i_3036_, lean_object* v_b_3037_, lean_object* v___y_3038_, lean_object* v___y_3039_, lean_object* v___y_3040_){
_start:
{
size_t v_sz_boxed_3041_; size_t v_i_boxed_3042_; lean_object* v_res_3043_; 
v_sz_boxed_3041_ = lean_unbox_usize(v_sz_3035_);
lean_dec(v_sz_3035_);
v_i_boxed_3042_ = lean_unbox_usize(v_i_3036_);
lean_dec(v_i_3036_);
v_res_3043_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__12(v_as_3034_, v_sz_boxed_3041_, v_i_boxed_3042_, v_b_3037_, v___y_3038_, v___y_3039_);
lean_dec(v___y_3039_);
lean_dec_ref(v___y_3038_);
lean_dec_ref(v_as_3034_);
return v_res_3043_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__14(lean_object* v_as_3044_, size_t v_sz_3045_, size_t v_i_3046_, lean_object* v_b_3047_, lean_object* v___y_3048_, lean_object* v___y_3049_){
_start:
{
uint8_t v___x_3051_; 
v___x_3051_ = lean_usize_dec_lt(v_i_3046_, v_sz_3045_);
if (v___x_3051_ == 0)
{
lean_object* v___x_3052_; 
v___x_3052_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3052_, 0, v_b_3047_);
return v___x_3052_;
}
else
{
lean_object* v_a_3053_; lean_object* v_declNames_3054_; lean_object* v___x_3055_; size_t v_sz_3056_; size_t v___x_3057_; lean_object* v___x_3058_; 
v_a_3053_ = lean_array_uget_borrowed(v_as_3044_, v_i_3046_);
v_declNames_3054_ = lean_ctor_get(v_a_3053_, 0);
v___x_3055_ = lean_box(0);
v_sz_3056_ = lean_array_size(v_declNames_3054_);
v___x_3057_ = ((size_t)0ULL);
v___x_3058_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__12(v_declNames_3054_, v_sz_3056_, v___x_3057_, v___x_3055_, v___y_3048_, v___y_3049_);
if (lean_obj_tag(v___x_3058_) == 0)
{
lean_object* v___x_3059_; 
lean_dec_ref_known(v___x_3058_, 1);
v___x_3059_ = l_Lean_Core_getAndEmptyMessageLog___redArg(v___y_3049_);
if (lean_obj_tag(v___x_3059_) == 0)
{
lean_object* v_a_3060_; lean_object* v_unreported_3061_; lean_object* v___x_3062_; 
v_a_3060_ = lean_ctor_get(v___x_3059_, 0);
lean_inc(v_a_3060_);
lean_dec_ref_known(v___x_3059_, 1);
v_unreported_3061_ = lean_ctor_get(v_a_3060_, 1);
lean_inc_ref(v_unreported_3061_);
lean_dec(v_a_3060_);
v___x_3062_ = l_Lean_PersistentArray_forIn___at___00main_spec__13(v_unreported_3061_, v___x_3055_, v___y_3048_, v___y_3049_);
lean_dec_ref(v_unreported_3061_);
if (lean_obj_tag(v___x_3062_) == 0)
{
size_t v___x_3063_; size_t v___x_3064_; 
lean_dec_ref_known(v___x_3062_, 1);
v___x_3063_ = ((size_t)1ULL);
v___x_3064_ = lean_usize_add(v_i_3046_, v___x_3063_);
v_i_3046_ = v___x_3064_;
v_b_3047_ = v___x_3055_;
goto _start;
}
else
{
return v___x_3062_;
}
}
else
{
lean_object* v_a_3066_; lean_object* v___x_3068_; uint8_t v_isShared_3069_; uint8_t v_isSharedCheck_3073_; 
v_a_3066_ = lean_ctor_get(v___x_3059_, 0);
v_isSharedCheck_3073_ = !lean_is_exclusive(v___x_3059_);
if (v_isSharedCheck_3073_ == 0)
{
v___x_3068_ = v___x_3059_;
v_isShared_3069_ = v_isSharedCheck_3073_;
goto v_resetjp_3067_;
}
else
{
lean_inc(v_a_3066_);
lean_dec(v___x_3059_);
v___x_3068_ = lean_box(0);
v_isShared_3069_ = v_isSharedCheck_3073_;
goto v_resetjp_3067_;
}
v_resetjp_3067_:
{
lean_object* v___x_3071_; 
if (v_isShared_3069_ == 0)
{
v___x_3071_ = v___x_3068_;
goto v_reusejp_3070_;
}
else
{
lean_object* v_reuseFailAlloc_3072_; 
v_reuseFailAlloc_3072_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3072_, 0, v_a_3066_);
v___x_3071_ = v_reuseFailAlloc_3072_;
goto v_reusejp_3070_;
}
v_reusejp_3070_:
{
return v___x_3071_;
}
}
}
}
else
{
return v___x_3058_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__14___boxed(lean_object* v_as_3074_, lean_object* v_sz_3075_, lean_object* v_i_3076_, lean_object* v_b_3077_, lean_object* v___y_3078_, lean_object* v___y_3079_, lean_object* v___y_3080_){
_start:
{
size_t v_sz_boxed_3081_; size_t v_i_boxed_3082_; lean_object* v_res_3083_; 
v_sz_boxed_3081_ = lean_unbox_usize(v_sz_3075_);
lean_dec(v_sz_3075_);
v_i_boxed_3082_ = lean_unbox_usize(v_i_3076_);
lean_dec(v_i_3076_);
v_res_3083_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__14(v_as_3074_, v_sz_boxed_3081_, v_i_boxed_3082_, v_b_3077_, v___y_3078_, v___y_3079_);
lean_dec(v___y_3079_);
lean_dec_ref(v___y_3078_);
lean_dec_ref(v_as_3074_);
return v_res_3083_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__20___lam__0(lean_object* v_addEntryFn_3084_, lean_object* v___x_3085_, lean_object* v_s_3086_){
_start:
{
lean_object* v_importedEntries_3087_; lean_object* v_state_3088_; lean_object* v___x_3090_; uint8_t v_isShared_3091_; uint8_t v_isSharedCheck_3096_; 
v_importedEntries_3087_ = lean_ctor_get(v_s_3086_, 0);
v_state_3088_ = lean_ctor_get(v_s_3086_, 1);
v_isSharedCheck_3096_ = !lean_is_exclusive(v_s_3086_);
if (v_isSharedCheck_3096_ == 0)
{
v___x_3090_ = v_s_3086_;
v_isShared_3091_ = v_isSharedCheck_3096_;
goto v_resetjp_3089_;
}
else
{
lean_inc(v_state_3088_);
lean_inc(v_importedEntries_3087_);
lean_dec(v_s_3086_);
v___x_3090_ = lean_box(0);
v_isShared_3091_ = v_isSharedCheck_3096_;
goto v_resetjp_3089_;
}
v_resetjp_3089_:
{
lean_object* v_state_3092_; lean_object* v___x_3094_; 
v_state_3092_ = lean_apply_2(v_addEntryFn_3084_, v_state_3088_, v___x_3085_);
if (v_isShared_3091_ == 0)
{
lean_ctor_set(v___x_3090_, 1, v_state_3092_);
v___x_3094_ = v___x_3090_;
goto v_reusejp_3093_;
}
else
{
lean_object* v_reuseFailAlloc_3095_; 
v_reuseFailAlloc_3095_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3095_, 0, v_importedEntries_3087_);
lean_ctor_set(v_reuseFailAlloc_3095_, 1, v_state_3092_);
v___x_3094_ = v_reuseFailAlloc_3095_;
goto v_reusejp_3093_;
}
v_reusejp_3093_:
{
return v___x_3094_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__20(lean_object* v_as_3097_, size_t v_i_3098_, size_t v_stop_3099_, lean_object* v_b_3100_){
_start:
{
lean_object* v___y_3102_; uint8_t v___x_3106_; 
v___x_3106_ = lean_usize_dec_eq(v_i_3098_, v_stop_3099_);
if (v___x_3106_ == 0)
{
lean_object* v___x_3107_; lean_object* v_toEnvExtension_3108_; lean_object* v_addEntryFn_3109_; lean_object* v_asyncMode_3110_; uint8_t v_logWrites_3111_; lean_object* v___x_3112_; lean_object* v___x_3113_; lean_object* v___f_3114_; uint8_t v___x_3115_; 
v___x_3107_ = l_Lean_Compiler_LCNF_impureSigExt;
v_toEnvExtension_3108_ = lean_ctor_get(v___x_3107_, 0);
v_addEntryFn_3109_ = lean_ctor_get(v___x_3107_, 3);
v_asyncMode_3110_ = lean_ctor_get(v_toEnvExtension_3108_, 2);
v_logWrites_3111_ = lean_ctor_get_uint8(v_toEnvExtension_3108_, sizeof(void*)*6);
v___x_3112_ = lean_box(0);
v___x_3113_ = lean_array_uget_borrowed(v_as_3097_, v_i_3098_);
lean_inc(v___x_3113_);
lean_inc(v_addEntryFn_3109_);
v___f_3114_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__20___lam__0), 3, 2);
lean_closure_set(v___f_3114_, 0, v_addEntryFn_3109_);
lean_closure_set(v___f_3114_, 1, v___x_3113_);
v___x_3115_ = 1;
if (v_logWrites_3111_ == 0)
{
lean_object* v___x_3116_; 
lean_inc_ref(v_toEnvExtension_3108_);
v___x_3116_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore___redArg(v_toEnvExtension_3108_, v_b_3100_, v___f_3114_, v_asyncMode_3110_, v___x_3112_, v___x_3115_);
v___y_3102_ = v___x_3116_;
goto v___jp_3101_;
}
else
{
lean_object* v___x_3117_; lean_object* v___x_3118_; 
lean_inc_ref_n(v_toEnvExtension_3108_, 2);
v___x_3117_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite___redArg(v_toEnvExtension_3108_, v_b_3100_);
lean_dec_ref(v_b_3100_);
v___x_3118_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore___redArg(v_toEnvExtension_3108_, v___x_3117_, v___f_3114_, v_asyncMode_3110_, v___x_3112_, v___x_3115_);
v___y_3102_ = v___x_3118_;
goto v___jp_3101_;
}
}
else
{
return v_b_3100_;
}
v___jp_3101_:
{
size_t v___x_3103_; size_t v___x_3104_; 
v___x_3103_ = ((size_t)1ULL);
v___x_3104_ = lean_usize_add(v_i_3098_, v___x_3103_);
v_i_3098_ = v___x_3104_;
v_b_3100_ = v___y_3102_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__20___boxed(lean_object* v_as_3119_, lean_object* v_i_3120_, lean_object* v_stop_3121_, lean_object* v_b_3122_){
_start:
{
size_t v_i_boxed_3123_; size_t v_stop_boxed_3124_; lean_object* v_res_3125_; 
v_i_boxed_3123_ = lean_unbox_usize(v_i_3120_);
lean_dec(v_i_3120_);
v_stop_boxed_3124_ = lean_unbox_usize(v_stop_3121_);
lean_dec(v_stop_3121_);
v_res_3125_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__20(v_as_3119_, v_i_boxed_3123_, v_stop_boxed_3124_, v_b_3122_);
lean_dec_ref(v_as_3119_);
return v_res_3125_;
}
}
static lean_object* _init_l_main___closed__1(void){
_start:
{
lean_object* v___x_3127_; 
v___x_3127_ = l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___redArg();
return v___x_3127_;
}
}
static lean_object* _init_l_main___closed__2(void){
_start:
{
lean_object* v___x_3128_; lean_object* v___x_3129_; 
v___x_3128_ = l_Lean_instInhabitedClassState_default;
v___x_3129_ = lean_thunk_pure(v___x_3128_);
return v___x_3129_;
}
}
static lean_object* _init_l_main___closed__3(void){
_start:
{
lean_object* v___x_3130_; lean_object* v___x_3131_; lean_object* v___x_3132_; 
v___x_3130_ = lean_obj_once(&l_main___closed__2, &l_main___closed__2_once, _init_l_main___closed__2);
v___x_3131_ = lean_box(0);
v___x_3132_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3132_, 0, v___x_3131_);
lean_ctor_set(v___x_3132_, 1, v___x_3130_);
return v___x_3132_;
}
}
static lean_object* _init_l_main___closed__4(void){
_start:
{
lean_object* v___x_3133_; lean_object* v___x_3134_; 
v___x_3133_ = l_Lean_Meta_Match_Extension_instInhabitedState;
v___x_3134_ = lean_thunk_pure(v___x_3133_);
return v___x_3134_;
}
}
static lean_object* _init_l_main___closed__5(void){
_start:
{
lean_object* v___x_3135_; lean_object* v___x_3136_; lean_object* v___x_3137_; 
v___x_3135_ = lean_obj_once(&l_main___closed__4, &l_main___closed__4_once, _init_l_main___closed__4);
v___x_3136_ = lean_box(0);
v___x_3137_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3137_, 0, v___x_3136_);
lean_ctor_set(v___x_3137_, 1, v___x_3135_);
return v___x_3137_;
}
}
static lean_object* _init_l_main___closed__6(void){
_start:
{
lean_object* v___x_3138_; 
v___x_3138_ = l_Lean_PersistentHashMap_instInhabited___redArg();
return v___x_3138_;
}
}
static lean_object* _init_l_main___closed__7(void){
_start:
{
lean_object* v___x_3139_; lean_object* v___x_3140_; 
v___x_3139_ = lean_obj_once(&l_main___closed__6, &l_main___closed__6_once, _init_l_main___closed__6);
v___x_3140_ = lean_thunk_pure(v___x_3139_);
return v___x_3140_;
}
}
static lean_object* _init_l_main___closed__8(void){
_start:
{
lean_object* v___x_3141_; lean_object* v___x_3142_; lean_object* v___x_3143_; 
v___x_3141_ = lean_obj_once(&l_main___closed__7, &l_main___closed__7_once, _init_l_main___closed__7);
v___x_3142_ = lean_box(0);
v___x_3143_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3143_, 0, v___x_3142_);
lean_ctor_set(v___x_3143_, 1, v___x_3141_);
return v___x_3143_;
}
}
static lean_object* _init_l_main___closed__9(void){
_start:
{
lean_object* v___x_3144_; lean_object* v___x_3145_; 
v___x_3144_ = lean_obj_once(&l_main___closed__8, &l_main___closed__8_once, _init_l_main___closed__8);
v___x_3145_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_3144_);
return v___x_3145_;
}
}
static lean_object* _init_l_main___closed__10(void){
_start:
{
lean_object* v___x_3146_; 
v___x_3146_ = l_Array_instInhabited___redArg();
return v___x_3146_;
}
}
static lean_object* _init_l_main___closed__11(void){
_start:
{
lean_object* v___x_3147_; lean_object* v___x_3148_; 
v___x_3147_ = lean_box(1);
v___x_3148_ = lean_thunk_pure(v___x_3147_);
return v___x_3148_;
}
}
static lean_object* _init_l_main___closed__12(void){
_start:
{
lean_object* v___x_3149_; lean_object* v___x_3150_; lean_object* v___x_3151_; 
v___x_3149_ = lean_obj_once(&l_main___closed__11, &l_main___closed__11_once, _init_l_main___closed__11);
v___x_3150_ = lean_box(0);
v___x_3151_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3151_, 0, v___x_3150_);
lean_ctor_set(v___x_3151_, 1, v___x_3149_);
return v___x_3151_;
}
}
static lean_object* _init_l_main___closed__21(void){
_start:
{
lean_object* v___x_3161_; lean_object* v___x_3162_; lean_object* v___x_3163_; lean_object* v___x_3164_; lean_object* v___x_3165_; lean_object* v___x_3166_; 
v___x_3161_ = ((lean_object*)(l_main___closed__20));
v___x_3162_ = lean_unsigned_to_nat(27u);
v___x_3163_ = lean_unsigned_to_nat(160u);
v___x_3164_ = ((lean_object*)(l_main___closed__19));
v___x_3165_ = ((lean_object*)(l_main___closed__18));
v___x_3166_ = l_mkPanicMessageWithDecl(v___x_3165_, v___x_3164_, v___x_3163_, v___x_3162_, v___x_3161_);
return v___x_3166_;
}
}
static lean_object* _init_l_main___closed__23(void){
_start:
{
lean_object* v___x_3168_; lean_object* v___x_3169_; lean_object* v___x_3170_; lean_object* v___x_3171_; lean_object* v___x_3172_; lean_object* v___x_3173_; 
v___x_3168_ = ((lean_object*)(l_main___closed__20));
v___x_3169_ = lean_unsigned_to_nat(51u);
v___x_3170_ = lean_unsigned_to_nat(133u);
v___x_3171_ = ((lean_object*)(l_main___closed__19));
v___x_3172_ = ((lean_object*)(l_main___closed__18));
v___x_3173_ = l_mkPanicMessageWithDecl(v___x_3172_, v___x_3171_, v___x_3170_, v___x_3169_, v___x_3168_);
return v___x_3173_;
}
}
static lean_object* _init_l_main___closed__24(void){
_start:
{
lean_object* v___x_3174_; lean_object* v___x_3175_; lean_object* v___x_3176_; 
v___x_3174_ = lean_unsigned_to_nat(1u);
v___x_3175_ = l_Lean_firstFrontendMacroScope;
v___x_3176_ = lean_nat_add(v___x_3175_, v___x_3174_);
return v___x_3176_;
}
}
static lean_object* _init_l_main___closed__28(void){
_start:
{
lean_object* v___x_3183_; uint64_t v___x_3184_; lean_object* v___x_3185_; 
v___x_3183_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__1);
v___x_3184_ = 0ULL;
v___x_3185_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_3185_, 0, v___x_3183_);
lean_ctor_set_uint64(v___x_3185_, sizeof(void*)*1, v___x_3184_);
return v___x_3185_;
}
}
static lean_object* _init_l_main___closed__29(void){
_start:
{
lean_object* v___x_3186_; lean_object* v___x_3187_; 
v___x_3186_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00main_spec__15_spec__35_spec__49_spec__62___closed__0);
v___x_3187_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3187_, 0, v___x_3186_);
return v___x_3187_;
}
}
static lean_object* _init_l_main___closed__30(void){
_start:
{
lean_object* v___x_3188_; lean_object* v___x_3189_; 
v___x_3188_ = lean_obj_once(&l_main___closed__29, &l_main___closed__29_once, _init_l_main___closed__29);
v___x_3189_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3189_, 0, v___x_3188_);
lean_ctor_set(v___x_3189_, 1, v___x_3188_);
return v___x_3189_;
}
}
static lean_object* _init_l_main___closed__32(void){
_start:
{
lean_object* v___x_3192_; lean_object* v___x_3193_; lean_object* v___x_3194_; lean_object* v___x_3195_; 
v___x_3192_ = lean_unsigned_to_nat(0u);
v___x_3193_ = l_Lean_Options_empty;
v___x_3194_ = ((lean_object*)(l_main___closed__31));
v___x_3195_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_3195_, 0, v___x_3194_);
lean_ctor_set(v___x_3195_, 1, v___x_3193_);
lean_ctor_set(v___x_3195_, 2, v___x_3194_);
lean_ctor_set(v___x_3195_, 3, v___x_3192_);
lean_ctor_set(v___x_3195_, 4, v___x_3192_);
lean_ctor_set(v___x_3195_, 5, v___x_3192_);
lean_ctor_set(v___x_3195_, 6, v___x_3194_);
lean_ctor_set(v___x_3195_, 7, v___x_3194_);
return v___x_3195_;
}
}
static lean_object* _init_l_main___closed__33(void){
_start:
{
lean_object* v___x_3196_; lean_object* v___x_3197_; lean_object* v___x_3198_; 
v___x_3196_ = l_Lean_NameSet_empty;
v___x_3197_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__1);
v___x_3198_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3198_, 0, v___x_3197_);
lean_ctor_set(v___x_3198_, 1, v___x_3197_);
lean_ctor_set(v___x_3198_, 2, v___x_3196_);
return v___x_3198_;
}
}
static lean_object* _init_l_main___closed__34(void){
_start:
{
lean_object* v___x_3199_; lean_object* v___x_3200_; uint8_t v___x_3201_; lean_object* v___x_3202_; 
v___x_3199_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg___closed__1);
v___x_3200_ = lean_obj_once(&l_main___closed__29, &l_main___closed__29_once, _init_l_main___closed__29);
v___x_3201_ = 1;
v___x_3202_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_3202_, 0, v___x_3200_);
lean_ctor_set(v___x_3202_, 1, v___x_3200_);
lean_ctor_set(v___x_3202_, 2, v___x_3199_);
lean_ctor_set_uint8(v___x_3202_, sizeof(void*)*3, v___x_3201_);
return v___x_3202_;
}
}
static uint8_t _init_l_main___closed__38(void){
_start:
{
uint8_t v___x_3207_; uint8_t v___x_3208_; uint8_t v___x_3209_; 
v___x_3207_ = 2;
v___x_3208_ = 0;
v___x_3209_ = l_Lean_instOrdOLeanLevel_ord(v___x_3208_, v___x_3207_);
return v___x_3209_;
}
}
static lean_object* _init_l_main___boxed__const__1(void){
_start:
{
uint32_t v___x_3210_; lean_object* v___x_3211_; 
v___x_3210_ = 1;
v___x_3211_ = lean_box_uint32(v___x_3210_);
return v___x_3211_;
}
}
static lean_object* _init_l_main___boxed__const__2(void){
_start:
{
uint32_t v___x_3212_; lean_object* v___x_3213_; 
v___x_3212_ = 0;
v___x_3213_ = lean_box_uint32(v___x_3212_);
return v___x_3213_;
}
}
LEAN_EXPORT lean_object* _lean_main(lean_object* v_args_3214_){
_start:
{
if (lean_obj_tag(v_args_3214_) == 1)
{
lean_object* v_tail_3239_; 
v_tail_3239_ = lean_ctor_get(v_args_3214_, 1);
lean_inc(v_tail_3239_);
if (lean_obj_tag(v_tail_3239_) == 1)
{
lean_object* v_tail_3240_; 
v_tail_3240_ = lean_ctor_get(v_tail_3239_, 1);
lean_inc(v_tail_3240_);
if (lean_obj_tag(v_tail_3240_) == 1)
{
lean_object* v_head_3241_; lean_object* v___x_3243_; uint8_t v_isShared_3244_; uint8_t v_isSharedCheck_3930_; 
v_head_3241_ = lean_ctor_get(v_args_3214_, 0);
v_isSharedCheck_3930_ = !lean_is_exclusive(v_args_3214_);
if (v_isSharedCheck_3930_ == 0)
{
lean_object* v_unused_3931_; 
v_unused_3931_ = lean_ctor_get(v_args_3214_, 1);
lean_dec(v_unused_3931_);
v___x_3243_ = v_args_3214_;
v_isShared_3244_ = v_isSharedCheck_3930_;
goto v_resetjp_3242_;
}
else
{
lean_inc(v_head_3241_);
lean_dec(v_args_3214_);
v___x_3243_ = lean_box(0);
v_isShared_3244_ = v_isSharedCheck_3930_;
goto v_resetjp_3242_;
}
v_resetjp_3242_:
{
lean_object* v_head_3245_; lean_object* v___x_3247_; uint8_t v_isShared_3248_; uint8_t v_isSharedCheck_3928_; 
v_head_3245_ = lean_ctor_get(v_tail_3239_, 0);
v_isSharedCheck_3928_ = !lean_is_exclusive(v_tail_3239_);
if (v_isSharedCheck_3928_ == 0)
{
lean_object* v_unused_3929_; 
v_unused_3929_ = lean_ctor_get(v_tail_3239_, 1);
lean_dec(v_unused_3929_);
v___x_3247_ = v_tail_3239_;
v_isShared_3248_ = v_isSharedCheck_3928_;
goto v_resetjp_3246_;
}
else
{
lean_inc(v_head_3245_);
lean_dec(v_tail_3239_);
v___x_3247_ = lean_box(0);
v_isShared_3248_ = v_isSharedCheck_3928_;
goto v_resetjp_3246_;
}
v_resetjp_3246_:
{
lean_object* v_head_3249_; lean_object* v_tail_3250_; lean_object* v___x_3252_; uint8_t v_isShared_3253_; uint8_t v_isSharedCheck_3927_; 
v_head_3249_ = lean_ctor_get(v_tail_3240_, 0);
v_tail_3250_ = lean_ctor_get(v_tail_3240_, 1);
v_isSharedCheck_3927_ = !lean_is_exclusive(v_tail_3240_);
if (v_isSharedCheck_3927_ == 0)
{
v___x_3252_ = v_tail_3240_;
v_isShared_3253_ = v_isSharedCheck_3927_;
goto v_resetjp_3251_;
}
else
{
lean_inc(v_tail_3250_);
lean_inc(v_head_3249_);
lean_dec(v_tail_3240_);
v___x_3252_ = lean_box(0);
v_isShared_3253_ = v_isSharedCheck_3927_;
goto v_resetjp_3251_;
}
v_resetjp_3251_:
{
lean_object* v___x_3254_; lean_object* v___x_3255_; lean_object* v___x_3256_; lean_object* v___x_3257_; lean_object* v___x_3258_; lean_object* v___x_3259_; lean_object* v___x_3260_; lean_object* v___x_3261_; lean_object* v___x_3262_; lean_object* v___x_3263_; 
v___x_3254_ = lean_obj_once(&l_main___closed__1, &l_main___closed__1_once, _init_l_main___closed__1);
v___x_3255_ = lean_box(0);
v___x_3256_ = lean_obj_once(&l_main___closed__3, &l_main___closed__3_once, _init_l_main___closed__3);
v___x_3257_ = lean_obj_once(&l_main___closed__5, &l_main___closed__5_once, _init_l_main___closed__5);
v___x_3258_ = lean_obj_once(&l_main___closed__6, &l_main___closed__6_once, _init_l_main___closed__6);
v___x_3259_ = lean_obj_once(&l_main___closed__9, &l_main___closed__9_once, _init_l_main___closed__9);
v___x_3260_ = lean_obj_once(&l_main___closed__10, &l_main___closed__10_once, _init_l_main___closed__10);
v___x_3261_ = lean_box(1);
v___x_3262_ = lean_obj_once(&l_main___closed__12, &l_main___closed__12_once, _init_l_main___closed__12);
v___x_3263_ = l_Lean_ModuleSetup_load(v_head_3241_);
lean_dec(v_head_3241_);
if (lean_obj_tag(v___x_3263_) == 0)
{
lean_object* v_a_3264_; lean_object* v_name_3265_; lean_object* v_package_x3f_3266_; lean_object* v_importArts_3267_; lean_object* v_options_3268_; lean_object* v___f_3269_; uint8_t v___x_3270_; lean_object* v___x_3271_; lean_object* v___x_3272_; lean_object* v___x_3274_; 
v_a_3264_ = lean_ctor_get(v___x_3263_, 0);
lean_inc(v_a_3264_);
lean_dec_ref_known(v___x_3263_, 1);
v_name_3265_ = lean_ctor_get(v_a_3264_, 0);
lean_inc(v_name_3265_);
v_package_x3f_3266_ = lean_ctor_get(v_a_3264_, 1);
lean_inc(v_package_x3f_3266_);
v_importArts_3267_ = lean_ctor_get(v_a_3264_, 3);
lean_inc(v_importArts_3267_);
v_options_3268_ = lean_ctor_get(v_a_3264_, 6);
lean_inc(v_options_3268_);
lean_dec(v_a_3264_);
v___f_3269_ = lean_alloc_closure((void*)(l_main___lam__0), 2, 1);
lean_closure_set(v___f_3269_, 0, v_package_x3f_3266_);
v___x_3270_ = 0;
v___x_3271_ = l_Lean_LeanOptions_toOptions(v_options_3268_);
v___x_3272_ = lean_box(v___x_3270_);
if (v_isShared_3253_ == 0)
{
lean_ctor_set_tag(v___x_3252_, 0);
lean_ctor_set(v___x_3252_, 1, v___x_3271_);
lean_ctor_set(v___x_3252_, 0, v___x_3272_);
v___x_3274_ = v___x_3252_;
goto v_reusejp_3273_;
}
else
{
lean_object* v_reuseFailAlloc_3918_; 
v_reuseFailAlloc_3918_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3918_, 0, v___x_3272_);
lean_ctor_set(v_reuseFailAlloc_3918_, 1, v___x_3271_);
v___x_3274_ = v_reuseFailAlloc_3918_;
goto v_reusejp_3273_;
}
v_reusejp_3273_:
{
lean_object* v___x_3275_; 
v___x_3275_ = l_List_forIn_x27_loop___at___00main_spec__2___redArg(v_tail_3250_, v___x_3274_);
lean_dec(v_tail_3250_);
if (lean_obj_tag(v___x_3275_) == 0)
{
lean_object* v_a_3276_; lean_object* v_fst_3277_; lean_object* v_snd_3278_; lean_object* v___x_3280_; uint8_t v_isShared_3281_; uint8_t v_isSharedCheck_3909_; 
v_a_3276_ = lean_ctor_get(v___x_3275_, 0);
lean_inc(v_a_3276_);
lean_dec_ref_known(v___x_3275_, 1);
v_fst_3277_ = lean_ctor_get(v_a_3276_, 0);
v_snd_3278_ = lean_ctor_get(v_a_3276_, 1);
v_isSharedCheck_3909_ = !lean_is_exclusive(v_a_3276_);
if (v_isSharedCheck_3909_ == 0)
{
v___x_3280_ = v_a_3276_;
v_isShared_3281_ = v_isSharedCheck_3909_;
goto v_resetjp_3279_;
}
else
{
lean_inc(v_snd_3278_);
lean_inc(v_fst_3277_);
lean_dec(v_a_3276_);
v___x_3280_ = lean_box(0);
v_isShared_3281_ = v_isSharedCheck_3909_;
goto v_resetjp_3279_;
}
v_resetjp_3279_:
{
lean_object* v___x_3282_; uint8_t v___x_3283_; lean_object* v___x_3284_; lean_object* v___x_3285_; lean_object* v___x_3286_; lean_object* v___x_3287_; lean_object* v___y_3289_; lean_object* v___y_3290_; lean_object* v___y_3291_; lean_object* v___y_3292_; uint8_t v___y_3293_; uint8_t v___y_3294_; lean_object* v___y_3295_; lean_object* v___y_3296_; lean_object* v___y_3297_; lean_object* v___y_3298_; lean_object* v___y_3299_; lean_object* v___y_3300_; lean_object* v___y_3301_; lean_object* v___y_3302_; lean_object* v___y_3303_; lean_object* v___y_3304_; lean_object* v___y_3305_; lean_object* v___y_3306_; lean_object* v___y_3307_; lean_object* v___y_3308_; lean_object* v___y_3309_; lean_object* v___y_3310_; lean_object* v___y_3449_; lean_object* v___y_3450_; lean_object* v___y_3451_; uint8_t v___y_3452_; lean_object* v___y_3453_; lean_object* v___y_3454_; uint8_t v___y_3455_; lean_object* v___y_3456_; lean_object* v___y_3457_; lean_object* v___y_3458_; lean_object* v___y_3459_; lean_object* v___y_3460_; lean_object* v___y_3461_; lean_object* v___y_3462_; lean_object* v___y_3463_; lean_object* v___y_3464_; lean_object* v___y_3465_; lean_object* v___y_3466_; lean_object* v___y_3467_; lean_object* v___y_3468_; lean_object* v_nextMacroScope_3469_; lean_object* v_ngen_3470_; lean_object* v_auxDeclNGen_3471_; lean_object* v_traceState_3472_; lean_object* v_recordedDeps_3473_; lean_object* v_messages_3474_; lean_object* v_infoState_3475_; lean_object* v_snapshotTasks_3476_; lean_object* v___y_3477_; lean_object* v___y_3478_; lean_object* v___y_3479_; lean_object* v___y_3480_; lean_object* v___y_3481_; lean_object* v___y_3482_; lean_object* v___y_3496_; lean_object* v___y_3497_; lean_object* v___y_3498_; lean_object* v___y_3499_; uint8_t v___y_3500_; uint8_t v___y_3501_; lean_object* v___y_3502_; lean_object* v___y_3503_; lean_object* v___y_3504_; lean_object* v___y_3505_; lean_object* v___y_3506_; lean_object* v___y_3507_; lean_object* v___y_3508_; lean_object* v___y_3509_; lean_object* v___y_3510_; lean_object* v___y_3511_; lean_object* v___y_3512_; lean_object* v___y_3513_; lean_object* v___y_3514_; lean_object* v___y_3515_; lean_object* v___y_3516_; lean_object* v___y_3517_; lean_object* v___y_3518_; lean_object* v___y_3519_; uint16_t v___y_3520_; lean_object* v_fileName_3521_; lean_object* v_fileMap_3522_; lean_object* v_currNamespace_3523_; lean_object* v_openDecls_3524_; lean_object* v_initHeartbeats_3525_; lean_object* v_maxHeartbeats_3526_; lean_object* v_quotContext_3527_; lean_object* v_currMacroScope_3528_; lean_object* v_cancelTk_x3f_3529_; lean_object* v_inheritedTraceOptions_3530_; lean_object* v_currRecDepth_3531_; lean_object* v_ref_3532_; uint8_t v_suppressElabErrors_3533_; uint8_t v_checkDeprecated_3534_; uint8_t v_isRecordingDeps_3535_; lean_object* v___y_3536_; lean_object* v___y_3559_; lean_object* v___y_3560_; lean_object* v___y_3561_; uint8_t v___y_3562_; lean_object* v___y_3563_; lean_object* v___y_3564_; uint8_t v___y_3565_; lean_object* v___y_3566_; lean_object* v___y_3567_; lean_object* v___y_3568_; lean_object* v___y_3569_; lean_object* v___y_3570_; lean_object* v___y_3571_; lean_object* v___y_3572_; lean_object* v___y_3573_; lean_object* v___y_3574_; lean_object* v___y_3575_; lean_object* v___y_3576_; lean_object* v___y_3577_; lean_object* v___y_3578_; lean_object* v___y_3579_; lean_object* v___y_3580_; lean_object* v___y_3581_; uint8_t v___y_3582_; lean_object* v___y_3583_; lean_object* v___y_3584_; uint16_t v___y_3585_; lean_object* v___x_3622_; 
v___x_3282_ = l_Lean_Compiler_compiler_inLeanIR;
v___x_3283_ = 1;
v___x_3284_ = l_Lean_Option_set___at___00main_spec__3(v_snd_3278_, v___x_3282_, v___x_3283_);
v___x_3285_ = l_Lean_maxHeartbeats;
v___x_3286_ = lean_unsigned_to_nat(0u);
v___x_3287_ = l_Lean_Option_set___at___00main_spec__5(v___x_3284_, v___x_3285_, v___x_3286_);
v___x_3622_ = lean_init_search_path();
if (lean_obj_tag(v___x_3622_) == 0)
{
lean_object* v___x_3623_; lean_object* v___x_3624_; lean_object* v___x_3625_; lean_object* v___x_3626_; lean_object* v___x_3627_; uint8_t v___x_3628_; lean_object* v___y_3630_; lean_object* v___y_3631_; lean_object* v___y_3632_; lean_object* v___y_3633_; lean_object* v___y_3744_; lean_object* v___y_3745_; lean_object* v___y_3746_; lean_object* v___y_3747_; lean_object* v___y_3748_; uint8_t v___y_3749_; lean_object* v___y_3750_; lean_object* v___y_3751_; lean_object* v___y_3761_; lean_object* v___y_3762_; lean_object* v___y_3763_; lean_object* v___y_3764_; lean_object* v___y_3779_; lean_object* v___y_3780_; lean_object* v___y_3781_; lean_object* v___y_3782_; lean_object* v___y_3783_; lean_object* v___y_3784_; lean_object* v___y_3790_; lean_object* v___y_3791_; lean_object* v___y_3792_; lean_object* v___y_3793_; lean_object* v___y_3794_; lean_object* v___y_3801_; lean_object* v___y_3802_; uint8_t v___y_3873_; uint8_t v___x_3900_; 
lean_dec_ref_known(v___x_3622_, 1);
v___x_3623_ = ((lean_object*)(l_main___closed__22));
lean_inc(v_name_3265_);
v___x_3624_ = lean_alloc_ctor(0, 1, 3);
lean_ctor_set(v___x_3624_, 0, v_name_3265_);
lean_ctor_set_uint8(v___x_3624_, sizeof(void*)*1, v___x_3283_);
lean_ctor_set_uint8(v___x_3624_, sizeof(void*)*1 + 1, v___x_3283_);
lean_ctor_set_uint8(v___x_3624_, sizeof(void*)*1 + 2, v___x_3270_);
v___x_3625_ = lean_unsigned_to_nat(1u);
v___x_3626_ = lean_mk_empty_array_with_capacity(v___x_3625_);
v___x_3627_ = lean_array_push(v___x_3626_, v___x_3624_);
v___x_3628_ = 0;
v___x_3900_ = lean_uint8_once(&l_main___closed__38, &l_main___closed__38_once, _init_l_main___closed__38);
if (v___x_3900_ == 0)
{
v___y_3873_ = v___x_3283_;
goto v___jp_3872_;
}
else
{
v___y_3873_ = v___x_3270_;
goto v___jp_3872_;
}
v___jp_3629_:
{
lean_object* v___x_3634_; lean_object* v_moduleData_3635_; lean_object* v___x_3636_; uint8_t v___x_3637_; 
v___x_3634_ = l_Lean_Environment_header(v___y_3633_);
v_moduleData_3635_ = lean_ctor_get(v___x_3634_, 7);
lean_inc_ref(v_moduleData_3635_);
lean_dec_ref(v___x_3634_);
v___x_3636_ = lean_array_get_size(v_moduleData_3635_);
v___x_3637_ = lean_nat_dec_lt(v___y_3631_, v___x_3636_);
if (v___x_3637_ == 0)
{
lean_object* v___x_3638_; lean_object* v___x_3639_; 
lean_dec_ref(v_moduleData_3635_);
lean_dec_ref(v___y_3633_);
lean_dec(v___y_3632_);
lean_dec(v___y_3631_);
lean_dec(v___y_3630_);
lean_dec_ref(v___x_3287_);
lean_del_object(v___x_3280_);
lean_dec(v_fst_3277_);
lean_dec(v_name_3265_);
lean_dec(v_head_3249_);
lean_del_object(v___x_3247_);
lean_dec(v_head_3245_);
v___x_3638_ = lean_obj_once(&l_main___closed__23, &l_main___closed__23_once, _init_l_main___closed__23);
v___x_3639_ = l_panic___at___00main_spec__7(v___x_3638_);
return v___x_3639_;
}
else
{
lean_object* v_base_3640_; lean_object* v_private_3641_; lean_object* v_header_3642_; lean_object* v_serverBaseExts_3643_; lean_object* v_checked_3644_; lean_object* v_asyncConstsMap_3645_; lean_object* v_asyncCtx_x3f_3646_; lean_object* v_importRealizationCtx_x3f_3647_; lean_object* v_localRealizationCtxMap_3648_; lean_object* v_allRealizations_3649_; uint8_t v_isExporting_3650_; uint8_t v_isRecordingDeps_3651_; lean_object* v_synthCacheRaw_x3f_3652_; lean_object* v_declChangeLog_3653_; lean_object* v_recordingConstGen_3654_; lean_object* v_constAddedGens_3655_; lean_object* v_constGen_3656_; lean_object* v___x_3658_; uint8_t v_isShared_3659_; uint8_t v_isSharedCheck_3741_; 
v_base_3640_ = lean_ctor_get(v___y_3633_, 0);
lean_inc_ref(v_base_3640_);
v_private_3641_ = lean_ctor_get(v_base_3640_, 0);
lean_inc(v_private_3641_);
v_header_3642_ = lean_ctor_get(v_private_3641_, 7);
lean_inc_ref(v_header_3642_);
v_serverBaseExts_3643_ = lean_ctor_get(v___y_3633_, 1);
v_checked_3644_ = lean_ctor_get(v___y_3633_, 2);
v_asyncConstsMap_3645_ = lean_ctor_get(v___y_3633_, 3);
v_asyncCtx_x3f_3646_ = lean_ctor_get(v___y_3633_, 4);
v_importRealizationCtx_x3f_3647_ = lean_ctor_get(v___y_3633_, 5);
v_localRealizationCtxMap_3648_ = lean_ctor_get(v___y_3633_, 6);
v_allRealizations_3649_ = lean_ctor_get(v___y_3633_, 7);
v_isExporting_3650_ = lean_ctor_get_uint8(v___y_3633_, sizeof(void*)*13);
v_isRecordingDeps_3651_ = lean_ctor_get_uint8(v___y_3633_, sizeof(void*)*13 + 1);
v_synthCacheRaw_x3f_3652_ = lean_ctor_get(v___y_3633_, 8);
v_declChangeLog_3653_ = lean_ctor_get(v___y_3633_, 9);
v_recordingConstGen_3654_ = lean_ctor_get(v___y_3633_, 10);
v_constAddedGens_3655_ = lean_ctor_get(v___y_3633_, 11);
v_constGen_3656_ = lean_ctor_get(v___y_3633_, 12);
v_isSharedCheck_3741_ = !lean_is_exclusive(v___y_3633_);
if (v_isSharedCheck_3741_ == 0)
{
lean_object* v_unused_3742_; 
v_unused_3742_ = lean_ctor_get(v___y_3633_, 0);
lean_dec(v_unused_3742_);
v___x_3658_ = v___y_3633_;
v_isShared_3659_ = v_isSharedCheck_3741_;
goto v_resetjp_3657_;
}
else
{
lean_inc(v_constGen_3656_);
lean_inc(v_constAddedGens_3655_);
lean_inc(v_recordingConstGen_3654_);
lean_inc(v_declChangeLog_3653_);
lean_inc(v_synthCacheRaw_x3f_3652_);
lean_inc(v_allRealizations_3649_);
lean_inc(v_localRealizationCtxMap_3648_);
lean_inc(v_importRealizationCtx_x3f_3647_);
lean_inc(v_asyncCtx_x3f_3646_);
lean_inc(v_asyncConstsMap_3645_);
lean_inc(v_checked_3644_);
lean_inc(v_serverBaseExts_3643_);
lean_dec(v___y_3633_);
v___x_3658_ = lean_box(0);
v_isShared_3659_ = v_isSharedCheck_3741_;
goto v_resetjp_3657_;
}
v_resetjp_3657_:
{
lean_object* v_public_3660_; lean_object* v___x_3662_; uint8_t v_isShared_3663_; uint8_t v_isSharedCheck_3739_; 
v_public_3660_ = lean_ctor_get(v_base_3640_, 1);
v_isSharedCheck_3739_ = !lean_is_exclusive(v_base_3640_);
if (v_isSharedCheck_3739_ == 0)
{
lean_object* v_unused_3740_; 
v_unused_3740_ = lean_ctor_get(v_base_3640_, 0);
lean_dec(v_unused_3740_);
v___x_3662_ = v_base_3640_;
v_isShared_3663_ = v_isSharedCheck_3739_;
goto v_resetjp_3661_;
}
else
{
lean_inc(v_public_3660_);
lean_dec(v_base_3640_);
v___x_3662_ = lean_box(0);
v_isShared_3663_ = v_isSharedCheck_3739_;
goto v_resetjp_3661_;
}
v_resetjp_3661_:
{
lean_object* v_constants_3664_; uint8_t v_quotInit_3665_; lean_object* v_diagnostics_3666_; lean_object* v_importedExtraConsts_3667_; lean_object* v_extensions_3668_; lean_object* v_irBaseExts_3669_; lean_object* v_extGens_3670_; lean_object* v_trackedGen_3671_; lean_object* v___x_3673_; uint8_t v_isShared_3674_; uint8_t v_isSharedCheck_3737_; 
v_constants_3664_ = lean_ctor_get(v_private_3641_, 0);
v_quotInit_3665_ = lean_ctor_get_uint8(v_private_3641_, sizeof(void*)*8);
v_diagnostics_3666_ = lean_ctor_get(v_private_3641_, 1);
v_importedExtraConsts_3667_ = lean_ctor_get(v_private_3641_, 2);
v_extensions_3668_ = lean_ctor_get(v_private_3641_, 3);
v_irBaseExts_3669_ = lean_ctor_get(v_private_3641_, 4);
v_extGens_3670_ = lean_ctor_get(v_private_3641_, 5);
v_trackedGen_3671_ = lean_ctor_get(v_private_3641_, 6);
v_isSharedCheck_3737_ = !lean_is_exclusive(v_private_3641_);
if (v_isSharedCheck_3737_ == 0)
{
lean_object* v_unused_3738_; 
v_unused_3738_ = lean_ctor_get(v_private_3641_, 7);
lean_dec(v_unused_3738_);
v___x_3673_ = v_private_3641_;
v_isShared_3674_ = v_isSharedCheck_3737_;
goto v_resetjp_3672_;
}
else
{
lean_inc(v_trackedGen_3671_);
lean_inc(v_extGens_3670_);
lean_inc(v_irBaseExts_3669_);
lean_inc(v_extensions_3668_);
lean_inc(v_importedExtraConsts_3667_);
lean_inc(v_diagnostics_3666_);
lean_inc(v_constants_3664_);
lean_dec(v_private_3641_);
v___x_3673_ = lean_box(0);
v_isShared_3674_ = v_isSharedCheck_3737_;
goto v_resetjp_3672_;
}
v_resetjp_3672_:
{
uint32_t v_trustLevel_3675_; lean_object* v_mainModule_3676_; uint8_t v_isModule_3677_; lean_object* v_regions_3678_; uint8_t v_importsPermanent_3679_; lean_object* v_modules_3680_; lean_object* v_moduleNames_3681_; lean_object* v_moduleName2Idx_3682_; lean_object* v_importAllModules_3683_; lean_object* v_moduleData_3684_; lean_object* v___x_3686_; uint8_t v_isShared_3687_; uint8_t v_isSharedCheck_3735_; 
v_trustLevel_3675_ = lean_ctor_get_uint32(v_header_3642_, sizeof(void*)*8);
v_mainModule_3676_ = lean_ctor_get(v_header_3642_, 0);
v_isModule_3677_ = lean_ctor_get_uint8(v_header_3642_, sizeof(void*)*8 + 4);
v_regions_3678_ = lean_ctor_get(v_header_3642_, 2);
v_importsPermanent_3679_ = lean_ctor_get_uint8(v_header_3642_, sizeof(void*)*8 + 5);
v_modules_3680_ = lean_ctor_get(v_header_3642_, 3);
v_moduleNames_3681_ = lean_ctor_get(v_header_3642_, 4);
v_moduleName2Idx_3682_ = lean_ctor_get(v_header_3642_, 5);
v_importAllModules_3683_ = lean_ctor_get(v_header_3642_, 6);
v_moduleData_3684_ = lean_ctor_get(v_header_3642_, 7);
v_isSharedCheck_3735_ = !lean_is_exclusive(v_header_3642_);
if (v_isSharedCheck_3735_ == 0)
{
lean_object* v_unused_3736_; 
v_unused_3736_ = lean_ctor_get(v_header_3642_, 1);
lean_dec(v_unused_3736_);
v___x_3686_ = v_header_3642_;
v_isShared_3687_ = v_isSharedCheck_3735_;
goto v_resetjp_3685_;
}
else
{
lean_inc(v_moduleData_3684_);
lean_inc(v_importAllModules_3683_);
lean_inc(v_moduleName2Idx_3682_);
lean_inc(v_moduleNames_3681_);
lean_inc(v_modules_3680_);
lean_inc(v_regions_3678_);
lean_inc(v_mainModule_3676_);
lean_dec(v_header_3642_);
v___x_3686_ = lean_box(0);
v_isShared_3687_ = v_isSharedCheck_3735_;
goto v_resetjp_3685_;
}
v_resetjp_3685_:
{
lean_object* v___x_3688_; lean_object* v_imports_3689_; lean_object* v___x_3691_; 
v___x_3688_ = lean_array_fget(v_moduleData_3635_, v___y_3631_);
lean_dec_ref(v_moduleData_3635_);
v_imports_3689_ = lean_ctor_get(v___x_3688_, 0);
lean_inc_ref(v_imports_3689_);
lean_dec(v___x_3688_);
if (v_isShared_3687_ == 0)
{
lean_ctor_set(v___x_3686_, 1, v_imports_3689_);
v___x_3691_ = v___x_3686_;
goto v_reusejp_3690_;
}
else
{
lean_object* v_reuseFailAlloc_3734_; 
v_reuseFailAlloc_3734_ = lean_alloc_ctor(0, 8, 6);
lean_ctor_set(v_reuseFailAlloc_3734_, 0, v_mainModule_3676_);
lean_ctor_set(v_reuseFailAlloc_3734_, 1, v_imports_3689_);
lean_ctor_set(v_reuseFailAlloc_3734_, 2, v_regions_3678_);
lean_ctor_set(v_reuseFailAlloc_3734_, 3, v_modules_3680_);
lean_ctor_set(v_reuseFailAlloc_3734_, 4, v_moduleNames_3681_);
lean_ctor_set(v_reuseFailAlloc_3734_, 5, v_moduleName2Idx_3682_);
lean_ctor_set(v_reuseFailAlloc_3734_, 6, v_importAllModules_3683_);
lean_ctor_set(v_reuseFailAlloc_3734_, 7, v_moduleData_3684_);
lean_ctor_set_uint32(v_reuseFailAlloc_3734_, sizeof(void*)*8, v_trustLevel_3675_);
lean_ctor_set_uint8(v_reuseFailAlloc_3734_, sizeof(void*)*8 + 4, v_isModule_3677_);
lean_ctor_set_uint8(v_reuseFailAlloc_3734_, sizeof(void*)*8 + 5, v_importsPermanent_3679_);
v___x_3691_ = v_reuseFailAlloc_3734_;
goto v_reusejp_3690_;
}
v_reusejp_3690_:
{
lean_object* v___x_3693_; 
if (v_isShared_3674_ == 0)
{
lean_ctor_set(v___x_3673_, 7, v___x_3691_);
v___x_3693_ = v___x_3673_;
goto v_reusejp_3692_;
}
else
{
lean_object* v_reuseFailAlloc_3733_; 
v_reuseFailAlloc_3733_ = lean_alloc_ctor(0, 8, 1);
lean_ctor_set(v_reuseFailAlloc_3733_, 0, v_constants_3664_);
lean_ctor_set(v_reuseFailAlloc_3733_, 1, v_diagnostics_3666_);
lean_ctor_set(v_reuseFailAlloc_3733_, 2, v_importedExtraConsts_3667_);
lean_ctor_set(v_reuseFailAlloc_3733_, 3, v_extensions_3668_);
lean_ctor_set(v_reuseFailAlloc_3733_, 4, v_irBaseExts_3669_);
lean_ctor_set(v_reuseFailAlloc_3733_, 5, v_extGens_3670_);
lean_ctor_set(v_reuseFailAlloc_3733_, 6, v_trackedGen_3671_);
lean_ctor_set(v_reuseFailAlloc_3733_, 7, v___x_3691_);
lean_ctor_set_uint8(v_reuseFailAlloc_3733_, sizeof(void*)*8, v_quotInit_3665_);
v___x_3693_ = v_reuseFailAlloc_3733_;
goto v_reusejp_3692_;
}
v_reusejp_3692_:
{
lean_object* v___x_3695_; 
if (v_isShared_3663_ == 0)
{
lean_ctor_set(v___x_3662_, 0, v___x_3693_);
v___x_3695_ = v___x_3662_;
goto v_reusejp_3694_;
}
else
{
lean_object* v_reuseFailAlloc_3732_; 
v_reuseFailAlloc_3732_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3732_, 0, v___x_3693_);
lean_ctor_set(v_reuseFailAlloc_3732_, 1, v_public_3660_);
v___x_3695_ = v_reuseFailAlloc_3732_;
goto v_reusejp_3694_;
}
v_reusejp_3694_:
{
lean_object* v___x_3697_; 
if (v_isShared_3659_ == 0)
{
lean_ctor_set(v___x_3658_, 0, v___x_3695_);
v___x_3697_ = v___x_3658_;
goto v_reusejp_3696_;
}
else
{
lean_object* v_reuseFailAlloc_3731_; 
v_reuseFailAlloc_3731_ = lean_alloc_ctor(0, 13, 2);
lean_ctor_set(v_reuseFailAlloc_3731_, 0, v___x_3695_);
lean_ctor_set(v_reuseFailAlloc_3731_, 1, v_serverBaseExts_3643_);
lean_ctor_set(v_reuseFailAlloc_3731_, 2, v_checked_3644_);
lean_ctor_set(v_reuseFailAlloc_3731_, 3, v_asyncConstsMap_3645_);
lean_ctor_set(v_reuseFailAlloc_3731_, 4, v_asyncCtx_x3f_3646_);
lean_ctor_set(v_reuseFailAlloc_3731_, 5, v_importRealizationCtx_x3f_3647_);
lean_ctor_set(v_reuseFailAlloc_3731_, 6, v_localRealizationCtxMap_3648_);
lean_ctor_set(v_reuseFailAlloc_3731_, 7, v_allRealizations_3649_);
lean_ctor_set(v_reuseFailAlloc_3731_, 8, v_synthCacheRaw_x3f_3652_);
lean_ctor_set(v_reuseFailAlloc_3731_, 9, v_declChangeLog_3653_);
lean_ctor_set(v_reuseFailAlloc_3731_, 10, v_recordingConstGen_3654_);
lean_ctor_set(v_reuseFailAlloc_3731_, 11, v_constAddedGens_3655_);
lean_ctor_set(v_reuseFailAlloc_3731_, 12, v_constGen_3656_);
lean_ctor_set_uint8(v_reuseFailAlloc_3731_, sizeof(void*)*13, v_isExporting_3650_);
lean_ctor_set_uint8(v_reuseFailAlloc_3731_, sizeof(void*)*13 + 1, v_isRecordingDeps_3651_);
v___x_3697_ = v_reuseFailAlloc_3731_;
goto v_reusejp_3696_;
}
v_reusejp_3696_:
{
lean_object* v___x_3698_; lean_object* v___x_3699_; lean_object* v___x_3700_; lean_object* v___x_3701_; lean_object* v___x_3702_; lean_object* v___x_3703_; lean_object* v___x_3704_; lean_object* v___x_3705_; uint16_t v___x_3706_; uint8_t v___x_3707_; lean_object* v___x_3708_; lean_object* v___x_3709_; lean_object* v___x_3710_; lean_object* v___x_3711_; lean_object* v___x_3712_; lean_object* v___x_3713_; lean_object* v___x_3714_; lean_object* v___x_3715_; lean_object* v___x_3716_; lean_object* v___x_3717_; lean_object* v___x_3718_; lean_object* v___x_3719_; lean_object* v___x_3720_; lean_object* v___x_3721_; lean_object* v___x_3722_; lean_object* v___x_3723_; lean_object* v___x_3724_; lean_object* v_env_3725_; uint8_t v___x_3726_; uint16_t v___x_3727_; uint16_t v___x_3728_; uint16_t v___x_3729_; uint8_t v___x_3730_; 
v___x_3698_ = l_Lean_Compiler_LCNF_postponedCompileDeclsExt;
v___x_3699_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_3262_, v___x_3698_, v___x_3697_, v___y_3631_, v___x_3628_);
lean_dec(v___y_3631_);
v___x_3700_ = l_Lean_instInhabitedFileMap_default;
v___x_3701_ = lean_unsigned_to_nat(1000u);
v___x_3702_ = l_Lean_Core_getMaxHeartbeats(v___x_3287_);
v___x_3703_ = l_Lean_firstFrontendMacroScope;
v___x_3704_ = lean_box(0);
v___x_3705_ = lean_box(0);
v___x_3706_ = l_Lean_OptionFlags_ofOptions(v___x_3287_);
v___x_3707_ = 0;
v___x_3708_ = lean_obj_once(&l_main___closed__24, &l_main___closed__24_once, _init_l_main___closed__24);
v___x_3709_ = ((lean_object*)(l_main___closed__27));
lean_inc_n(v___y_3632_, 3);
v___x_3710_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3710_, 0, v___y_3632_);
lean_ctor_set(v___x_3710_, 1, v___x_3625_);
lean_ctor_set(v___x_3710_, 2, v___x_3255_);
v___x_3711_ = lean_obj_once(&l_main___closed__28, &l_main___closed__28_once, _init_l_main___closed__28);
v___x_3712_ = lean_obj_once(&l_main___closed__30, &l_main___closed__30_once, _init_l_main___closed__30);
v___x_3713_ = ((lean_object*)(l_main___closed__31));
v___x_3714_ = l_Lean_Options_empty;
v___x_3715_ = lean_obj_once(&l_main___closed__32, &l_main___closed__32_once, _init_l_main___closed__32);
v___x_3716_ = lean_obj_once(&l_main___closed__33, &l_main___closed__33_once, _init_l_main___closed__33);
v___x_3717_ = lean_obj_once(&l_main___closed__34, &l_main___closed__34_once, _init_l_main___closed__34);
lean_inc_ref(v___x_3710_);
v___x_3718_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_3718_, 0, v___x_3697_);
lean_ctor_set(v___x_3718_, 1, v___x_3708_);
lean_ctor_set(v___x_3718_, 2, v___x_3709_);
lean_ctor_set(v___x_3718_, 3, v___x_3710_);
lean_ctor_set(v___x_3718_, 4, v___x_3711_);
lean_ctor_set(v___x_3718_, 5, v___x_3712_);
lean_ctor_set(v___x_3718_, 6, v___x_3715_);
lean_ctor_set(v___x_3718_, 7, v___x_3716_);
lean_ctor_set(v___x_3718_, 8, v___x_3717_);
lean_ctor_set(v___x_3718_, 9, v___x_3713_);
v___x_3719_ = lean_st_mk_ref(v___x_3718_);
v___x_3720_ = l_Lean_inheritedTraceOptions;
v___x_3721_ = lean_st_ref_get(v___x_3720_);
lean_inc(v___x_3721_);
lean_inc(v___x_3702_);
lean_inc_ref(v___x_3287_);
lean_inc(v_head_3245_);
v___x_3722_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_3722_, 0, v_head_3245_);
lean_ctor_set(v___x_3722_, 1, v___x_3700_);
lean_ctor_set(v___x_3722_, 2, v___x_3287_);
lean_ctor_set(v___x_3722_, 3, v___x_3701_);
lean_ctor_set(v___x_3722_, 4, v___y_3632_);
lean_ctor_set(v___x_3722_, 5, v___x_3255_);
lean_ctor_set(v___x_3722_, 6, v___x_3286_);
lean_ctor_set(v___x_3722_, 7, v___x_3702_);
lean_ctor_set(v___x_3722_, 8, v___y_3632_);
lean_ctor_set(v___x_3722_, 9, v___x_3703_);
lean_ctor_set(v___x_3722_, 10, v___x_3704_);
lean_ctor_set(v___x_3722_, 11, v___x_3721_);
v___x_3723_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_3723_, 0, v___x_3722_);
lean_ctor_set(v___x_3723_, 1, v___x_3286_);
lean_ctor_set(v___x_3723_, 2, v___x_3705_);
lean_ctor_set_uint16(v___x_3723_, sizeof(void*)*3, v___x_3706_);
lean_ctor_set_uint8(v___x_3723_, sizeof(void*)*3 + 2, v___x_3270_);
lean_ctor_set_uint8(v___x_3723_, sizeof(void*)*3 + 3, v___x_3707_);
lean_ctor_set_uint8(v___x_3723_, sizeof(void*)*3 + 4, v___x_3270_);
v___x_3724_ = lean_st_ref_get(v___x_3719_);
v_env_3725_ = lean_ctor_get(v___x_3724_, 0);
lean_inc_ref(v_env_3725_);
lean_dec(v___x_3724_);
v___x_3726_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_3725_);
lean_dec_ref(v_env_3725_);
v___x_3727_ = 512;
v___x_3728_ = lean_uint16_land(v___x_3706_, v___x_3727_);
v___x_3729_ = 0;
v___x_3730_ = lean_uint16_dec_eq(v___x_3728_, v___x_3729_);
if (v___x_3730_ == 0)
{
if (v___x_3726_ == 0)
{
lean_dec(v___x_3721_);
lean_dec(v___x_3702_);
v___y_3559_ = v___x_3700_;
v___y_3560_ = v___x_3703_;
v___y_3561_ = v___y_3630_;
v___y_3562_ = v___x_3637_;
v___y_3563_ = v___x_3255_;
v___y_3564_ = v___x_3714_;
v___y_3565_ = v___x_3707_;
v___y_3566_ = v___x_3705_;
v___y_3567_ = v___x_3712_;
v___y_3568_ = v___x_3704_;
v___y_3569_ = v___x_3723_;
v___y_3570_ = v___y_3632_;
v___y_3571_ = v___x_3710_;
v___y_3572_ = v___x_3709_;
v___y_3573_ = v___x_3708_;
v___y_3574_ = v___x_3719_;
v___y_3575_ = v___x_3698_;
v___y_3576_ = v___x_3699_;
v___y_3577_ = v___x_3717_;
v___y_3578_ = v___x_3714_;
v___y_3579_ = v___x_3712_;
v___y_3580_ = v___x_3716_;
v___y_3581_ = v___x_3711_;
v___y_3582_ = v___x_3637_;
v___y_3583_ = v___x_3713_;
v___y_3584_ = v___x_3715_;
v___y_3585_ = v___x_3706_;
goto v___jp_3558_;
}
else
{
lean_dec_ref_known(v___x_3723_, 3);
lean_inc(v_head_3245_);
lean_inc(v___x_3719_);
lean_inc_n(v___y_3632_, 2);
v___y_3496_ = v___x_3703_;
v___y_3497_ = v___x_3700_;
v___y_3498_ = v___y_3630_;
v___y_3499_ = v___x_3255_;
v___y_3500_ = v___x_3637_;
v___y_3501_ = v___x_3707_;
v___y_3502_ = v___x_3714_;
v___y_3503_ = v___x_3705_;
v___y_3504_ = v___x_3712_;
v___y_3505_ = v___x_3704_;
v___y_3506_ = v___y_3632_;
v___y_3507_ = v___x_3710_;
v___y_3508_ = v___x_3709_;
v___y_3509_ = v___x_3708_;
v___y_3510_ = v___x_3698_;
v___y_3511_ = v___x_3719_;
v___y_3512_ = v___x_3699_;
v___y_3513_ = v___x_3717_;
v___y_3514_ = v___x_3714_;
v___y_3515_ = v___x_3712_;
v___y_3516_ = v___x_3716_;
v___y_3517_ = v___x_3711_;
v___y_3518_ = v___x_3713_;
v___y_3519_ = v___x_3715_;
v___y_3520_ = v___x_3706_;
v_fileName_3521_ = v_head_3245_;
v_fileMap_3522_ = v___x_3700_;
v_currNamespace_3523_ = v___y_3632_;
v_openDecls_3524_ = v___x_3255_;
v_initHeartbeats_3525_ = v___x_3286_;
v_maxHeartbeats_3526_ = v___x_3702_;
v_quotContext_3527_ = v___y_3632_;
v_currMacroScope_3528_ = v___x_3703_;
v_cancelTk_x3f_3529_ = v___x_3704_;
v_inheritedTraceOptions_3530_ = v___x_3721_;
v_currRecDepth_3531_ = v___x_3286_;
v_ref_3532_ = v___x_3705_;
v_suppressElabErrors_3533_ = v___x_3270_;
v_checkDeprecated_3534_ = v___x_3707_;
v_isRecordingDeps_3535_ = v___x_3270_;
v___y_3536_ = v___x_3719_;
goto v___jp_3495_;
}
}
else
{
if (v___x_3726_ == 0)
{
lean_dec_ref_known(v___x_3723_, 3);
lean_inc(v_head_3245_);
lean_inc(v___x_3719_);
lean_inc_n(v___y_3632_, 2);
v___y_3496_ = v___x_3703_;
v___y_3497_ = v___x_3700_;
v___y_3498_ = v___y_3630_;
v___y_3499_ = v___x_3255_;
v___y_3500_ = v___x_3637_;
v___y_3501_ = v___x_3707_;
v___y_3502_ = v___x_3714_;
v___y_3503_ = v___x_3705_;
v___y_3504_ = v___x_3712_;
v___y_3505_ = v___x_3704_;
v___y_3506_ = v___y_3632_;
v___y_3507_ = v___x_3710_;
v___y_3508_ = v___x_3709_;
v___y_3509_ = v___x_3708_;
v___y_3510_ = v___x_3698_;
v___y_3511_ = v___x_3719_;
v___y_3512_ = v___x_3699_;
v___y_3513_ = v___x_3717_;
v___y_3514_ = v___x_3714_;
v___y_3515_ = v___x_3712_;
v___y_3516_ = v___x_3716_;
v___y_3517_ = v___x_3711_;
v___y_3518_ = v___x_3713_;
v___y_3519_ = v___x_3715_;
v___y_3520_ = v___x_3706_;
v_fileName_3521_ = v_head_3245_;
v_fileMap_3522_ = v___x_3700_;
v_currNamespace_3523_ = v___y_3632_;
v_openDecls_3524_ = v___x_3255_;
v_initHeartbeats_3525_ = v___x_3286_;
v_maxHeartbeats_3526_ = v___x_3702_;
v_quotContext_3527_ = v___y_3632_;
v_currMacroScope_3528_ = v___x_3703_;
v_cancelTk_x3f_3529_ = v___x_3704_;
v_inheritedTraceOptions_3530_ = v___x_3721_;
v_currRecDepth_3531_ = v___x_3286_;
v_ref_3532_ = v___x_3705_;
v_suppressElabErrors_3533_ = v___x_3270_;
v_checkDeprecated_3534_ = v___x_3707_;
v_isRecordingDeps_3535_ = v___x_3270_;
v___y_3536_ = v___x_3719_;
goto v___jp_3495_;
}
else
{
lean_dec(v___x_3721_);
lean_dec(v___x_3702_);
v___y_3559_ = v___x_3700_;
v___y_3560_ = v___x_3703_;
v___y_3561_ = v___y_3630_;
v___y_3562_ = v___x_3637_;
v___y_3563_ = v___x_3255_;
v___y_3564_ = v___x_3714_;
v___y_3565_ = v___x_3707_;
v___y_3566_ = v___x_3705_;
v___y_3567_ = v___x_3712_;
v___y_3568_ = v___x_3704_;
v___y_3569_ = v___x_3723_;
v___y_3570_ = v___y_3632_;
v___y_3571_ = v___x_3710_;
v___y_3572_ = v___x_3709_;
v___y_3573_ = v___x_3708_;
v___y_3574_ = v___x_3719_;
v___y_3575_ = v___x_3698_;
v___y_3576_ = v___x_3699_;
v___y_3577_ = v___x_3717_;
v___y_3578_ = v___x_3714_;
v___y_3579_ = v___x_3712_;
v___y_3580_ = v___x_3716_;
v___y_3581_ = v___x_3711_;
v___y_3582_ = v___x_3270_;
v___y_3583_ = v___x_3713_;
v___y_3584_ = v___x_3715_;
v___y_3585_ = v___x_3706_;
goto v___jp_3558_;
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
v___jp_3743_:
{
lean_object* v___x_3753_; 
if (v_isShared_3244_ == 0)
{
lean_ctor_set_tag(v___x_3243_, 0);
lean_ctor_set(v___x_3243_, 1, v___y_3751_);
lean_ctor_set(v___x_3243_, 0, v___y_3750_);
v___x_3753_ = v___x_3243_;
goto v_reusejp_3752_;
}
else
{
lean_object* v_reuseFailAlloc_3759_; 
v_reuseFailAlloc_3759_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3759_, 0, v___y_3750_);
lean_ctor_set(v_reuseFailAlloc_3759_, 1, v___y_3751_);
v___x_3753_ = v_reuseFailAlloc_3759_;
goto v_reusejp_3752_;
}
v_reusejp_3752_:
{
lean_object* v___f_3754_; lean_object* v___x_3755_; 
v___f_3754_ = lean_alloc_closure((void*)(l_main___lam__3___boxed), 2, 1);
lean_closure_set(v___f_3754_, 0, v___x_3753_);
v___x_3755_ = lean_box(0);
if (v___y_3749_ == 0)
{
lean_object* v___x_3756_; 
lean_inc(v___y_3747_);
lean_inc_ref(v___y_3746_);
v___x_3756_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore___redArg(v___y_3746_, v___y_3748_, v___f_3754_, v___x_3755_, v___y_3747_, v___x_3283_);
v___y_3630_ = v___y_3744_;
v___y_3631_ = v___y_3745_;
v___y_3632_ = v___y_3747_;
v___y_3633_ = v___x_3756_;
goto v___jp_3629_;
}
else
{
lean_object* v___x_3757_; lean_object* v___x_3758_; 
lean_inc_ref_n(v___y_3746_, 2);
v___x_3757_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite___redArg(v___y_3746_, v___y_3748_);
lean_dec_ref(v___y_3748_);
lean_inc(v___y_3747_);
v___x_3758_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore___redArg(v___y_3746_, v___x_3757_, v___f_3754_, v___x_3755_, v___y_3747_, v___x_3283_);
v___y_3630_ = v___y_3744_;
v___y_3631_ = v___y_3745_;
v___y_3632_ = v___y_3747_;
v___y_3633_ = v___x_3758_;
goto v___jp_3629_;
}
}
}
v___jp_3760_:
{
lean_object* v___x_3765_; lean_object* v_toEnvExtension_3766_; lean_object* v_asyncMode_3767_; uint8_t v_logWrites_3768_; lean_object* v___x_3769_; lean_object* v_importedEntries_3770_; lean_object* v_state_3771_; lean_object* v___x_3772_; lean_object* v___x_3773_; uint8_t v___x_3774_; 
v___x_3765_ = l_Lean_IR_declMapExt;
v_toEnvExtension_3766_ = lean_ctor_get(v___x_3765_, 0);
v_asyncMode_3767_ = lean_ctor_get(v_toEnvExtension_3766_, 2);
v_logWrites_3768_ = lean_ctor_get_uint8(v_toEnvExtension_3766_, sizeof(void*)*6);
lean_inc(v___y_3763_);
lean_inc_ref(v___y_3764_);
v___x_3769_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_3259_, v_toEnvExtension_3766_, v___y_3764_, v_asyncMode_3767_, v___y_3763_, v___x_3270_);
v_importedEntries_3770_ = lean_ctor_get(v___x_3769_, 0);
lean_inc_ref(v_importedEntries_3770_);
v_state_3771_ = lean_ctor_get(v___x_3769_, 1);
lean_inc(v_state_3771_);
lean_dec(v___x_3769_);
v___x_3772_ = lean_array_get_borrowed(v___x_3260_, v_importedEntries_3770_, v___y_3762_);
v___x_3773_ = lean_array_get_size(v___x_3772_);
v___x_3774_ = lean_nat_dec_lt(v___x_3286_, v___x_3773_);
if (v___x_3774_ == 0)
{
v___y_3744_ = v___y_3761_;
v___y_3745_ = v___y_3762_;
v___y_3746_ = v_toEnvExtension_3766_;
v___y_3747_ = v___y_3763_;
v___y_3748_ = v___y_3764_;
v___y_3749_ = v_logWrites_3768_;
v___y_3750_ = v_importedEntries_3770_;
v___y_3751_ = v_state_3771_;
goto v___jp_3743_;
}
else
{
size_t v___x_3775_; size_t v___x_3776_; lean_object* v___x_3777_; 
v___x_3775_ = ((size_t)0ULL);
v___x_3776_ = lean_usize_of_nat(v___x_3773_);
lean_inc_ref(v___y_3764_);
v___x_3777_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__18(v___y_3764_, v___x_3772_, v___x_3775_, v___x_3776_, v_state_3771_);
v___y_3744_ = v___y_3761_;
v___y_3745_ = v___y_3762_;
v___y_3746_ = v_toEnvExtension_3766_;
v___y_3747_ = v___y_3763_;
v___y_3748_ = v___y_3764_;
v___y_3749_ = v_logWrites_3768_;
v___y_3750_ = v_importedEntries_3770_;
v___y_3751_ = v___x_3777_;
goto v___jp_3743_;
}
}
v___jp_3778_:
{
uint8_t v___x_3785_; 
v___x_3785_ = lean_nat_dec_lt(v___x_3286_, v___y_3783_);
if (v___x_3785_ == 0)
{
lean_dec(v___y_3783_);
lean_dec_ref(v___y_3780_);
v___y_3761_ = v___y_3779_;
v___y_3762_ = v___y_3781_;
v___y_3763_ = v___y_3782_;
v___y_3764_ = v___y_3784_;
goto v___jp_3760_;
}
else
{
size_t v___x_3786_; size_t v___x_3787_; lean_object* v___x_3788_; 
v___x_3786_ = ((size_t)0ULL);
v___x_3787_ = lean_usize_of_nat(v___y_3783_);
lean_dec(v___y_3783_);
v___x_3788_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__19(v___y_3780_, v___x_3786_, v___x_3787_, v___y_3784_);
lean_dec_ref(v___y_3780_);
v___y_3761_ = v___y_3779_;
v___y_3762_ = v___y_3781_;
v___y_3763_ = v___y_3782_;
v___y_3764_ = v___x_3788_;
goto v___jp_3760_;
}
}
v___jp_3789_:
{
lean_object* v___x_3795_; uint8_t v___x_3796_; 
v___x_3795_ = lean_array_get_size(v___y_3794_);
v___x_3796_ = lean_nat_dec_lt(v___x_3286_, v___x_3795_);
if (v___x_3796_ == 0)
{
v___y_3779_ = v___y_3790_;
v___y_3780_ = v___y_3794_;
v___y_3781_ = v___y_3791_;
v___y_3782_ = v___y_3792_;
v___y_3783_ = v___x_3795_;
v___y_3784_ = v___y_3793_;
goto v___jp_3778_;
}
else
{
size_t v___x_3797_; size_t v___x_3798_; lean_object* v___x_3799_; 
v___x_3797_ = ((size_t)0ULL);
v___x_3798_ = lean_usize_of_nat(v___x_3795_);
v___x_3799_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__20(v___y_3794_, v___x_3797_, v___x_3798_, v___y_3793_);
v___y_3779_ = v___y_3790_;
v___y_3780_ = v___y_3794_;
v___y_3781_ = v___y_3791_;
v___y_3782_ = v___y_3792_;
v___y_3783_ = v___x_3795_;
v___y_3784_ = v___x_3799_;
goto v___jp_3778_;
}
}
v___jp_3800_:
{
lean_object* v___x_3803_; lean_object* v_ext_3804_; lean_object* v___x_3805_; 
v___x_3803_ = l_Lean_Compiler_CSimp_ext;
v_ext_3804_ = lean_ctor_get(v___x_3803_, 1);
lean_inc_ref(v_ext_3804_);
lean_inc(v___y_3801_);
v___x_3805_ = l_main___elam__0___redArg(v___y_3801_, v___x_3270_, v___x_3254_, v_ext_3804_, v___y_3802_);
if (lean_obj_tag(v___x_3805_) == 0)
{
lean_object* v_a_3806_; lean_object* v___x_3807_; lean_object* v_ext_3808_; lean_object* v___x_3809_; 
v_a_3806_ = lean_ctor_get(v___x_3805_, 0);
lean_inc(v_a_3806_);
lean_dec_ref_known(v___x_3805_, 1);
v___x_3807_ = l_Lean_Meta_instanceExtension;
v_ext_3808_ = lean_ctor_get(v___x_3807_, 1);
lean_inc_ref(v_ext_3808_);
lean_inc(v___y_3801_);
v___x_3809_ = l_main___elam__0___redArg(v___y_3801_, v___x_3270_, v___x_3254_, v_ext_3808_, v_a_3806_);
if (lean_obj_tag(v___x_3809_) == 0)
{
lean_object* v_a_3810_; lean_object* v___x_3811_; lean_object* v___x_3812_; 
v_a_3810_ = lean_ctor_get(v___x_3809_, 0);
lean_inc(v_a_3810_);
lean_dec_ref_known(v___x_3809_, 1);
v___x_3811_ = l_Lean_classExtension;
lean_inc(v___y_3801_);
v___x_3812_ = l_main___elam__0___redArg(v___y_3801_, v___x_3270_, v___x_3256_, v___x_3811_, v_a_3810_);
if (lean_obj_tag(v___x_3812_) == 0)
{
lean_object* v_a_3813_; lean_object* v___x_3814_; lean_object* v___x_3815_; 
v_a_3813_ = lean_ctor_get(v___x_3812_, 0);
lean_inc(v_a_3813_);
lean_dec_ref_known(v___x_3812_, 1);
v___x_3814_ = l_Lean_Meta_Match_Extension_extension;
lean_inc(v___y_3801_);
v___x_3815_ = l_main___elam__0___redArg(v___y_3801_, v___x_3270_, v___x_3257_, v___x_3814_, v_a_3813_);
if (lean_obj_tag(v___x_3815_) == 0)
{
lean_object* v_a_3816_; lean_object* v___x_3818_; uint8_t v_isShared_3819_; uint8_t v_isSharedCheck_3839_; 
v_a_3816_ = lean_ctor_get(v___x_3815_, 0);
v_isSharedCheck_3839_ = !lean_is_exclusive(v___x_3815_);
if (v_isSharedCheck_3839_ == 0)
{
v___x_3818_ = v___x_3815_;
v_isShared_3819_ = v_isSharedCheck_3839_;
goto v_resetjp_3817_;
}
else
{
lean_inc(v_a_3816_);
lean_dec(v___x_3815_);
v___x_3818_ = lean_box(0);
v_isShared_3819_ = v_isSharedCheck_3839_;
goto v_resetjp_3817_;
}
v_resetjp_3817_:
{
lean_object* v___x_3820_; 
v___x_3820_ = l_Lean_Environment_getModuleIdx_x3f(v_a_3816_, v_name_3265_);
if (lean_obj_tag(v___x_3820_) == 1)
{
lean_object* v_val_3821_; lean_object* v___x_3822_; lean_object* v___x_3823_; lean_object* v___x_3824_; lean_object* v___x_3825_; uint8_t v___x_3826_; 
lean_del_object(v___x_3818_);
v_val_3821_ = lean_ctor_get(v___x_3820_, 0);
lean_inc(v_val_3821_);
lean_dec_ref_known(v___x_3820_, 1);
v___x_3822_ = l_Lean_Compiler_LCNF_impureSigExt;
v___x_3823_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_3258_, v___x_3822_, v_a_3816_, v_val_3821_, v___x_3628_);
v___x_3824_ = lean_array_get_size(v___x_3823_);
v___x_3825_ = ((lean_object*)(l_main___closed__35));
v___x_3826_ = lean_nat_dec_lt(v___x_3286_, v___x_3824_);
if (v___x_3826_ == 0)
{
lean_dec_ref(v___x_3823_);
lean_inc(v___y_3801_);
v___y_3790_ = v___y_3801_;
v___y_3791_ = v_val_3821_;
v___y_3792_ = v___y_3801_;
v___y_3793_ = v_a_3816_;
v___y_3794_ = v___x_3825_;
goto v___jp_3789_;
}
else
{
size_t v___x_3827_; size_t v___x_3828_; lean_object* v___x_3829_; 
v___x_3827_ = ((size_t)0ULL);
v___x_3828_ = lean_usize_of_nat(v___x_3824_);
lean_inc(v_a_3816_);
v___x_3829_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__21(v_a_3816_, v___x_3823_, v___x_3827_, v___x_3828_, v___x_3825_);
lean_dec_ref(v___x_3823_);
lean_inc(v___y_3801_);
v___y_3790_ = v___y_3801_;
v___y_3791_ = v_val_3821_;
v___y_3792_ = v___y_3801_;
v___y_3793_ = v_a_3816_;
v___y_3794_ = v___x_3829_;
goto v___jp_3789_;
}
}
else
{
lean_object* v___x_3830_; lean_object* v___x_3831_; lean_object* v___x_3832_; lean_object* v___x_3833_; lean_object* v___x_3834_; lean_object* v___x_3835_; lean_object* v___x_3837_; 
lean_dec(v___x_3820_);
lean_dec(v_a_3816_);
lean_dec(v___y_3801_);
lean_dec_ref(v___x_3287_);
lean_del_object(v___x_3280_);
lean_dec(v_fst_3277_);
lean_dec(v_head_3249_);
lean_del_object(v___x_3247_);
lean_dec(v_head_3245_);
lean_del_object(v___x_3243_);
v___x_3830_ = ((lean_object*)(l_main___closed__36));
v___x_3831_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_3265_, v___x_3283_);
v___x_3832_ = lean_string_append(v___x_3830_, v___x_3831_);
lean_dec_ref(v___x_3831_);
v___x_3833_ = ((lean_object*)(l_main___closed__37));
v___x_3834_ = lean_string_append(v___x_3832_, v___x_3833_);
v___x_3835_ = lean_mk_io_user_error(v___x_3834_);
if (v_isShared_3819_ == 0)
{
lean_ctor_set_tag(v___x_3818_, 1);
lean_ctor_set(v___x_3818_, 0, v___x_3835_);
v___x_3837_ = v___x_3818_;
goto v_reusejp_3836_;
}
else
{
lean_object* v_reuseFailAlloc_3838_; 
v_reuseFailAlloc_3838_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3838_, 0, v___x_3835_);
v___x_3837_ = v_reuseFailAlloc_3838_;
goto v_reusejp_3836_;
}
v_reusejp_3836_:
{
return v___x_3837_;
}
}
}
}
else
{
lean_object* v_a_3840_; lean_object* v___x_3842_; uint8_t v_isShared_3843_; uint8_t v_isSharedCheck_3847_; 
lean_dec(v___y_3801_);
lean_dec_ref(v___x_3287_);
lean_del_object(v___x_3280_);
lean_dec(v_fst_3277_);
lean_dec(v_name_3265_);
lean_dec(v_head_3249_);
lean_del_object(v___x_3247_);
lean_dec(v_head_3245_);
lean_del_object(v___x_3243_);
v_a_3840_ = lean_ctor_get(v___x_3815_, 0);
v_isSharedCheck_3847_ = !lean_is_exclusive(v___x_3815_);
if (v_isSharedCheck_3847_ == 0)
{
v___x_3842_ = v___x_3815_;
v_isShared_3843_ = v_isSharedCheck_3847_;
goto v_resetjp_3841_;
}
else
{
lean_inc(v_a_3840_);
lean_dec(v___x_3815_);
v___x_3842_ = lean_box(0);
v_isShared_3843_ = v_isSharedCheck_3847_;
goto v_resetjp_3841_;
}
v_resetjp_3841_:
{
lean_object* v___x_3845_; 
if (v_isShared_3843_ == 0)
{
v___x_3845_ = v___x_3842_;
goto v_reusejp_3844_;
}
else
{
lean_object* v_reuseFailAlloc_3846_; 
v_reuseFailAlloc_3846_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3846_, 0, v_a_3840_);
v___x_3845_ = v_reuseFailAlloc_3846_;
goto v_reusejp_3844_;
}
v_reusejp_3844_:
{
return v___x_3845_;
}
}
}
}
else
{
lean_object* v_a_3848_; lean_object* v___x_3850_; uint8_t v_isShared_3851_; uint8_t v_isSharedCheck_3855_; 
lean_dec(v___y_3801_);
lean_dec_ref(v___x_3287_);
lean_del_object(v___x_3280_);
lean_dec(v_fst_3277_);
lean_dec(v_name_3265_);
lean_dec(v_head_3249_);
lean_del_object(v___x_3247_);
lean_dec(v_head_3245_);
lean_del_object(v___x_3243_);
v_a_3848_ = lean_ctor_get(v___x_3812_, 0);
v_isSharedCheck_3855_ = !lean_is_exclusive(v___x_3812_);
if (v_isSharedCheck_3855_ == 0)
{
v___x_3850_ = v___x_3812_;
v_isShared_3851_ = v_isSharedCheck_3855_;
goto v_resetjp_3849_;
}
else
{
lean_inc(v_a_3848_);
lean_dec(v___x_3812_);
v___x_3850_ = lean_box(0);
v_isShared_3851_ = v_isSharedCheck_3855_;
goto v_resetjp_3849_;
}
v_resetjp_3849_:
{
lean_object* v___x_3853_; 
if (v_isShared_3851_ == 0)
{
v___x_3853_ = v___x_3850_;
goto v_reusejp_3852_;
}
else
{
lean_object* v_reuseFailAlloc_3854_; 
v_reuseFailAlloc_3854_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3854_, 0, v_a_3848_);
v___x_3853_ = v_reuseFailAlloc_3854_;
goto v_reusejp_3852_;
}
v_reusejp_3852_:
{
return v___x_3853_;
}
}
}
}
else
{
lean_object* v_a_3856_; lean_object* v___x_3858_; uint8_t v_isShared_3859_; uint8_t v_isSharedCheck_3863_; 
lean_dec(v___y_3801_);
lean_dec_ref(v___x_3287_);
lean_del_object(v___x_3280_);
lean_dec(v_fst_3277_);
lean_dec(v_name_3265_);
lean_dec(v_head_3249_);
lean_del_object(v___x_3247_);
lean_dec(v_head_3245_);
lean_del_object(v___x_3243_);
v_a_3856_ = lean_ctor_get(v___x_3809_, 0);
v_isSharedCheck_3863_ = !lean_is_exclusive(v___x_3809_);
if (v_isSharedCheck_3863_ == 0)
{
v___x_3858_ = v___x_3809_;
v_isShared_3859_ = v_isSharedCheck_3863_;
goto v_resetjp_3857_;
}
else
{
lean_inc(v_a_3856_);
lean_dec(v___x_3809_);
v___x_3858_ = lean_box(0);
v_isShared_3859_ = v_isSharedCheck_3863_;
goto v_resetjp_3857_;
}
v_resetjp_3857_:
{
lean_object* v___x_3861_; 
if (v_isShared_3859_ == 0)
{
v___x_3861_ = v___x_3858_;
goto v_reusejp_3860_;
}
else
{
lean_object* v_reuseFailAlloc_3862_; 
v_reuseFailAlloc_3862_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3862_, 0, v_a_3856_);
v___x_3861_ = v_reuseFailAlloc_3862_;
goto v_reusejp_3860_;
}
v_reusejp_3860_:
{
return v___x_3861_;
}
}
}
}
else
{
lean_object* v_a_3864_; lean_object* v___x_3866_; uint8_t v_isShared_3867_; uint8_t v_isSharedCheck_3871_; 
lean_dec(v___y_3801_);
lean_dec_ref(v___x_3287_);
lean_del_object(v___x_3280_);
lean_dec(v_fst_3277_);
lean_dec(v_name_3265_);
lean_dec(v_head_3249_);
lean_del_object(v___x_3247_);
lean_dec(v_head_3245_);
lean_del_object(v___x_3243_);
v_a_3864_ = lean_ctor_get(v___x_3805_, 0);
v_isSharedCheck_3871_ = !lean_is_exclusive(v___x_3805_);
if (v_isSharedCheck_3871_ == 0)
{
v___x_3866_ = v___x_3805_;
v_isShared_3867_ = v_isSharedCheck_3871_;
goto v_resetjp_3865_;
}
else
{
lean_inc(v_a_3864_);
lean_dec(v___x_3805_);
v___x_3866_ = lean_box(0);
v_isShared_3867_ = v_isSharedCheck_3871_;
goto v_resetjp_3865_;
}
v_resetjp_3865_:
{
lean_object* v___x_3869_; 
if (v_isShared_3867_ == 0)
{
v___x_3869_ = v___x_3866_;
goto v_reusejp_3868_;
}
else
{
lean_object* v_reuseFailAlloc_3870_; 
v_reuseFailAlloc_3870_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3870_, 0, v_a_3864_);
v___x_3869_ = v_reuseFailAlloc_3870_;
goto v_reusejp_3868_;
}
v_reusejp_3868_:
{
return v___x_3869_;
}
}
}
}
v___jp_3872_:
{
lean_object* v___x_3874_; lean_object* v___x_3875_; lean_object* v___x_3876_; lean_object* v___x_3877_; lean_object* v___x_3878_; lean_object* v___f_3879_; lean_object* v___x_3880_; lean_object* v___x_3881_; lean_object* v___x_3882_; 
v___x_3874_ = l_Lean_instInhabitedImportState_default;
v___x_3875_ = lean_box(v___x_3628_);
v___x_3876_ = lean_box(v___y_3873_);
v___x_3877_ = lean_box(v___x_3283_);
v___x_3878_ = lean_box(v___x_3270_);
lean_inc_ref(v___x_3287_);
lean_inc(v_name_3265_);
v___f_3879_ = lean_alloc_closure((void*)(l_main___lam__1___boxed), 10, 9);
lean_closure_set(v___f_3879_, 0, v___x_3874_);
lean_closure_set(v___f_3879_, 1, v___x_3627_);
lean_closure_set(v___f_3879_, 2, v___x_3875_);
lean_closure_set(v___f_3879_, 3, v_importArts_3267_);
lean_closure_set(v___f_3879_, 4, v___x_3876_);
lean_closure_set(v___f_3879_, 5, v___x_3877_);
lean_closure_set(v___f_3879_, 6, v___x_3878_);
lean_closure_set(v___f_3879_, 7, v_name_3265_);
lean_closure_set(v___f_3879_, 8, v___x_3287_);
v___x_3880_ = lean_alloc_closure((void*)(l_Lean_withImporting___boxed), 3, 2);
lean_closure_set(v___x_3880_, 0, lean_box(0));
lean_closure_set(v___x_3880_, 1, v___f_3879_);
v___x_3881_ = lean_box(0);
v___x_3882_ = l_Lean_profileitIOUnsafe___redArg(v___x_3623_, v___x_3287_, v___x_3880_, v___x_3881_);
if (lean_obj_tag(v___x_3882_) == 0)
{
lean_object* v_a_3883_; lean_object* v___x_3884_; lean_object* v_toEnvExtension_3885_; lean_object* v_asyncMode_3886_; uint8_t v_logWrites_3887_; lean_object* v___x_3888_; 
v_a_3883_ = lean_ctor_get(v___x_3882_, 0);
lean_inc(v_a_3883_);
lean_dec_ref_known(v___x_3882_, 1);
v___x_3884_ = l___private_Lean_Compiler_ModPkgExt_0__Lean_modPkgExt;
v_toEnvExtension_3885_ = lean_ctor_get(v___x_3884_, 0);
v_asyncMode_3886_ = lean_ctor_get(v_toEnvExtension_3885_, 2);
v_logWrites_3887_ = lean_ctor_get_uint8(v_toEnvExtension_3885_, sizeof(void*)*6);
lean_inc(v_name_3265_);
v___x_3888_ = l_Lean_Environment_setMainModule(v_a_3883_, v_name_3265_);
if (v_logWrites_3887_ == 0)
{
lean_object* v___x_3889_; 
lean_inc_ref(v_toEnvExtension_3885_);
v___x_3889_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore___redArg(v_toEnvExtension_3885_, v___x_3888_, v___f_3269_, v_asyncMode_3886_, v___x_3881_, v___x_3283_);
v___y_3801_ = v___x_3881_;
v___y_3802_ = v___x_3889_;
goto v___jp_3800_;
}
else
{
lean_object* v___x_3890_; lean_object* v___x_3891_; 
lean_inc_ref_n(v_toEnvExtension_3885_, 2);
v___x_3890_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite___redArg(v_toEnvExtension_3885_, v___x_3888_);
lean_dec_ref(v___x_3888_);
v___x_3891_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore___redArg(v_toEnvExtension_3885_, v___x_3890_, v___f_3269_, v_asyncMode_3886_, v___x_3881_, v___x_3283_);
v___y_3801_ = v___x_3881_;
v___y_3802_ = v___x_3891_;
goto v___jp_3800_;
}
}
else
{
lean_object* v_a_3892_; lean_object* v___x_3894_; uint8_t v_isShared_3895_; uint8_t v_isSharedCheck_3899_; 
lean_dec_ref(v___x_3287_);
lean_del_object(v___x_3280_);
lean_dec(v_fst_3277_);
lean_dec_ref(v___f_3269_);
lean_dec(v_name_3265_);
lean_dec(v_head_3249_);
lean_del_object(v___x_3247_);
lean_dec(v_head_3245_);
lean_del_object(v___x_3243_);
v_a_3892_ = lean_ctor_get(v___x_3882_, 0);
v_isSharedCheck_3899_ = !lean_is_exclusive(v___x_3882_);
if (v_isSharedCheck_3899_ == 0)
{
v___x_3894_ = v___x_3882_;
v_isShared_3895_ = v_isSharedCheck_3899_;
goto v_resetjp_3893_;
}
else
{
lean_inc(v_a_3892_);
lean_dec(v___x_3882_);
v___x_3894_ = lean_box(0);
v_isShared_3895_ = v_isSharedCheck_3899_;
goto v_resetjp_3893_;
}
v_resetjp_3893_:
{
lean_object* v___x_3897_; 
if (v_isShared_3895_ == 0)
{
v___x_3897_ = v___x_3894_;
goto v_reusejp_3896_;
}
else
{
lean_object* v_reuseFailAlloc_3898_; 
v_reuseFailAlloc_3898_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3898_, 0, v_a_3892_);
v___x_3897_ = v_reuseFailAlloc_3898_;
goto v_reusejp_3896_;
}
v_reusejp_3896_:
{
return v___x_3897_;
}
}
}
}
}
else
{
lean_object* v_a_3901_; lean_object* v___x_3903_; uint8_t v_isShared_3904_; uint8_t v_isSharedCheck_3908_; 
lean_dec_ref(v___x_3287_);
lean_del_object(v___x_3280_);
lean_dec(v_fst_3277_);
lean_dec_ref(v___f_3269_);
lean_dec(v_importArts_3267_);
lean_dec(v_name_3265_);
lean_dec(v_head_3249_);
lean_del_object(v___x_3247_);
lean_dec(v_head_3245_);
lean_del_object(v___x_3243_);
v_a_3901_ = lean_ctor_get(v___x_3622_, 0);
v_isSharedCheck_3908_ = !lean_is_exclusive(v___x_3622_);
if (v_isSharedCheck_3908_ == 0)
{
v___x_3903_ = v___x_3622_;
v_isShared_3904_ = v_isSharedCheck_3908_;
goto v_resetjp_3902_;
}
else
{
lean_inc(v_a_3901_);
lean_dec(v___x_3622_);
v___x_3903_ = lean_box(0);
v_isShared_3904_ = v_isSharedCheck_3908_;
goto v_resetjp_3902_;
}
v_resetjp_3902_:
{
lean_object* v___x_3906_; 
if (v_isShared_3904_ == 0)
{
v___x_3906_ = v___x_3903_;
goto v_reusejp_3905_;
}
else
{
lean_object* v_reuseFailAlloc_3907_; 
v_reuseFailAlloc_3907_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3907_, 0, v_a_3901_);
v___x_3906_ = v_reuseFailAlloc_3907_;
goto v_reusejp_3905_;
}
v_reusejp_3905_:
{
return v___x_3906_;
}
}
}
v___jp_3288_:
{
lean_object* v___x_3311_; lean_object* v_messages_3312_; lean_object* v_env_3313_; lean_object* v___x_3315_; uint8_t v_isShared_3316_; uint8_t v_isSharedCheck_3439_; 
v___x_3311_ = lean_st_ref_get(v___y_3299_);
lean_dec(v___y_3299_);
v_messages_3312_ = lean_ctor_get(v___x_3311_, 7);
v_env_3313_ = lean_ctor_get(v___x_3311_, 0);
v_isSharedCheck_3439_ = !lean_is_exclusive(v___x_3311_);
if (v_isSharedCheck_3439_ == 0)
{
lean_object* v_unused_3440_; lean_object* v_unused_3441_; lean_object* v_unused_3442_; lean_object* v_unused_3443_; lean_object* v_unused_3444_; lean_object* v_unused_3445_; lean_object* v_unused_3446_; lean_object* v_unused_3447_; 
v_unused_3440_ = lean_ctor_get(v___x_3311_, 9);
lean_dec(v_unused_3440_);
v_unused_3441_ = lean_ctor_get(v___x_3311_, 8);
lean_dec(v_unused_3441_);
v_unused_3442_ = lean_ctor_get(v___x_3311_, 6);
lean_dec(v_unused_3442_);
v_unused_3443_ = lean_ctor_get(v___x_3311_, 5);
lean_dec(v_unused_3443_);
v_unused_3444_ = lean_ctor_get(v___x_3311_, 4);
lean_dec(v_unused_3444_);
v_unused_3445_ = lean_ctor_get(v___x_3311_, 3);
lean_dec(v_unused_3445_);
v_unused_3446_ = lean_ctor_get(v___x_3311_, 2);
lean_dec(v_unused_3446_);
v_unused_3447_ = lean_ctor_get(v___x_3311_, 1);
lean_dec(v_unused_3447_);
v___x_3315_ = v___x_3311_;
v_isShared_3316_ = v_isSharedCheck_3439_;
goto v_resetjp_3314_;
}
else
{
lean_inc(v_messages_3312_);
lean_inc(v_env_3313_);
lean_dec(v___x_3311_);
v___x_3315_ = lean_box(0);
v_isShared_3316_ = v_isSharedCheck_3439_;
goto v_resetjp_3314_;
}
v_resetjp_3314_:
{
lean_object* v_unreported_3317_; lean_object* v___x_3318_; lean_object* v___x_3319_; 
v_unreported_3317_ = lean_ctor_get(v_messages_3312_, 1);
v___x_3318_ = lean_box(0);
v___x_3319_ = l_Lean_PersistentArray_forIn___at___00main_spec__9(v_unreported_3317_, v___x_3318_);
if (lean_obj_tag(v___x_3319_) == 0)
{
lean_object* v___x_3321_; uint8_t v_isShared_3322_; uint8_t v_isSharedCheck_3429_; 
v_isSharedCheck_3429_ = !lean_is_exclusive(v___x_3319_);
if (v_isSharedCheck_3429_ == 0)
{
lean_object* v_unused_3430_; 
v_unused_3430_ = lean_ctor_get(v___x_3319_, 0);
lean_dec(v_unused_3430_);
v___x_3321_ = v___x_3319_;
v_isShared_3322_ = v_isSharedCheck_3429_;
goto v_resetjp_3320_;
}
else
{
lean_dec(v___x_3319_);
v___x_3321_ = lean_box(0);
v_isShared_3322_ = v_isSharedCheck_3429_;
goto v_resetjp_3320_;
}
v_resetjp_3320_:
{
uint8_t v___x_3323_; 
v___x_3323_ = l_Lean_MessageLog_hasErrors(v_messages_3312_);
lean_dec_ref(v_messages_3312_);
if (v___x_3323_ == 0)
{
lean_object* v___x_3324_; lean_object* v___x_3325_; lean_object* v___x_3326_; 
lean_del_object(v___x_3321_);
v___x_3324_ = ((lean_object*)(l_main___closed__13));
lean_inc(v_head_3245_);
v___x_3325_ = l_System_FilePath_addExtension(v_head_3245_, v___x_3324_);
lean_inc_ref(v_env_3313_);
v___x_3326_ = l___private_LeanIR_0__mkIRSigData(v_env_3313_);
if (lean_obj_tag(v___x_3326_) == 0)
{
lean_object* v_a_3327_; lean_object* v___x_3328_; 
v_a_3327_ = lean_ctor_get(v___x_3326_, 0);
lean_inc(v_a_3327_);
lean_dec_ref_known(v___x_3326_, 1);
lean_inc_ref(v_env_3313_);
v___x_3328_ = l___private_LeanIR_0__mkIRData(v_env_3313_);
if (lean_obj_tag(v___x_3328_) == 0)
{
lean_object* v_a_3329_; lean_object* v___x_3330_; lean_object* v___x_3331_; lean_object* v___x_3332_; lean_object* v___x_3334_; 
v_a_3329_ = lean_ctor_get(v___x_3328_, 0);
lean_inc(v_a_3329_);
lean_dec_ref_known(v___x_3328_, 1);
v___x_3330_ = l_Lean_Environment_mainModule(v_env_3313_);
v___x_3331_ = ((lean_object*)(l_main___closed__15));
v___x_3332_ = l_Lean_Name_append(v___x_3330_, v___x_3331_);
if (v_isShared_3281_ == 0)
{
lean_ctor_set(v___x_3280_, 1, v_a_3327_);
lean_ctor_set(v___x_3280_, 0, v___x_3325_);
v___x_3334_ = v___x_3280_;
goto v_reusejp_3333_;
}
else
{
lean_object* v_reuseFailAlloc_3408_; 
v_reuseFailAlloc_3408_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3408_, 0, v___x_3325_);
lean_ctor_set(v_reuseFailAlloc_3408_, 1, v_a_3327_);
v___x_3334_ = v_reuseFailAlloc_3408_;
goto v_reusejp_3333_;
}
v_reusejp_3333_:
{
lean_object* v___x_3336_; 
lean_inc(v_head_3245_);
if (v_isShared_3248_ == 0)
{
lean_ctor_set_tag(v___x_3247_, 0);
lean_ctor_set(v___x_3247_, 1, v_a_3329_);
v___x_3336_ = v___x_3247_;
goto v_reusejp_3335_;
}
else
{
lean_object* v_reuseFailAlloc_3407_; 
v_reuseFailAlloc_3407_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3407_, 0, v_head_3245_);
lean_ctor_set(v_reuseFailAlloc_3407_, 1, v_a_3329_);
v___x_3336_ = v_reuseFailAlloc_3407_;
goto v_reusejp_3335_;
}
v_reusejp_3335_:
{
lean_object* v___x_3337_; lean_object* v___x_3338_; lean_object* v___x_3339_; lean_object* v___x_3340_; lean_object* v___x_3341_; 
v___x_3337_ = lean_unsigned_to_nat(2u);
v___x_3338_ = lean_mk_empty_array_with_capacity(v___x_3337_);
v___x_3339_ = lean_array_push(v___x_3338_, v___x_3334_);
v___x_3340_ = lean_array_push(v___x_3339_, v___x_3336_);
v___x_3341_ = l_Lean_saveModuleDataParts(v___x_3332_, v___x_3340_);
lean_dec(v___x_3332_);
if (lean_obj_tag(v___x_3341_) == 0)
{
uint8_t v___x_3342_; lean_object* v___x_3343_; 
lean_dec_ref_known(v___x_3341_, 1);
v___x_3342_ = 1;
v___x_3343_ = lean_io_prim_handle_mk(v_head_3249_, v___x_3342_);
if (lean_obj_tag(v___x_3343_) == 0)
{
lean_object* v_a_3344_; lean_object* v___x_3345_; lean_object* v___x_3346_; uint16_t v___x_3347_; lean_object* v___x_3349_; 
lean_dec(v_head_3249_);
v_a_3344_ = lean_ctor_get(v___x_3343_, 0);
lean_inc(v_a_3344_);
lean_dec_ref_known(v___x_3343_, 1);
v___x_3345_ = ((lean_object*)(l_main___closed__16));
v___x_3346_ = l_Lean_Core_getMaxHeartbeats(v___y_3305_);
v___x_3347_ = l_Lean_OptionFlags_ofOptions(v___y_3305_);
lean_inc_ref(v___y_3309_);
lean_inc_ref(v___y_3302_);
lean_inc_ref(v___y_3307_);
lean_inc_ref(v___y_3310_);
lean_inc_ref(v___y_3306_);
lean_inc_ref(v___y_3308_);
lean_inc_ref(v___y_3303_);
lean_inc(v___y_3304_);
lean_inc_ref(v_env_3313_);
if (v_isShared_3316_ == 0)
{
lean_ctor_set(v___x_3315_, 9, v___y_3309_);
lean_ctor_set(v___x_3315_, 8, v___y_3302_);
lean_ctor_set(v___x_3315_, 7, v___y_3307_);
lean_ctor_set(v___x_3315_, 6, v___y_3310_);
lean_ctor_set(v___x_3315_, 5, v___y_3306_);
lean_ctor_set(v___x_3315_, 4, v___y_3308_);
lean_ctor_set(v___x_3315_, 3, v___y_3301_);
lean_ctor_set(v___x_3315_, 2, v___y_3303_);
lean_ctor_set(v___x_3315_, 1, v___y_3304_);
v___x_3349_ = v___x_3315_;
goto v_reusejp_3348_;
}
else
{
lean_object* v_reuseFailAlloc_3376_; 
v_reuseFailAlloc_3376_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3376_, 0, v_env_3313_);
lean_ctor_set(v_reuseFailAlloc_3376_, 1, v___y_3304_);
lean_ctor_set(v_reuseFailAlloc_3376_, 2, v___y_3303_);
lean_ctor_set(v_reuseFailAlloc_3376_, 3, v___y_3301_);
lean_ctor_set(v_reuseFailAlloc_3376_, 4, v___y_3308_);
lean_ctor_set(v_reuseFailAlloc_3376_, 5, v___y_3306_);
lean_ctor_set(v_reuseFailAlloc_3376_, 6, v___y_3310_);
lean_ctor_set(v_reuseFailAlloc_3376_, 7, v___y_3307_);
lean_ctor_set(v_reuseFailAlloc_3376_, 8, v___y_3302_);
lean_ctor_set(v_reuseFailAlloc_3376_, 9, v___y_3309_);
v___x_3349_ = v_reuseFailAlloc_3376_;
goto v_reusejp_3348_;
}
v_reusejp_3348_:
{
lean_object* v___x_3350_; lean_object* v___x_3351_; lean_object* v___x_3352_; lean_object* v___x_3353_; lean_object* v___x_3354_; lean_object* v___f_3355_; lean_object* v___x_3356_; 
v___x_3350_ = lean_box(v___x_3347_);
v___x_3351_ = lean_box(v___y_3293_);
v___x_3352_ = lean_box(v___x_3270_);
v___x_3353_ = lean_box(v___y_3294_);
v___x_3354_ = lean_box(v___x_3323_);
lean_inc_ref(v___y_3297_);
lean_inc_ref(v___y_3295_);
v___f_3355_ = lean_alloc_closure((void*)(l_main___lam__2___boxed), 20, 19);
lean_closure_set(v___f_3355_, 0, v___x_3349_);
lean_closure_set(v___f_3355_, 1, v___y_3295_);
lean_closure_set(v___f_3355_, 2, v___x_3350_);
lean_closure_set(v___f_3355_, 3, v_name_3265_);
lean_closure_set(v___f_3355_, 4, v_a_3344_);
lean_closure_set(v___f_3355_, 5, v___x_3351_);
lean_closure_set(v___f_3355_, 6, v___y_3297_);
lean_closure_set(v___f_3355_, 7, v_head_3245_);
lean_closure_set(v___f_3355_, 8, v___y_3290_);
lean_closure_set(v___f_3355_, 9, v___y_3291_);
lean_closure_set(v___f_3355_, 10, v___y_3292_);
lean_closure_set(v___f_3355_, 11, v___x_3346_);
lean_closure_set(v___f_3355_, 12, v___y_3289_);
lean_closure_set(v___f_3355_, 13, v___y_3298_);
lean_closure_set(v___f_3355_, 14, v___x_3286_);
lean_closure_set(v___f_3355_, 15, v___y_3296_);
lean_closure_set(v___f_3355_, 16, v___x_3352_);
lean_closure_set(v___f_3355_, 17, v___x_3353_);
lean_closure_set(v___f_3355_, 18, v___x_3354_);
v___x_3356_ = l_Lean_profileitIOUnsafe___redArg(v___x_3345_, v___x_3287_, v___f_3355_, v___y_3300_);
lean_dec_ref(v___x_3287_);
if (lean_obj_tag(v___x_3356_) == 0)
{
lean_object* v___x_3357_; uint8_t v___x_3358_; 
lean_dec_ref_known(v___x_3356_, 1);
v___x_3357_ = lean_display_cumulative_profiling_times();
v___x_3358_ = lean_unbox(v_fst_3277_);
lean_dec(v_fst_3277_);
if (v___x_3358_ == 0)
{
lean_dec_ref(v_env_3313_);
goto v___jp_3236_;
}
else
{
lean_object* v___x_3359_; 
v___x_3359_ = l_Lean_Environment_displayStats(v_env_3313_);
if (lean_obj_tag(v___x_3359_) == 0)
{
lean_dec_ref_known(v___x_3359_, 1);
goto v___jp_3236_;
}
else
{
lean_object* v_a_3360_; lean_object* v___x_3362_; uint8_t v_isShared_3363_; uint8_t v_isSharedCheck_3367_; 
v_a_3360_ = lean_ctor_get(v___x_3359_, 0);
v_isSharedCheck_3367_ = !lean_is_exclusive(v___x_3359_);
if (v_isSharedCheck_3367_ == 0)
{
v___x_3362_ = v___x_3359_;
v_isShared_3363_ = v_isSharedCheck_3367_;
goto v_resetjp_3361_;
}
else
{
lean_inc(v_a_3360_);
lean_dec(v___x_3359_);
v___x_3362_ = lean_box(0);
v_isShared_3363_ = v_isSharedCheck_3367_;
goto v_resetjp_3361_;
}
v_resetjp_3361_:
{
lean_object* v___x_3365_; 
if (v_isShared_3363_ == 0)
{
v___x_3365_ = v___x_3362_;
goto v_reusejp_3364_;
}
else
{
lean_object* v_reuseFailAlloc_3366_; 
v_reuseFailAlloc_3366_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3366_, 0, v_a_3360_);
v___x_3365_ = v_reuseFailAlloc_3366_;
goto v_reusejp_3364_;
}
v_reusejp_3364_:
{
return v___x_3365_;
}
}
}
}
}
else
{
lean_object* v_a_3368_; lean_object* v___x_3370_; uint8_t v_isShared_3371_; uint8_t v_isSharedCheck_3375_; 
lean_dec_ref(v_env_3313_);
lean_dec(v_fst_3277_);
v_a_3368_ = lean_ctor_get(v___x_3356_, 0);
v_isSharedCheck_3375_ = !lean_is_exclusive(v___x_3356_);
if (v_isSharedCheck_3375_ == 0)
{
v___x_3370_ = v___x_3356_;
v_isShared_3371_ = v_isSharedCheck_3375_;
goto v_resetjp_3369_;
}
else
{
lean_inc(v_a_3368_);
lean_dec(v___x_3356_);
v___x_3370_ = lean_box(0);
v_isShared_3371_ = v_isSharedCheck_3375_;
goto v_resetjp_3369_;
}
v_resetjp_3369_:
{
lean_object* v___x_3373_; 
if (v_isShared_3371_ == 0)
{
v___x_3373_ = v___x_3370_;
goto v_reusejp_3372_;
}
else
{
lean_object* v_reuseFailAlloc_3374_; 
v_reuseFailAlloc_3374_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3374_, 0, v_a_3368_);
v___x_3373_ = v_reuseFailAlloc_3374_;
goto v_reusejp_3372_;
}
v_reusejp_3372_:
{
return v___x_3373_;
}
}
}
}
}
else
{
lean_object* v___x_3377_; lean_object* v___x_3378_; lean_object* v___x_3379_; lean_object* v___x_3380_; lean_object* v___x_3381_; 
lean_dec_ref_known(v___x_3343_, 1);
lean_del_object(v___x_3315_);
lean_dec_ref(v_env_3313_);
lean_dec_ref(v___y_3301_);
lean_dec(v___y_3300_);
lean_dec(v___y_3298_);
lean_dec(v___y_3296_);
lean_dec(v___y_3292_);
lean_dec(v___y_3291_);
lean_dec_ref(v___y_3290_);
lean_dec(v___y_3289_);
lean_dec_ref(v___x_3287_);
lean_dec(v_fst_3277_);
lean_dec(v_name_3265_);
lean_dec(v_head_3245_);
v___x_3377_ = ((lean_object*)(l_main___closed__17));
v___x_3378_ = lean_string_append(v___x_3377_, v_head_3249_);
lean_dec(v_head_3249_);
v___x_3379_ = ((lean_object*)(l___private_LeanIR_0__setConfigOption___closed__1));
v___x_3380_ = lean_string_append(v___x_3378_, v___x_3379_);
v___x_3381_ = l_IO_eprintln___at___00main_spec__8(v___x_3380_);
if (lean_obj_tag(v___x_3381_) == 0)
{
lean_object* v___x_3383_; uint8_t v_isShared_3384_; uint8_t v_isSharedCheck_3389_; 
v_isSharedCheck_3389_ = !lean_is_exclusive(v___x_3381_);
if (v_isSharedCheck_3389_ == 0)
{
lean_object* v_unused_3390_; 
v_unused_3390_ = lean_ctor_get(v___x_3381_, 0);
lean_dec(v_unused_3390_);
v___x_3383_ = v___x_3381_;
v_isShared_3384_ = v_isSharedCheck_3389_;
goto v_resetjp_3382_;
}
else
{
lean_dec(v___x_3381_);
v___x_3383_ = lean_box(0);
v_isShared_3384_ = v_isSharedCheck_3389_;
goto v_resetjp_3382_;
}
v_resetjp_3382_:
{
lean_object* v___x_3385_; lean_object* v___x_3387_; 
v___x_3385_ = l_main___boxed__const__1;
if (v_isShared_3384_ == 0)
{
lean_ctor_set(v___x_3383_, 0, v___x_3385_);
v___x_3387_ = v___x_3383_;
goto v_reusejp_3386_;
}
else
{
lean_object* v_reuseFailAlloc_3388_; 
v_reuseFailAlloc_3388_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3388_, 0, v___x_3385_);
v___x_3387_ = v_reuseFailAlloc_3388_;
goto v_reusejp_3386_;
}
v_reusejp_3386_:
{
return v___x_3387_;
}
}
}
else
{
lean_object* v_a_3391_; lean_object* v___x_3393_; uint8_t v_isShared_3394_; uint8_t v_isSharedCheck_3398_; 
v_a_3391_ = lean_ctor_get(v___x_3381_, 0);
v_isSharedCheck_3398_ = !lean_is_exclusive(v___x_3381_);
if (v_isSharedCheck_3398_ == 0)
{
v___x_3393_ = v___x_3381_;
v_isShared_3394_ = v_isSharedCheck_3398_;
goto v_resetjp_3392_;
}
else
{
lean_inc(v_a_3391_);
lean_dec(v___x_3381_);
v___x_3393_ = lean_box(0);
v_isShared_3394_ = v_isSharedCheck_3398_;
goto v_resetjp_3392_;
}
v_resetjp_3392_:
{
lean_object* v___x_3396_; 
if (v_isShared_3394_ == 0)
{
v___x_3396_ = v___x_3393_;
goto v_reusejp_3395_;
}
else
{
lean_object* v_reuseFailAlloc_3397_; 
v_reuseFailAlloc_3397_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3397_, 0, v_a_3391_);
v___x_3396_ = v_reuseFailAlloc_3397_;
goto v_reusejp_3395_;
}
v_reusejp_3395_:
{
return v___x_3396_;
}
}
}
}
}
else
{
lean_object* v_a_3399_; lean_object* v___x_3401_; uint8_t v_isShared_3402_; uint8_t v_isSharedCheck_3406_; 
lean_del_object(v___x_3315_);
lean_dec_ref(v_env_3313_);
lean_dec_ref(v___y_3301_);
lean_dec(v___y_3300_);
lean_dec(v___y_3298_);
lean_dec(v___y_3296_);
lean_dec(v___y_3292_);
lean_dec(v___y_3291_);
lean_dec_ref(v___y_3290_);
lean_dec(v___y_3289_);
lean_dec_ref(v___x_3287_);
lean_dec(v_fst_3277_);
lean_dec(v_name_3265_);
lean_dec(v_head_3249_);
lean_dec(v_head_3245_);
v_a_3399_ = lean_ctor_get(v___x_3341_, 0);
v_isSharedCheck_3406_ = !lean_is_exclusive(v___x_3341_);
if (v_isSharedCheck_3406_ == 0)
{
v___x_3401_ = v___x_3341_;
v_isShared_3402_ = v_isSharedCheck_3406_;
goto v_resetjp_3400_;
}
else
{
lean_inc(v_a_3399_);
lean_dec(v___x_3341_);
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
}
}
else
{
lean_object* v_a_3409_; lean_object* v___x_3411_; uint8_t v_isShared_3412_; uint8_t v_isSharedCheck_3416_; 
lean_dec(v_a_3327_);
lean_dec_ref(v___x_3325_);
lean_del_object(v___x_3315_);
lean_dec_ref(v_env_3313_);
lean_dec_ref(v___y_3301_);
lean_dec(v___y_3300_);
lean_dec(v___y_3298_);
lean_dec(v___y_3296_);
lean_dec(v___y_3292_);
lean_dec(v___y_3291_);
lean_dec_ref(v___y_3290_);
lean_dec(v___y_3289_);
lean_dec_ref(v___x_3287_);
lean_del_object(v___x_3280_);
lean_dec(v_fst_3277_);
lean_dec(v_name_3265_);
lean_dec(v_head_3249_);
lean_del_object(v___x_3247_);
lean_dec(v_head_3245_);
v_a_3409_ = lean_ctor_get(v___x_3328_, 0);
v_isSharedCheck_3416_ = !lean_is_exclusive(v___x_3328_);
if (v_isSharedCheck_3416_ == 0)
{
v___x_3411_ = v___x_3328_;
v_isShared_3412_ = v_isSharedCheck_3416_;
goto v_resetjp_3410_;
}
else
{
lean_inc(v_a_3409_);
lean_dec(v___x_3328_);
v___x_3411_ = lean_box(0);
v_isShared_3412_ = v_isSharedCheck_3416_;
goto v_resetjp_3410_;
}
v_resetjp_3410_:
{
lean_object* v___x_3414_; 
if (v_isShared_3412_ == 0)
{
v___x_3414_ = v___x_3411_;
goto v_reusejp_3413_;
}
else
{
lean_object* v_reuseFailAlloc_3415_; 
v_reuseFailAlloc_3415_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3415_, 0, v_a_3409_);
v___x_3414_ = v_reuseFailAlloc_3415_;
goto v_reusejp_3413_;
}
v_reusejp_3413_:
{
return v___x_3414_;
}
}
}
}
else
{
lean_object* v_a_3417_; lean_object* v___x_3419_; uint8_t v_isShared_3420_; uint8_t v_isSharedCheck_3424_; 
lean_dec_ref(v___x_3325_);
lean_del_object(v___x_3315_);
lean_dec_ref(v_env_3313_);
lean_dec_ref(v___y_3301_);
lean_dec(v___y_3300_);
lean_dec(v___y_3298_);
lean_dec(v___y_3296_);
lean_dec(v___y_3292_);
lean_dec(v___y_3291_);
lean_dec_ref(v___y_3290_);
lean_dec(v___y_3289_);
lean_dec_ref(v___x_3287_);
lean_del_object(v___x_3280_);
lean_dec(v_fst_3277_);
lean_dec(v_name_3265_);
lean_dec(v_head_3249_);
lean_del_object(v___x_3247_);
lean_dec(v_head_3245_);
v_a_3417_ = lean_ctor_get(v___x_3326_, 0);
v_isSharedCheck_3424_ = !lean_is_exclusive(v___x_3326_);
if (v_isSharedCheck_3424_ == 0)
{
v___x_3419_ = v___x_3326_;
v_isShared_3420_ = v_isSharedCheck_3424_;
goto v_resetjp_3418_;
}
else
{
lean_inc(v_a_3417_);
lean_dec(v___x_3326_);
v___x_3419_ = lean_box(0);
v_isShared_3420_ = v_isSharedCheck_3424_;
goto v_resetjp_3418_;
}
v_resetjp_3418_:
{
lean_object* v___x_3422_; 
if (v_isShared_3420_ == 0)
{
v___x_3422_ = v___x_3419_;
goto v_reusejp_3421_;
}
else
{
lean_object* v_reuseFailAlloc_3423_; 
v_reuseFailAlloc_3423_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3423_, 0, v_a_3417_);
v___x_3422_ = v_reuseFailAlloc_3423_;
goto v_reusejp_3421_;
}
v_reusejp_3421_:
{
return v___x_3422_;
}
}
}
}
else
{
lean_object* v___x_3425_; lean_object* v___x_3427_; 
lean_del_object(v___x_3315_);
lean_dec_ref(v_env_3313_);
lean_dec_ref(v___y_3301_);
lean_dec(v___y_3300_);
lean_dec(v___y_3298_);
lean_dec(v___y_3296_);
lean_dec(v___y_3292_);
lean_dec(v___y_3291_);
lean_dec_ref(v___y_3290_);
lean_dec(v___y_3289_);
lean_dec_ref(v___x_3287_);
lean_del_object(v___x_3280_);
lean_dec(v_fst_3277_);
lean_dec(v_name_3265_);
lean_dec(v_head_3249_);
lean_del_object(v___x_3247_);
lean_dec(v_head_3245_);
v___x_3425_ = l_main___boxed__const__1;
if (v_isShared_3322_ == 0)
{
lean_ctor_set(v___x_3321_, 0, v___x_3425_);
v___x_3427_ = v___x_3321_;
goto v_reusejp_3426_;
}
else
{
lean_object* v_reuseFailAlloc_3428_; 
v_reuseFailAlloc_3428_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3428_, 0, v___x_3425_);
v___x_3427_ = v_reuseFailAlloc_3428_;
goto v_reusejp_3426_;
}
v_reusejp_3426_:
{
return v___x_3427_;
}
}
}
}
else
{
lean_object* v_a_3431_; lean_object* v___x_3433_; uint8_t v_isShared_3434_; uint8_t v_isSharedCheck_3438_; 
lean_del_object(v___x_3315_);
lean_dec_ref(v_env_3313_);
lean_dec_ref(v_messages_3312_);
lean_dec_ref(v___y_3301_);
lean_dec(v___y_3300_);
lean_dec(v___y_3298_);
lean_dec(v___y_3296_);
lean_dec(v___y_3292_);
lean_dec(v___y_3291_);
lean_dec_ref(v___y_3290_);
lean_dec(v___y_3289_);
lean_dec_ref(v___x_3287_);
lean_del_object(v___x_3280_);
lean_dec(v_fst_3277_);
lean_dec(v_name_3265_);
lean_dec(v_head_3249_);
lean_del_object(v___x_3247_);
lean_dec(v_head_3245_);
v_a_3431_ = lean_ctor_get(v___x_3319_, 0);
v_isSharedCheck_3438_ = !lean_is_exclusive(v___x_3319_);
if (v_isSharedCheck_3438_ == 0)
{
v___x_3433_ = v___x_3319_;
v_isShared_3434_ = v_isSharedCheck_3438_;
goto v_resetjp_3432_;
}
else
{
lean_inc(v_a_3431_);
lean_dec(v___x_3319_);
v___x_3433_ = lean_box(0);
v_isShared_3434_ = v_isSharedCheck_3438_;
goto v_resetjp_3432_;
}
v_resetjp_3432_:
{
lean_object* v___x_3436_; 
if (v_isShared_3434_ == 0)
{
v___x_3436_ = v___x_3433_;
goto v_reusejp_3435_;
}
else
{
lean_object* v_reuseFailAlloc_3437_; 
v_reuseFailAlloc_3437_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3437_, 0, v_a_3431_);
v___x_3436_ = v_reuseFailAlloc_3437_;
goto v_reusejp_3435_;
}
v_reusejp_3435_:
{
return v___x_3436_;
}
}
}
}
}
v___jp_3448_:
{
lean_object* v___x_3483_; lean_object* v___x_3484_; lean_object* v___x_3485_; size_t v_sz_3486_; size_t v___x_3487_; lean_object* v___x_3488_; 
lean_inc_ref(v___y_3468_);
v___x_3483_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_3483_, 0, v___y_3482_);
lean_ctor_set(v___x_3483_, 1, v_nextMacroScope_3469_);
lean_ctor_set(v___x_3483_, 2, v_ngen_3470_);
lean_ctor_set(v___x_3483_, 3, v_auxDeclNGen_3471_);
lean_ctor_set(v___x_3483_, 4, v_traceState_3472_);
lean_ctor_set(v___x_3483_, 5, v___y_3468_);
lean_ctor_set(v___x_3483_, 6, v_recordedDeps_3473_);
lean_ctor_set(v___x_3483_, 7, v_messages_3474_);
lean_ctor_set(v___x_3483_, 8, v_infoState_3475_);
lean_ctor_set(v___x_3483_, 9, v_snapshotTasks_3476_);
v___x_3484_ = lean_st_ref_put(v___y_3463_, v___x_3483_);
v___x_3485_ = lean_box(0);
v_sz_3486_ = lean_array_size(v___y_3465_);
v___x_3487_ = ((size_t)0ULL);
v___x_3488_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__14(v___y_3465_, v_sz_3486_, v___x_3487_, v___x_3485_, v___y_3481_, v___y_3463_);
lean_dec_ref(v___y_3465_);
if (lean_obj_tag(v___x_3488_) == 0)
{
lean_dec_ref_known(v___x_3488_, 1);
lean_dec_ref(v___y_3481_);
lean_dec(v___y_3463_);
v___y_3289_ = v___y_3450_;
v___y_3290_ = v___y_3449_;
v___y_3291_ = v___y_3451_;
v___y_3292_ = v___y_3453_;
v___y_3293_ = v___y_3452_;
v___y_3294_ = v___y_3455_;
v___y_3295_ = v___y_3454_;
v___y_3296_ = v___y_3456_;
v___y_3297_ = v___y_3457_;
v___y_3298_ = v___y_3458_;
v___y_3299_ = v___y_3464_;
v___y_3300_ = v___y_3459_;
v___y_3301_ = v___y_3460_;
v___y_3302_ = v___y_3466_;
v___y_3303_ = v___y_3461_;
v___y_3304_ = v___y_3462_;
v___y_3305_ = v___y_3467_;
v___y_3306_ = v___y_3468_;
v___y_3307_ = v___y_3477_;
v___y_3308_ = v___y_3478_;
v___y_3309_ = v___y_3479_;
v___y_3310_ = v___y_3480_;
goto v___jp_3288_;
}
else
{
lean_object* v_a_3489_; uint8_t v___x_3490_; 
v_a_3489_ = lean_ctor_get(v___x_3488_, 0);
lean_inc(v_a_3489_);
lean_dec_ref_known(v___x_3488_, 1);
v___x_3490_ = l_Lean_Exception_isInterrupt(v_a_3489_);
if (v___x_3490_ == 0)
{
lean_object* v___x_3491_; lean_object* v___x_3492_; 
v___x_3491_ = l_Lean_Exception_toMessageData(v_a_3489_);
lean_dec(v_a_3489_);
v___x_3492_ = l_Lean_logError___at___00main_spec__15(v___x_3491_, v___y_3481_, v___y_3463_);
lean_dec(v___y_3463_);
lean_dec_ref(v___y_3481_);
if (lean_obj_tag(v___x_3492_) == 0)
{
lean_dec_ref_known(v___x_3492_, 1);
v___y_3289_ = v___y_3450_;
v___y_3290_ = v___y_3449_;
v___y_3291_ = v___y_3451_;
v___y_3292_ = v___y_3453_;
v___y_3293_ = v___y_3452_;
v___y_3294_ = v___y_3455_;
v___y_3295_ = v___y_3454_;
v___y_3296_ = v___y_3456_;
v___y_3297_ = v___y_3457_;
v___y_3298_ = v___y_3458_;
v___y_3299_ = v___y_3464_;
v___y_3300_ = v___y_3459_;
v___y_3301_ = v___y_3460_;
v___y_3302_ = v___y_3466_;
v___y_3303_ = v___y_3461_;
v___y_3304_ = v___y_3462_;
v___y_3305_ = v___y_3467_;
v___y_3306_ = v___y_3468_;
v___y_3307_ = v___y_3477_;
v___y_3308_ = v___y_3478_;
v___y_3309_ = v___y_3479_;
v___y_3310_ = v___y_3480_;
goto v___jp_3288_;
}
else
{
lean_object* v___x_3493_; lean_object* v___x_3494_; 
lean_dec_ref_known(v___x_3492_, 1);
lean_dec(v___y_3464_);
lean_dec_ref(v___y_3460_);
lean_dec(v___y_3459_);
lean_dec(v___y_3458_);
lean_dec(v___y_3456_);
lean_dec(v___y_3453_);
lean_dec(v___y_3451_);
lean_dec(v___y_3450_);
lean_dec_ref(v___y_3449_);
lean_dec_ref(v___x_3287_);
lean_del_object(v___x_3280_);
lean_dec(v_fst_3277_);
lean_dec(v_name_3265_);
lean_dec(v_head_3249_);
lean_del_object(v___x_3247_);
lean_dec(v_head_3245_);
v___x_3493_ = lean_obj_once(&l_main___closed__21, &l_main___closed__21_once, _init_l_main___closed__21);
v___x_3494_ = l_panic___at___00main_spec__7(v___x_3493_);
return v___x_3494_;
}
}
else
{
lean_dec(v_a_3489_);
lean_dec_ref(v___y_3481_);
lean_dec(v___y_3463_);
v___y_3289_ = v___y_3450_;
v___y_3290_ = v___y_3449_;
v___y_3291_ = v___y_3451_;
v___y_3292_ = v___y_3453_;
v___y_3293_ = v___y_3452_;
v___y_3294_ = v___y_3455_;
v___y_3295_ = v___y_3454_;
v___y_3296_ = v___y_3456_;
v___y_3297_ = v___y_3457_;
v___y_3298_ = v___y_3458_;
v___y_3299_ = v___y_3464_;
v___y_3300_ = v___y_3459_;
v___y_3301_ = v___y_3460_;
v___y_3302_ = v___y_3466_;
v___y_3303_ = v___y_3461_;
v___y_3304_ = v___y_3462_;
v___y_3305_ = v___y_3467_;
v___y_3306_ = v___y_3468_;
v___y_3307_ = v___y_3477_;
v___y_3308_ = v___y_3478_;
v___y_3309_ = v___y_3479_;
v___y_3310_ = v___y_3480_;
goto v___jp_3288_;
}
}
}
v___jp_3495_:
{
lean_object* v___x_3537_; lean_object* v___x_3538_; lean_object* v___x_3539_; lean_object* v___x_3540_; lean_object* v___x_3541_; lean_object* v_env_3542_; lean_object* v_nextMacroScope_3543_; lean_object* v_ngen_3544_; lean_object* v_auxDeclNGen_3545_; lean_object* v_traceState_3546_; lean_object* v_recordedDeps_3547_; lean_object* v_messages_3548_; lean_object* v_infoState_3549_; lean_object* v_snapshotTasks_3550_; lean_object* v___x_3551_; uint8_t v___x_3552_; 
v___x_3537_ = l_Lean_maxRecDepth;
v___x_3538_ = l_Lean_Option_get___at___00main_spec__10(v___x_3287_, v___x_3537_);
lean_inc_ref(v___x_3287_);
v___x_3539_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_3539_, 0, v_fileName_3521_);
lean_ctor_set(v___x_3539_, 1, v_fileMap_3522_);
lean_ctor_set(v___x_3539_, 2, v___x_3287_);
lean_ctor_set(v___x_3539_, 3, v___x_3538_);
lean_ctor_set(v___x_3539_, 4, v_currNamespace_3523_);
lean_ctor_set(v___x_3539_, 5, v_openDecls_3524_);
lean_ctor_set(v___x_3539_, 6, v_initHeartbeats_3525_);
lean_ctor_set(v___x_3539_, 7, v_maxHeartbeats_3526_);
lean_ctor_set(v___x_3539_, 8, v_quotContext_3527_);
lean_ctor_set(v___x_3539_, 9, v_currMacroScope_3528_);
lean_ctor_set(v___x_3539_, 10, v_cancelTk_x3f_3529_);
lean_ctor_set(v___x_3539_, 11, v_inheritedTraceOptions_3530_);
v___x_3540_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_3540_, 0, v___x_3539_);
lean_ctor_set(v___x_3540_, 1, v_currRecDepth_3531_);
lean_ctor_set(v___x_3540_, 2, v_ref_3532_);
lean_ctor_set_uint16(v___x_3540_, sizeof(void*)*3, v___y_3520_);
lean_ctor_set_uint8(v___x_3540_, sizeof(void*)*3 + 2, v_suppressElabErrors_3533_);
lean_ctor_set_uint8(v___x_3540_, sizeof(void*)*3 + 3, v_checkDeprecated_3534_);
lean_ctor_set_uint8(v___x_3540_, sizeof(void*)*3 + 4, v_isRecordingDeps_3535_);
v___x_3541_ = lean_st_ref_take(v___y_3536_);
v_env_3542_ = lean_ctor_get(v___x_3541_, 0);
lean_inc_ref(v_env_3542_);
v_nextMacroScope_3543_ = lean_ctor_get(v___x_3541_, 1);
lean_inc(v_nextMacroScope_3543_);
v_ngen_3544_ = lean_ctor_get(v___x_3541_, 2);
lean_inc_ref(v_ngen_3544_);
v_auxDeclNGen_3545_ = lean_ctor_get(v___x_3541_, 3);
lean_inc_ref(v_auxDeclNGen_3545_);
v_traceState_3546_ = lean_ctor_get(v___x_3541_, 4);
lean_inc_ref(v_traceState_3546_);
v_recordedDeps_3547_ = lean_ctor_get(v___x_3541_, 6);
lean_inc_ref(v_recordedDeps_3547_);
v_messages_3548_ = lean_ctor_get(v___x_3541_, 7);
lean_inc_ref(v_messages_3548_);
v_infoState_3549_ = lean_ctor_get(v___x_3541_, 8);
lean_inc_ref(v_infoState_3549_);
v_snapshotTasks_3550_ = lean_ctor_get(v___x_3541_, 9);
lean_inc_ref(v_snapshotTasks_3550_);
lean_dec(v___x_3541_);
v___x_3551_ = lean_array_get_size(v___y_3512_);
v___x_3552_ = lean_nat_dec_lt(v___x_3286_, v___x_3551_);
if (v___x_3552_ == 0)
{
lean_object* v___x_3553_; 
lean_inc_ref(v___y_3510_);
v___x_3553_ = l_Lean_SimplePersistentEnvExtension_setState___redArg(v___y_3510_, v_env_3542_, v___x_3261_);
v___y_3449_ = v___y_3497_;
v___y_3450_ = v___y_3496_;
v___y_3451_ = v___y_3498_;
v___y_3452_ = v___y_3500_;
v___y_3453_ = v___y_3499_;
v___y_3454_ = v___y_3502_;
v___y_3455_ = v___y_3501_;
v___y_3456_ = v___y_3503_;
v___y_3457_ = v___y_3504_;
v___y_3458_ = v___y_3505_;
v___y_3459_ = v___y_3506_;
v___y_3460_ = v___y_3507_;
v___y_3461_ = v___y_3508_;
v___y_3462_ = v___y_3509_;
v___y_3463_ = v___y_3536_;
v___y_3464_ = v___y_3511_;
v___y_3465_ = v___y_3512_;
v___y_3466_ = v___y_3513_;
v___y_3467_ = v___y_3514_;
v___y_3468_ = v___y_3515_;
v_nextMacroScope_3469_ = v_nextMacroScope_3543_;
v_ngen_3470_ = v_ngen_3544_;
v_auxDeclNGen_3471_ = v_auxDeclNGen_3545_;
v_traceState_3472_ = v_traceState_3546_;
v_recordedDeps_3473_ = v_recordedDeps_3547_;
v_messages_3474_ = v_messages_3548_;
v_infoState_3475_ = v_infoState_3549_;
v_snapshotTasks_3476_ = v_snapshotTasks_3550_;
v___y_3477_ = v___y_3516_;
v___y_3478_ = v___y_3517_;
v___y_3479_ = v___y_3518_;
v___y_3480_ = v___y_3519_;
v___y_3481_ = v___x_3540_;
v___y_3482_ = v___x_3553_;
goto v___jp_3448_;
}
else
{
size_t v___x_3554_; size_t v___x_3555_; lean_object* v___x_3556_; lean_object* v___x_3557_; 
v___x_3554_ = ((size_t)0ULL);
v___x_3555_ = lean_usize_of_nat(v___x_3551_);
v___x_3556_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__16(v___y_3512_, v___x_3554_, v___x_3555_, v___x_3261_);
lean_inc_ref(v___y_3510_);
v___x_3557_ = l_Lean_SimplePersistentEnvExtension_setState___redArg(v___y_3510_, v_env_3542_, v___x_3556_);
v___y_3449_ = v___y_3497_;
v___y_3450_ = v___y_3496_;
v___y_3451_ = v___y_3498_;
v___y_3452_ = v___y_3500_;
v___y_3453_ = v___y_3499_;
v___y_3454_ = v___y_3502_;
v___y_3455_ = v___y_3501_;
v___y_3456_ = v___y_3503_;
v___y_3457_ = v___y_3504_;
v___y_3458_ = v___y_3505_;
v___y_3459_ = v___y_3506_;
v___y_3460_ = v___y_3507_;
v___y_3461_ = v___y_3508_;
v___y_3462_ = v___y_3509_;
v___y_3463_ = v___y_3536_;
v___y_3464_ = v___y_3511_;
v___y_3465_ = v___y_3512_;
v___y_3466_ = v___y_3513_;
v___y_3467_ = v___y_3514_;
v___y_3468_ = v___y_3515_;
v_nextMacroScope_3469_ = v_nextMacroScope_3543_;
v_ngen_3470_ = v_ngen_3544_;
v_auxDeclNGen_3471_ = v_auxDeclNGen_3545_;
v_traceState_3472_ = v_traceState_3546_;
v_recordedDeps_3473_ = v_recordedDeps_3547_;
v_messages_3474_ = v_messages_3548_;
v_infoState_3475_ = v_infoState_3549_;
v_snapshotTasks_3476_ = v_snapshotTasks_3550_;
v___y_3477_ = v___y_3516_;
v___y_3478_ = v___y_3517_;
v___y_3479_ = v___y_3518_;
v___y_3480_ = v___y_3519_;
v___y_3481_ = v___x_3540_;
v___y_3482_ = v___x_3557_;
goto v___jp_3448_;
}
}
v___jp_3558_:
{
lean_object* v___x_3586_; lean_object* v_env_3587_; lean_object* v_nextMacroScope_3588_; lean_object* v_ngen_3589_; lean_object* v_auxDeclNGen_3590_; lean_object* v_traceState_3591_; lean_object* v_recordedDeps_3592_; lean_object* v_messages_3593_; lean_object* v_infoState_3594_; lean_object* v_snapshotTasks_3595_; lean_object* v___x_3597_; uint8_t v_isShared_3598_; uint8_t v_isSharedCheck_3620_; 
v___x_3586_ = lean_st_ref_take(v___y_3574_);
v_env_3587_ = lean_ctor_get(v___x_3586_, 0);
v_nextMacroScope_3588_ = lean_ctor_get(v___x_3586_, 1);
v_ngen_3589_ = lean_ctor_get(v___x_3586_, 2);
v_auxDeclNGen_3590_ = lean_ctor_get(v___x_3586_, 3);
v_traceState_3591_ = lean_ctor_get(v___x_3586_, 4);
v_recordedDeps_3592_ = lean_ctor_get(v___x_3586_, 6);
v_messages_3593_ = lean_ctor_get(v___x_3586_, 7);
v_infoState_3594_ = lean_ctor_get(v___x_3586_, 8);
v_snapshotTasks_3595_ = lean_ctor_get(v___x_3586_, 9);
v_isSharedCheck_3620_ = !lean_is_exclusive(v___x_3586_);
if (v_isSharedCheck_3620_ == 0)
{
lean_object* v_unused_3621_; 
v_unused_3621_ = lean_ctor_get(v___x_3586_, 5);
lean_dec(v_unused_3621_);
v___x_3597_ = v___x_3586_;
v_isShared_3598_ = v_isSharedCheck_3620_;
goto v_resetjp_3596_;
}
else
{
lean_inc(v_snapshotTasks_3595_);
lean_inc(v_infoState_3594_);
lean_inc(v_messages_3593_);
lean_inc(v_recordedDeps_3592_);
lean_inc(v_traceState_3591_);
lean_inc(v_auxDeclNGen_3590_);
lean_inc(v_ngen_3589_);
lean_inc(v_nextMacroScope_3588_);
lean_inc(v_env_3587_);
lean_dec(v___x_3586_);
v___x_3597_ = lean_box(0);
v_isShared_3598_ = v_isSharedCheck_3620_;
goto v_resetjp_3596_;
}
v_resetjp_3596_:
{
lean_object* v___x_3599_; lean_object* v___x_3601_; 
v___x_3599_ = l_Lean_Kernel_enableDiag(v_env_3587_, v___y_3582_);
lean_inc_ref(v___y_3579_);
if (v_isShared_3598_ == 0)
{
lean_ctor_set(v___x_3597_, 5, v___y_3579_);
lean_ctor_set(v___x_3597_, 0, v___x_3599_);
v___x_3601_ = v___x_3597_;
goto v_reusejp_3600_;
}
else
{
lean_object* v_reuseFailAlloc_3619_; 
v_reuseFailAlloc_3619_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3619_, 0, v___x_3599_);
lean_ctor_set(v_reuseFailAlloc_3619_, 1, v_nextMacroScope_3588_);
lean_ctor_set(v_reuseFailAlloc_3619_, 2, v_ngen_3589_);
lean_ctor_set(v_reuseFailAlloc_3619_, 3, v_auxDeclNGen_3590_);
lean_ctor_set(v_reuseFailAlloc_3619_, 4, v_traceState_3591_);
lean_ctor_set(v_reuseFailAlloc_3619_, 5, v___y_3579_);
lean_ctor_set(v_reuseFailAlloc_3619_, 6, v_recordedDeps_3592_);
lean_ctor_set(v_reuseFailAlloc_3619_, 7, v_messages_3593_);
lean_ctor_set(v_reuseFailAlloc_3619_, 8, v_infoState_3594_);
lean_ctor_set(v_reuseFailAlloc_3619_, 9, v_snapshotTasks_3595_);
v___x_3601_ = v_reuseFailAlloc_3619_;
goto v_reusejp_3600_;
}
v_reusejp_3600_:
{
lean_object* v___x_3602_; lean_object* v_toCold_3603_; lean_object* v_currRecDepth_3604_; lean_object* v_ref_3605_; uint8_t v_suppressElabErrors_3606_; uint8_t v_checkDeprecated_3607_; uint8_t v_isRecordingDeps_3608_; lean_object* v_fileName_3609_; lean_object* v_fileMap_3610_; lean_object* v_currNamespace_3611_; lean_object* v_openDecls_3612_; lean_object* v_initHeartbeats_3613_; lean_object* v_maxHeartbeats_3614_; lean_object* v_quotContext_3615_; lean_object* v_currMacroScope_3616_; lean_object* v_cancelTk_x3f_3617_; lean_object* v_inheritedTraceOptions_3618_; 
v___x_3602_ = lean_st_ref_put(v___y_3574_, v___x_3601_);
v_toCold_3603_ = lean_ctor_get(v___y_3569_, 0);
lean_inc_ref(v_toCold_3603_);
v_currRecDepth_3604_ = lean_ctor_get(v___y_3569_, 1);
lean_inc(v_currRecDepth_3604_);
v_ref_3605_ = lean_ctor_get(v___y_3569_, 2);
lean_inc(v_ref_3605_);
v_suppressElabErrors_3606_ = lean_ctor_get_uint8(v___y_3569_, sizeof(void*)*3 + 2);
v_checkDeprecated_3607_ = lean_ctor_get_uint8(v___y_3569_, sizeof(void*)*3 + 3);
v_isRecordingDeps_3608_ = lean_ctor_get_uint8(v___y_3569_, sizeof(void*)*3 + 4);
lean_dec_ref(v___y_3569_);
v_fileName_3609_ = lean_ctor_get(v_toCold_3603_, 0);
lean_inc_ref(v_fileName_3609_);
v_fileMap_3610_ = lean_ctor_get(v_toCold_3603_, 1);
lean_inc_ref(v_fileMap_3610_);
v_currNamespace_3611_ = lean_ctor_get(v_toCold_3603_, 4);
lean_inc(v_currNamespace_3611_);
v_openDecls_3612_ = lean_ctor_get(v_toCold_3603_, 5);
lean_inc(v_openDecls_3612_);
v_initHeartbeats_3613_ = lean_ctor_get(v_toCold_3603_, 6);
lean_inc(v_initHeartbeats_3613_);
v_maxHeartbeats_3614_ = lean_ctor_get(v_toCold_3603_, 7);
lean_inc(v_maxHeartbeats_3614_);
v_quotContext_3615_ = lean_ctor_get(v_toCold_3603_, 8);
lean_inc(v_quotContext_3615_);
v_currMacroScope_3616_ = lean_ctor_get(v_toCold_3603_, 9);
lean_inc(v_currMacroScope_3616_);
v_cancelTk_x3f_3617_ = lean_ctor_get(v_toCold_3603_, 10);
lean_inc(v_cancelTk_x3f_3617_);
v_inheritedTraceOptions_3618_ = lean_ctor_get(v_toCold_3603_, 11);
lean_inc_ref(v_inheritedTraceOptions_3618_);
lean_dec_ref(v_toCold_3603_);
lean_inc(v___y_3574_);
v___y_3496_ = v___y_3560_;
v___y_3497_ = v___y_3559_;
v___y_3498_ = v___y_3561_;
v___y_3499_ = v___y_3563_;
v___y_3500_ = v___y_3562_;
v___y_3501_ = v___y_3565_;
v___y_3502_ = v___y_3564_;
v___y_3503_ = v___y_3566_;
v___y_3504_ = v___y_3567_;
v___y_3505_ = v___y_3568_;
v___y_3506_ = v___y_3570_;
v___y_3507_ = v___y_3571_;
v___y_3508_ = v___y_3572_;
v___y_3509_ = v___y_3573_;
v___y_3510_ = v___y_3575_;
v___y_3511_ = v___y_3574_;
v___y_3512_ = v___y_3576_;
v___y_3513_ = v___y_3577_;
v___y_3514_ = v___y_3578_;
v___y_3515_ = v___y_3579_;
v___y_3516_ = v___y_3580_;
v___y_3517_ = v___y_3581_;
v___y_3518_ = v___y_3583_;
v___y_3519_ = v___y_3584_;
v___y_3520_ = v___y_3585_;
v_fileName_3521_ = v_fileName_3609_;
v_fileMap_3522_ = v_fileMap_3610_;
v_currNamespace_3523_ = v_currNamespace_3611_;
v_openDecls_3524_ = v_openDecls_3612_;
v_initHeartbeats_3525_ = v_initHeartbeats_3613_;
v_maxHeartbeats_3526_ = v_maxHeartbeats_3614_;
v_quotContext_3527_ = v_quotContext_3615_;
v_currMacroScope_3528_ = v_currMacroScope_3616_;
v_cancelTk_x3f_3529_ = v_cancelTk_x3f_3617_;
v_inheritedTraceOptions_3530_ = v_inheritedTraceOptions_3618_;
v_currRecDepth_3531_ = v_currRecDepth_3604_;
v_ref_3532_ = v_ref_3605_;
v_suppressElabErrors_3533_ = v_suppressElabErrors_3606_;
v_checkDeprecated_3534_ = v_checkDeprecated_3607_;
v_isRecordingDeps_3535_ = v_isRecordingDeps_3608_;
v___y_3536_ = v___y_3574_;
goto v___jp_3495_;
}
}
}
}
}
else
{
lean_object* v_a_3910_; lean_object* v___x_3912_; uint8_t v_isShared_3913_; uint8_t v_isSharedCheck_3917_; 
lean_dec_ref(v___f_3269_);
lean_dec(v_importArts_3267_);
lean_dec(v_name_3265_);
lean_dec(v_head_3249_);
lean_del_object(v___x_3247_);
lean_dec(v_head_3245_);
lean_del_object(v___x_3243_);
v_a_3910_ = lean_ctor_get(v___x_3275_, 0);
v_isSharedCheck_3917_ = !lean_is_exclusive(v___x_3275_);
if (v_isSharedCheck_3917_ == 0)
{
v___x_3912_ = v___x_3275_;
v_isShared_3913_ = v_isSharedCheck_3917_;
goto v_resetjp_3911_;
}
else
{
lean_inc(v_a_3910_);
lean_dec(v___x_3275_);
v___x_3912_ = lean_box(0);
v_isShared_3913_ = v_isSharedCheck_3917_;
goto v_resetjp_3911_;
}
v_resetjp_3911_:
{
lean_object* v___x_3915_; 
if (v_isShared_3913_ == 0)
{
v___x_3915_ = v___x_3912_;
goto v_reusejp_3914_;
}
else
{
lean_object* v_reuseFailAlloc_3916_; 
v_reuseFailAlloc_3916_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3916_, 0, v_a_3910_);
v___x_3915_ = v_reuseFailAlloc_3916_;
goto v_reusejp_3914_;
}
v_reusejp_3914_:
{
return v___x_3915_;
}
}
}
}
}
else
{
lean_object* v_a_3919_; lean_object* v___x_3921_; uint8_t v_isShared_3922_; uint8_t v_isSharedCheck_3926_; 
lean_del_object(v___x_3252_);
lean_dec(v_tail_3250_);
lean_dec(v_head_3249_);
lean_del_object(v___x_3247_);
lean_dec(v_head_3245_);
lean_del_object(v___x_3243_);
v_a_3919_ = lean_ctor_get(v___x_3263_, 0);
v_isSharedCheck_3926_ = !lean_is_exclusive(v___x_3263_);
if (v_isSharedCheck_3926_ == 0)
{
v___x_3921_ = v___x_3263_;
v_isShared_3922_ = v_isSharedCheck_3926_;
goto v_resetjp_3920_;
}
else
{
lean_inc(v_a_3919_);
lean_dec(v___x_3263_);
v___x_3921_ = lean_box(0);
v_isShared_3922_ = v_isSharedCheck_3926_;
goto v_resetjp_3920_;
}
v_resetjp_3920_:
{
lean_object* v___x_3924_; 
if (v_isShared_3922_ == 0)
{
v___x_3924_ = v___x_3921_;
goto v_reusejp_3923_;
}
else
{
lean_object* v_reuseFailAlloc_3925_; 
v_reuseFailAlloc_3925_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3925_, 0, v_a_3919_);
v___x_3924_ = v_reuseFailAlloc_3925_;
goto v_reusejp_3923_;
}
v_reusejp_3923_:
{
return v___x_3924_;
}
}
}
}
}
}
}
else
{
lean_dec(v_tail_3240_);
lean_dec_ref_known(v_tail_3239_, 2);
lean_dec_ref_known(v_args_3214_, 2);
goto v___jp_3216_;
}
}
else
{
lean_dec(v_tail_3239_);
lean_dec_ref_known(v_args_3214_, 2);
goto v___jp_3216_;
}
}
else
{
lean_dec(v_args_3214_);
goto v___jp_3216_;
}
v___jp_3216_:
{
lean_object* v___x_3217_; lean_object* v___x_3218_; 
v___x_3217_ = ((lean_object*)(l_main___closed__0));
v___x_3218_ = l_IO_println___at___00main_spec__1(v___x_3217_);
if (lean_obj_tag(v___x_3218_) == 0)
{
lean_object* v___x_3220_; uint8_t v_isShared_3221_; uint8_t v_isSharedCheck_3226_; 
v_isSharedCheck_3226_ = !lean_is_exclusive(v___x_3218_);
if (v_isSharedCheck_3226_ == 0)
{
lean_object* v_unused_3227_; 
v_unused_3227_ = lean_ctor_get(v___x_3218_, 0);
lean_dec(v_unused_3227_);
v___x_3220_ = v___x_3218_;
v_isShared_3221_ = v_isSharedCheck_3226_;
goto v_resetjp_3219_;
}
else
{
lean_dec(v___x_3218_);
v___x_3220_ = lean_box(0);
v_isShared_3221_ = v_isSharedCheck_3226_;
goto v_resetjp_3219_;
}
v_resetjp_3219_:
{
lean_object* v___x_3222_; lean_object* v___x_3224_; 
v___x_3222_ = l_main___boxed__const__1;
if (v_isShared_3221_ == 0)
{
lean_ctor_set(v___x_3220_, 0, v___x_3222_);
v___x_3224_ = v___x_3220_;
goto v_reusejp_3223_;
}
else
{
lean_object* v_reuseFailAlloc_3225_; 
v_reuseFailAlloc_3225_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3225_, 0, v___x_3222_);
v___x_3224_ = v_reuseFailAlloc_3225_;
goto v_reusejp_3223_;
}
v_reusejp_3223_:
{
return v___x_3224_;
}
}
}
else
{
lean_object* v_a_3228_; lean_object* v___x_3230_; uint8_t v_isShared_3231_; uint8_t v_isSharedCheck_3235_; 
v_a_3228_ = lean_ctor_get(v___x_3218_, 0);
v_isSharedCheck_3235_ = !lean_is_exclusive(v___x_3218_);
if (v_isSharedCheck_3235_ == 0)
{
v___x_3230_ = v___x_3218_;
v_isShared_3231_ = v_isSharedCheck_3235_;
goto v_resetjp_3229_;
}
else
{
lean_inc(v_a_3228_);
lean_dec(v___x_3218_);
v___x_3230_ = lean_box(0);
v_isShared_3231_ = v_isSharedCheck_3235_;
goto v_resetjp_3229_;
}
v_resetjp_3229_:
{
lean_object* v___x_3233_; 
if (v_isShared_3231_ == 0)
{
v___x_3233_ = v___x_3230_;
goto v_reusejp_3232_;
}
else
{
lean_object* v_reuseFailAlloc_3234_; 
v_reuseFailAlloc_3234_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3234_, 0, v_a_3228_);
v___x_3233_ = v_reuseFailAlloc_3234_;
goto v_reusejp_3232_;
}
v_reusejp_3232_:
{
return v___x_3233_;
}
}
}
}
v___jp_3236_:
{
lean_object* v___x_3237_; lean_object* v___x_3238_; 
v___x_3237_ = l_main___boxed__const__2;
v___x_3238_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3238_, 0, v___x_3237_);
return v___x_3238_;
}
}
}
LEAN_EXPORT lean_object* l_main___boxed(lean_object* v_args_3932_, lean_object* v_a_3933_){
_start:
{
lean_object* v_res_3934_; 
v_res_3934_ = _lean_main(v_args_3932_);
return v_res_3934_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__2(lean_object* v_as_3935_, lean_object* v_as_x27_3936_, lean_object* v_b_3937_, lean_object* v_a_3938_){
_start:
{
lean_object* v___x_3940_; 
v___x_3940_ = l_List_forIn_x27_loop___at___00main_spec__2___redArg(v_as_x27_3936_, v_b_3937_);
return v___x_3940_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__2___boxed(lean_object* v_as_3941_, lean_object* v_as_x27_3942_, lean_object* v_b_3943_, lean_object* v_a_3944_, lean_object* v___y_3945_){
_start:
{
lean_object* v_res_3946_; 
v_res_3946_ = l_List_forIn_x27_loop___at___00main_spec__2(v_as_3941_, v_as_x27_3942_, v_b_3943_, v_a_3944_);
lean_dec(v_as_x27_3942_);
lean_dec(v_as_3941_);
return v_res_3946_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21(lean_object* v___y_3947_, lean_object* v___y_3948_){
_start:
{
lean_object* v___x_3950_; 
v___x_3950_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___redArg(v___y_3948_);
return v___x_3950_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21___boxed(lean_object* v___y_3951_, lean_object* v___y_3952_, lean_object* v___y_3953_){
_start:
{
lean_object* v_res_3954_; 
v_res_3954_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__21(v___y_3951_, v___y_3952_);
lean_dec(v___y_3952_);
lean_dec_ref(v___y_3951_);
return v_res_3954_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00main_spec__17(lean_object* v_00_u03b2_3955_, lean_object* v_x_3956_, lean_object* v_x_3957_, lean_object* v_x_3958_){
_start:
{
lean_object* v___x_3959_; 
v___x_3959_ = l_Lean_PersistentHashMap_insert___at___00main_spec__17___redArg(v_x_3956_, v_x_3957_, v_x_3958_);
return v___x_3959_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00main_spec__6_spec__9(lean_object* v_00_u03b2_3960_, lean_object* v_a_3961_, lean_object* v_x_3962_){
_start:
{
uint8_t v___x_3963_; 
v___x_3963_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00main_spec__6_spec__9___redArg(v_a_3961_, v_x_3962_);
return v___x_3963_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00main_spec__6_spec__9___boxed(lean_object* v_00_u03b2_3964_, lean_object* v_a_3965_, lean_object* v_x_3966_){
_start:
{
uint8_t v_res_3967_; lean_object* v_r_3968_; 
v_res_3967_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00main_spec__6_spec__9(v_00_u03b2_3964_, v_a_3965_, v_x_3966_);
lean_dec(v_x_3966_);
lean_dec(v_a_3965_);
v_r_3968_ = lean_box(v_res_3967_);
return v_r_3968_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22(lean_object* v_00_u03b2_3969_, lean_object* v_m_3970_, lean_object* v_a_3971_, lean_object* v_fallback_3972_){
_start:
{
lean_object* v___x_3973_; 
v___x_3973_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22___redArg(v_m_3970_, v_a_3971_, v_fallback_3972_);
return v___x_3973_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22___boxed(lean_object* v_00_u03b2_3974_, lean_object* v_m_3975_, lean_object* v_a_3976_, lean_object* v_fallback_3977_){
_start:
{
lean_object* v_res_3978_; 
v_res_3978_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22(v_00_u03b2_3974_, v_m_3975_, v_a_3976_, v_fallback_3977_);
lean_dec(v_fallback_3977_);
lean_dec_ref(v_a_3976_);
lean_dec_ref(v_m_3975_);
return v_res_3978_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23(lean_object* v_00_u03b2_3979_, lean_object* v_m_3980_, lean_object* v_a_3981_, lean_object* v_b_3982_){
_start:
{
lean_object* v___x_3983_; 
v___x_3983_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23___redArg(v_m_3980_, v_a_3981_, v_b_3982_);
return v___x_3983_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26(lean_object* v_n_3984_, lean_object* v_as_3985_, lean_object* v_lo_3986_, lean_object* v_hi_3987_, lean_object* v_w_3988_, lean_object* v_hlo_3989_, lean_object* v_hhi_3990_){
_start:
{
lean_object* v___x_3991_; 
v___x_3991_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26___redArg(v_n_3984_, v_as_3985_, v_lo_3986_, v_hi_3987_);
return v___x_3991_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26___boxed(lean_object* v_n_3992_, lean_object* v_as_3993_, lean_object* v_lo_3994_, lean_object* v_hi_3995_, lean_object* v_w_3996_, lean_object* v_hlo_3997_, lean_object* v_hhi_3998_){
_start:
{
lean_object* v_res_3999_; 
v_res_3999_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26(v_n_3992_, v_as_3993_, v_lo_3994_, v_hi_3995_, v_w_3996_, v_hlo_3997_, v_hhi_3998_);
lean_dec(v_hi_3995_);
lean_dec(v_n_3992_);
return v_res_3999_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38(lean_object* v_00_u03b2_4000_, lean_object* v_x_4001_, size_t v_x_4002_, size_t v_x_4003_, lean_object* v_x_4004_, lean_object* v_x_4005_){
_start:
{
lean_object* v___x_4006_; 
v___x_4006_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38___redArg(v_x_4001_, v_x_4002_, v_x_4003_, v_x_4004_, v_x_4005_);
return v___x_4006_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38___boxed(lean_object* v_00_u03b2_4007_, lean_object* v_x_4008_, lean_object* v_x_4009_, lean_object* v_x_4010_, lean_object* v_x_4011_, lean_object* v_x_4012_){
_start:
{
size_t v_x_43740__boxed_4013_; size_t v_x_43741__boxed_4014_; lean_object* v_res_4015_; 
v_x_43740__boxed_4013_ = lean_unbox_usize(v_x_4009_);
lean_dec(v_x_4009_);
v_x_43741__boxed_4014_ = lean_unbox_usize(v_x_4010_);
lean_dec(v_x_4010_);
v_res_4015_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38(v_00_u03b2_4007_, v_x_4008_, v_x_43740__boxed_4013_, v_x_43741__boxed_4014_, v_x_4011_, v_x_4012_);
return v_res_4015_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22_spec__26(lean_object* v_00_u03b2_4016_, lean_object* v_a_4017_, lean_object* v_fallback_4018_, lean_object* v_x_4019_){
_start:
{
lean_object* v___x_4020_; 
v___x_4020_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22_spec__26___redArg(v_a_4017_, v_fallback_4018_, v_x_4019_);
return v___x_4020_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22_spec__26___boxed(lean_object* v_00_u03b2_4021_, lean_object* v_a_4022_, lean_object* v_fallback_4023_, lean_object* v_x_4024_){
_start:
{
lean_object* v_res_4025_; 
v_res_4025_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__22_spec__26(v_00_u03b2_4021_, v_a_4022_, v_fallback_4023_, v_x_4024_);
lean_dec(v_x_4024_);
lean_dec(v_fallback_4023_);
lean_dec_ref(v_a_4022_);
return v_res_4025_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__28(lean_object* v_00_u03b2_4026_, lean_object* v_a_4027_, lean_object* v_x_4028_){
_start:
{
uint8_t v___x_4029_; 
v___x_4029_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__28___redArg(v_a_4027_, v_x_4028_);
return v___x_4029_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__28___boxed(lean_object* v_00_u03b2_4030_, lean_object* v_a_4031_, lean_object* v_x_4032_){
_start:
{
uint8_t v_res_4033_; lean_object* v_r_4034_; 
v_res_4033_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__28(v_00_u03b2_4030_, v_a_4031_, v_x_4032_);
lean_dec(v_x_4032_);
lean_dec_ref(v_a_4031_);
v_r_4034_ = lean_box(v_res_4033_);
return v_r_4034_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29(lean_object* v_00_u03b2_4035_, lean_object* v_data_4036_){
_start:
{
lean_object* v___x_4037_; 
v___x_4037_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29___redArg(v_data_4036_);
return v___x_4037_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__30(lean_object* v_00_u03b2_4038_, lean_object* v_a_4039_, lean_object* v_b_4040_, lean_object* v_x_4041_){
_start:
{
lean_object* v___x_4042_; 
v___x_4042_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__30___redArg(v_a_4039_, v_b_4040_, v_x_4041_);
return v___x_4042_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26_spec__36(lean_object* v_n_4043_, lean_object* v_lo_4044_, lean_object* v_hi_4045_, lean_object* v_hhi_4046_, lean_object* v_pivot_4047_, lean_object* v_as_4048_, lean_object* v_i_4049_, lean_object* v_k_4050_, lean_object* v_ilo_4051_, lean_object* v_ik_4052_, lean_object* v_w_4053_){
_start:
{
lean_object* v___x_4054_; 
v___x_4054_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26_spec__36___redArg(v_hi_4045_, v_pivot_4047_, v_as_4048_, v_i_4049_, v_k_4050_);
return v___x_4054_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26_spec__36___boxed(lean_object* v_n_4055_, lean_object* v_lo_4056_, lean_object* v_hi_4057_, lean_object* v_hhi_4058_, lean_object* v_pivot_4059_, lean_object* v_as_4060_, lean_object* v_i_4061_, lean_object* v_k_4062_, lean_object* v_ilo_4063_, lean_object* v_ik_4064_, lean_object* v_w_4065_){
_start:
{
lean_object* v_res_4066_; 
v_res_4066_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__26_spec__36(v_n_4055_, v_lo_4056_, v_hi_4057_, v_hhi_4058_, v_pivot_4059_, v_as_4060_, v_i_4061_, v_k_4062_, v_ilo_4063_, v_ik_4064_, v_w_4065_);
lean_dec_ref(v_pivot_4059_);
lean_dec(v_hi_4057_);
lean_dec(v_lo_4056_);
lean_dec(v_n_4055_);
return v_res_4066_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32_spec__45(lean_object* v_as_4067_, size_t v_sz_4068_, size_t v_i_4069_, lean_object* v_b_4070_, lean_object* v___y_4071_, lean_object* v___y_4072_){
_start:
{
lean_object* v___x_4074_; 
v___x_4074_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32_spec__45___redArg(v_as_4067_, v_sz_4068_, v_i_4069_, v_b_4070_, v___y_4071_);
return v___x_4074_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32_spec__45___boxed(lean_object* v_as_4075_, lean_object* v_sz_4076_, lean_object* v_i_4077_, lean_object* v_b_4078_, lean_object* v___y_4079_, lean_object* v___y_4080_, lean_object* v___y_4081_){
_start:
{
size_t v_sz_boxed_4082_; size_t v_i_boxed_4083_; lean_object* v_res_4084_; 
v_sz_boxed_4082_ = lean_unbox_usize(v_sz_4076_);
lean_dec(v_sz_4076_);
v_i_boxed_4083_ = lean_unbox_usize(v_i_4077_);
lean_dec(v_i_4077_);
v_res_4084_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__32_spec__45(v_as_4075_, v_sz_boxed_4082_, v_i_boxed_4083_, v_b_4078_, v___y_4079_, v___y_4080_);
lean_dec(v___y_4080_);
lean_dec_ref(v___y_4079_);
lean_dec_ref(v_as_4075_);
return v_res_4084_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__53(lean_object* v_00_u03b2_4085_, lean_object* v_n_4086_, lean_object* v_k_4087_, lean_object* v_v_4088_){
_start:
{
lean_object* v___x_4089_; 
v___x_4089_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__53___redArg(v_n_4086_, v_k_4087_, v_v_4088_);
return v___x_4089_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__54(lean_object* v_00_u03b2_4090_, size_t v_depth_4091_, lean_object* v_keys_4092_, lean_object* v_vals_4093_, lean_object* v_heq_4094_, lean_object* v_i_4095_, lean_object* v_entries_4096_){
_start:
{
lean_object* v___x_4097_; 
v___x_4097_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__54___redArg(v_depth_4091_, v_keys_4092_, v_vals_4093_, v_i_4095_, v_entries_4096_);
return v___x_4097_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__54___boxed(lean_object* v_00_u03b2_4098_, lean_object* v_depth_4099_, lean_object* v_keys_4100_, lean_object* v_vals_4101_, lean_object* v_heq_4102_, lean_object* v_i_4103_, lean_object* v_entries_4104_){
_start:
{
size_t v_depth_boxed_4105_; lean_object* v_res_4106_; 
v_depth_boxed_4105_ = lean_unbox_usize(v_depth_4099_);
lean_dec(v_depth_4099_);
v_res_4106_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__54(v_00_u03b2_4098_, v_depth_boxed_4105_, v_keys_4100_, v_vals_4101_, v_heq_4102_, v_i_4103_, v_entries_4104_);
lean_dec_ref(v_vals_4101_);
lean_dec_ref(v_keys_4100_);
return v_res_4106_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29_spec__41(lean_object* v_00_u03b2_4107_, lean_object* v_i_4108_, lean_object* v_source_4109_, lean_object* v_target_4110_){
_start:
{
lean_object* v___x_4111_; 
v___x_4111_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29_spec__41___redArg(v_i_4108_, v_source_4109_, v_target_4110_);
return v___x_4111_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33_spec__48(uint8_t v___x_4112_, lean_object* v_as_4113_, size_t v_sz_4114_, size_t v_i_4115_, lean_object* v_b_4116_, lean_object* v___y_4117_, lean_object* v___y_4118_){
_start:
{
lean_object* v___x_4120_; 
v___x_4120_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33_spec__48___redArg(v___x_4112_, v_as_4113_, v_sz_4114_, v_i_4115_, v_b_4116_, v___y_4117_);
return v___x_4120_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33_spec__48___boxed(lean_object* v___x_4121_, lean_object* v_as_4122_, lean_object* v_sz_4123_, lean_object* v_i_4124_, lean_object* v_b_4125_, lean_object* v___y_4126_, lean_object* v___y_4127_, lean_object* v___y_4128_){
_start:
{
uint8_t v___x_43791__boxed_4129_; size_t v_sz_boxed_4130_; size_t v_i_boxed_4131_; lean_object* v_res_4132_; 
v___x_43791__boxed_4129_ = lean_unbox(v___x_4121_);
v_sz_boxed_4130_ = lean_unbox_usize(v_sz_4123_);
lean_dec(v_sz_4123_);
v_i_boxed_4131_ = lean_unbox_usize(v_i_4124_);
lean_dec(v_i_4124_);
v_res_4132_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__33_spec__48(v___x_43791__boxed_4129_, v_as_4122_, v_sz_boxed_4130_, v_i_boxed_4131_, v_b_4125_, v___y_4126_, v___y_4127_);
lean_dec(v___y_4127_);
lean_dec_ref(v___y_4126_);
lean_dec_ref(v_as_4122_);
return v_res_4132_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__43_spec__57(lean_object* v_as_4133_, size_t v_sz_4134_, size_t v_i_4135_, lean_object* v_b_4136_, lean_object* v___y_4137_, lean_object* v___y_4138_){
_start:
{
lean_object* v___x_4140_; 
v___x_4140_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__43_spec__57___redArg(v_as_4133_, v_sz_4134_, v_i_4135_, v_b_4136_, v___y_4137_);
return v___x_4140_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__43_spec__57___boxed(lean_object* v_as_4141_, lean_object* v_sz_4142_, lean_object* v_i_4143_, lean_object* v_b_4144_, lean_object* v___y_4145_, lean_object* v___y_4146_, lean_object* v___y_4147_){
_start:
{
size_t v_sz_boxed_4148_; size_t v_i_boxed_4149_; lean_object* v_res_4150_; 
v_sz_boxed_4148_ = lean_unbox_usize(v_sz_4142_);
lean_dec(v_sz_4142_);
v_i_boxed_4149_ = lean_unbox_usize(v_i_4143_);
lean_dec(v_i_4143_);
v_res_4150_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__13_spec__31_spec__43_spec__57(v_as_4141_, v_sz_boxed_4148_, v_i_boxed_4149_, v_b_4144_, v___y_4145_, v___y_4146_);
lean_dec(v___y_4146_);
lean_dec_ref(v___y_4145_);
lean_dec_ref(v_as_4141_);
return v_res_4150_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__53_spec__65(lean_object* v_00_u03b2_4151_, lean_object* v_x_4152_, lean_object* v_x_4153_, lean_object* v_x_4154_, lean_object* v_x_4155_){
_start:
{
lean_object* v___x_4156_; 
v___x_4156_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00main_spec__17_spec__38_spec__53_spec__65___redArg(v_x_4152_, v_x_4153_, v_x_4154_, v_x_4155_);
return v___x_4156_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29_spec__41_spec__51(lean_object* v_00_u03b2_4157_, lean_object* v_x_4158_, lean_object* v_x_4159_){
_start:
{
lean_object* v___x_4160_; 
v___x_4160_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__23_spec__29_spec__41_spec__51___redArg(v_x_4158_, v_x_4159_);
return v___x_4160_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56(uint8_t v___x_4161_, lean_object* v_as_4162_, size_t v_sz_4163_, size_t v_i_4164_, lean_object* v_b_4165_, lean_object* v___y_4166_, lean_object* v___y_4167_){
_start:
{
lean_object* v___x_4169_; 
v___x_4169_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56___redArg(v___x_4161_, v_as_4162_, v_sz_4163_, v_i_4164_, v_b_4165_, v___y_4166_);
return v___x_4169_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56___boxed(lean_object* v___x_4170_, lean_object* v_as_4171_, lean_object* v_sz_4172_, lean_object* v_i_4173_, lean_object* v_b_4174_, lean_object* v___y_4175_, lean_object* v___y_4176_, lean_object* v___y_4177_){
_start:
{
uint8_t v___x_43832__boxed_4178_; size_t v_sz_boxed_4179_; size_t v_i_boxed_4180_; lean_object* v_res_4181_; 
v___x_43832__boxed_4178_ = lean_unbox(v___x_4170_);
v_sz_boxed_4179_ = lean_unbox_usize(v_sz_4172_);
lean_dec(v_sz_4172_);
v_i_boxed_4180_ = lean_unbox_usize(v_i_4173_);
lean_dec(v_i_4173_);
v_res_4181_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__11_spec__24_spec__32_spec__46_spec__56(v___x_43832__boxed_4178_, v_as_4171_, v_sz_boxed_4179_, v_i_boxed_4180_, v_b_4174_, v___y_4175_, v___y_4176_);
lean_dec(v___y_4176_);
lean_dec_ref(v___y_4175_);
lean_dec_ref(v_as_4171_);
return v_res_4181_;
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
