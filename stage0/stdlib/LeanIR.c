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
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Message_toString(lean_object*, uint8_t);
lean_object* lean_string_push(lean_object*, uint32_t);
lean_object* lean_get_stderr();
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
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
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getTailPos_x3f(lean_object*, uint8_t);
lean_object* l_Lean_Syntax_getPos_x3f(lean_object*, uint8_t);
uint8_t l_Lean_instOrdOLeanLevel_ord(uint8_t, uint8_t);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
lean_object* l_Lean_Compiler_LCNF_resumeCompilation(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_trace_profiler_output;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
extern lean_object* l_Lean_trace_profiler_serve;
uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Compiler_CSimpAttr_0__Lean_Compiler_CSimp_lintComputable_spec__2_spec__3_spec__4_spec__5(lean_object*, lean_object*);
uint8_t l_Lean_PersistentArray_isEmpty___redArg(lean_object*);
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
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_string_memcmp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_String_Slice_pos_x21(lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_String_Slice_toName(lean_object*);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_getOptionDecls();
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* l_Lean_Language_Lean_setOption(lean_object*, lean_object*, lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Compiler_CSimpAttr_0__Lean_Compiler_CSimp_lintComputable_spec__2_spec__3_spec__4(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_ir_export_entries(lean_object*);
lean_object* l_Lean_mkModuleData(lean_object*, uint8_t, lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* lean_get_ir_extra_const_names(lean_object*, uint8_t, uint8_t);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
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
extern lean_object* l_Lean_firstFrontendMacroScope;
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_IO_println___at___00Lean_Environment_displayStats_spec__1(lean_object*);
lean_object* l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___redArg();
extern lean_object* l_Lean_instInhabitedClassState_default;
extern lean_object* l_Lean_Meta_Match_Extension_instInhabitedState;
lean_object* l_Lean_PersistentHashMap_instInhabited___redArg();
lean_object* l_Lean_instInhabitedPersistentEnvExtensionState___redArg(lean_object*);
lean_object* l_Array_instInhabited___redArg();
lean_object* l_Lean_ModuleSetup_load(lean_object*);
lean_object* l_Lean_LeanOptions_toOptions(lean_object*);
extern lean_object* l_Lean_Compiler_compiler_inLeanIR;
lean_object* l_Lean_Option_set___at___00Lean_Environment_realizeConst_spec__0(lean_object*, lean_object*, uint8_t);
extern lean_object* l_Lean_maxHeartbeats;
uint8_t l_Lean_Name_isPrefixOf(lean_object*, lean_object*);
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
lean_object* l_Lean_Core_getAndEmptyMessageLog___redArg(lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
lean_object* l_Lean_Exception_toMessageData(lean_object*);
extern lean_object* l_instInhabitedError;
lean_object* l_instInhabitedEIO___aux__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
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
lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00__private_Lean_Compiler_CSimpAttr_0__Lean_Compiler_CSimp_initFn_00___x40_Lean_Compiler_CSimpAttr_309491121____hygCtx___hyg_2__spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_setDeclPublic(lean_object*, lean_object*);
extern lean_object* l_Lean_Compiler_LCNF_impureSigExt;
extern lean_object* l_Lean_Compiler_CSimp_ext;
extern lean_object* l_Lean_Meta_instanceExtension;
extern lean_object* l_Lean_classExtension;
extern lean_object* l_Lean_Meta_Match_Extension_extension;
lean_object* l_Lean_Environment_getModuleIdx_x3f(lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedImportState_default;
lean_object* l_Lean_importModulesCore(lean_object*, uint8_t, lean_object*, uint8_t, uint8_t, lean_object*);
uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00__private_Lean_Compiler_CSimpAttr_0__Lean_Compiler_CSimp_initFn_00___x40_Lean_Compiler_CSimpAttr_309491121____hygCtx___hyg_2__spec__0_spec__1_spec__3___redArg(lean_object*, lean_object*);
lean_object* l_Lean_finalizeImport(lean_object*, lean_object*, lean_object*, uint32_t, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t);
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
static const lean_string_object l___private_LeanIR_0__setConfigOption___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "invalid trailing argument `"};
static const lean_object* l___private_LeanIR_0__setConfigOption___closed__0 = (const lean_object*)&l___private_LeanIR_0__setConfigOption___closed__0_value;
static const lean_string_object l___private_LeanIR_0__setConfigOption___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 45, .m_capacity = 45, .m_length = 44, .m_data = "`, expected argument of the form `-Dopt=val`"};
static const lean_object* l___private_LeanIR_0__setConfigOption___closed__1 = (const lean_object*)&l___private_LeanIR_0__setConfigOption___closed__1_value;
static const lean_string_object l___private_LeanIR_0__setConfigOption___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "unknown option '"};
static const lean_object* l___private_LeanIR_0__setConfigOption___closed__2 = (const lean_object*)&l___private_LeanIR_0__setConfigOption___closed__2_value;
static const lean_string_object l___private_LeanIR_0__setConfigOption___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l___private_LeanIR_0__setConfigOption___closed__3 = (const lean_object*)&l___private_LeanIR_0__setConfigOption___closed__3_value;
static const lean_string_object l___private_LeanIR_0__setConfigOption___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 48, .m_capacity = 48, .m_length = 47, .m_data = "invalid -D parameter, argument must contain '='"};
static const lean_object* l___private_LeanIR_0__setConfigOption___closed__4 = (const lean_object*)&l___private_LeanIR_0__setConfigOption___closed__4_value;
static const lean_ctor_object l___private_LeanIR_0__setConfigOption___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l___private_LeanIR_0__setConfigOption___closed__4_value)}};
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
static lean_once_cell_t l_panic___at___00main_spec__5___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00main_spec__5___closed__0;
LEAN_EXPORT lean_object* l_panic___at___00main_spec__5(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00main_spec__5___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00main_spec__8(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00main_spec__8___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_main___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_modify___at___00Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00main_spec__4_spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00main_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_main___lam__1(lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, uint8_t);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__14(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_eprint___at___00IO_eprintln___at___00main_spec__6_spec__8(lean_object*);
LEAN_EXPORT lean_object* l_IO_eprint___at___00IO_eprintln___at___00main_spec__6_spec__8___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_eprintln___at___00main_spec__6(lean_object*);
LEAN_EXPORT lean_object* l_IO_eprintln___at___00main_spec__6___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__3_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__3_spec__3___closed__0 = (const lean_object*)&l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__3_spec__3___closed__0_value;
static const lean_ctor_object l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__3_spec__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__3_spec__3___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__3_spec__3___closed__1 = (const lean_object*)&l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__3_spec__3___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__3_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00main_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__16(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_forIn_x27_loop___at___00main_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "--stat"};
static const lean_object* l_List_forIn_x27_loop___at___00main_spec__1___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00main_spec__1___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__18(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__18___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__17___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__17(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__17___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__15___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "_boxed"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__15___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__15___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__15(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__7_spec__10_spec__13_spec__26___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__7_spec__10_spec__13_spec__26___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__7_spec__10_spec__13_spec__26___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__7_spec__10_spec__13_spec__26(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__7_spec__10_spec__13_spec__26___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__7_spec__10_spec__13(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__7_spec__10_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__7_spec__10(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__7_spec__10_spec__12(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__7_spec__10_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__7_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__7_spec__11_spec__15___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__7_spec__11_spec__15___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__7_spec__11_spec__15___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__7_spec__11_spec__15(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__7_spec__11_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__7_spec__11(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__7_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00main_spec__7(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00main_spec__7___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00main_spec__13_spec__29(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00main_spec__13_spec__29___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logError___at___00main_spec__13(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logError___at___00main_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__20___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__20___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__20_spec__30___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__20_spec__30___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__20___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__20___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get_x3f___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__14(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get_x3f___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__14___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__16_spec__20___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__16_spec__20___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__16___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__16___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__17_spec__22___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__17_spec__22___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__17_spec__24___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__17_spec__23_spec__34_spec__43___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__17_spec__23_spec__34___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__17_spec__23___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__17___redArg(lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18_spec__27_spec__41___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18_spec__27_spec__41___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18_spec__27_spec__41___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18_spec__27_spec__41___redArg(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18_spec__27_spec__41___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18_spec__27(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18_spec__27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18_spec__26_spec__39_spec__48___redArg(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18_spec__26_spec__39_spec__48___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18_spec__26_spec__39(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18_spec__26_spec__39___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18_spec__26(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18_spec__26_spec__38(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18_spec__26_spec__38___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18_spec__26___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__21(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__21___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__22(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__22___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__19___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__19___lam__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__19___lam__0___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__19___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__19___lam__0___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__19___lam__0___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__19___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "unsolvedGoals"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__19___lam__0___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__19___lam__0___closed__2_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__19___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "synthPlaceholder"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__19___lam__0___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__19___lam__0___closed__3_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__19___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__19___lam__0___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__19___lam__0___closed__4_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__19___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "inductionWithNoAlts"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__19___lam__0___closed__5 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__19___lam__0___closed__5_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__19___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "_namedError"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__19___lam__0___closed__6 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__19___lam__0___closed__6_value;
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__19___lam__0(lean_object*, uint8_t, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__19___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__19___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static double l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__19___closed__0;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__19___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__19___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__19___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__19(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__19___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__15___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__15___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__15___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__15___redArg___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__15___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__15___redArg___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addTraceAsMessages___at___00main_spec__9___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addTraceAsMessages___at___00main_spec__9___closed__0;
static lean_once_cell_t l_Lean_addTraceAsMessages___at___00main_spec__9___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addTraceAsMessages___at___00main_spec__9___closed__1;
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___at___00main_spec__9(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___at___00main_spec__9___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__10(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__11_spec__25_spec__37_spec__50___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__11_spec__25_spec__37_spec__50___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__11_spec__25_spec__37(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__11_spec__25_spec__37___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__11_spec__25(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__11_spec__25_spec__36(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__11_spec__25_spec__36___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__11_spec__25___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__11_spec__26_spec__39___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__11_spec__26_spec__39___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__11_spec__26(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__11_spec__26___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00main_spec__11(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00main_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__12(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
static lean_once_cell_t l_main___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_main___closed__27;
static const lean_array_object l_main___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_main___closed__28 = (const lean_object*)&l_main___closed__28_value;
static lean_once_cell_t l_main___closed__29_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_main___closed__29;
static lean_once_cell_t l_main___closed__30_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_main___closed__30;
static lean_once_cell_t l_main___closed__31_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_main___closed__31;
static const lean_string_object l_main___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "module '"};
static const lean_object* l_main___closed__32 = (const lean_object*)&l_main___closed__32_value;
static const lean_string_object l_main___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "' not found"};
static const lean_object* l_main___closed__33 = (const lean_object*)&l_main___closed__33_value;
static const lean_array_object l_main___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_main___closed__34 = (const lean_object*)&l_main___closed__34_value;
static lean_once_cell_t l_main___closed__35_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t l_main___closed__35;
LEAN_EXPORT lean_object* l_main___boxed__const__1;
LEAN_EXPORT lean_object* l_main___boxed__const__2;
LEAN_EXPORT lean_object* _lean_main(lean_object*);
LEAN_EXPORT lean_object* l_main___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__15(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__15___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__16(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__17(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__20(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__20___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__16_spec__20(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__16_spec__20___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__17_spec__22(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__17_spec__22___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__17_spec__23(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__17_spec__24(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__20_spec__30(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__20_spec__30___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__11_spec__26_spec__39(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__11_spec__26_spec__39___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__17_spec__23_spec__34(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18_spec__27_spec__41(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18_spec__27_spec__41___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__11_spec__25_spec__37_spec__50(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__11_spec__25_spec__37_spec__50___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__17_spec__23_spec__34_spec__43(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18_spec__26_spec__39_spec__48(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18_spec__26_spec__39_spec__48___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
if (lean_obj_tag(v___x_198_) == 0)
{
lean_object* v___x_199_; lean_object* v___x_200_; lean_object* v___x_201_; lean_object* v___x_202_; lean_object* v___x_203_; lean_object* v___x_204_; 
lean_dec_ref(v_opts_195_);
v___x_199_ = ((lean_object*)(l___private_LeanIR_0__setConfigOption___closed__0));
v___x_200_ = lean_string_append(v___x_199_, v_arg_196_);
lean_dec_ref(v_arg_196_);
v___x_201_ = ((lean_object*)(l___private_LeanIR_0__setConfigOption___closed__1));
v___x_202_ = lean_string_append(v___x_200_, v___x_201_);
v___x_203_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_203_, 0, v___x_202_);
v___x_204_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_204_, 0, v___x_203_);
return v___x_204_;
}
else
{
lean_object* v_val_205_; lean_object* v___x_207_; uint8_t v_isShared_208_; uint8_t v_isSharedCheck_269_; 
lean_dec_ref(v_arg_196_);
v_val_205_ = lean_ctor_get(v___x_198_, 0);
v_isSharedCheck_269_ = !lean_is_exclusive(v___x_198_);
if (v_isSharedCheck_269_ == 0)
{
v___x_207_ = v___x_198_;
v_isShared_208_ = v_isSharedCheck_269_;
goto v_resetjp_206_;
}
else
{
lean_inc(v_val_205_);
lean_dec(v___x_198_);
v___x_207_ = lean_box(0);
v_isShared_208_ = v_isSharedCheck_269_;
goto v_resetjp_206_;
}
v_resetjp_206_:
{
lean_object* v___y_210_; lean_object* v_searcher_262_; lean_object* v___x_263_; lean_object* v___x_264_; 
v_searcher_262_ = lean_unsigned_to_nat(0u);
v___x_263_ = lean_box(0);
v___x_264_ = l_WellFounded_opaqueFix_u2083___at___00__private_LeanIR_0__setConfigOption_spec__1___redArg(v_val_205_, v_searcher_262_, v___x_263_);
if (lean_obj_tag(v___x_264_) == 0)
{
lean_object* v_startInclusive_265_; lean_object* v_endExclusive_266_; lean_object* v___x_267_; 
v_startInclusive_265_ = lean_ctor_get(v_val_205_, 1);
v_endExclusive_266_ = lean_ctor_get(v_val_205_, 2);
v___x_267_ = lean_nat_sub(v_endExclusive_266_, v_startInclusive_265_);
v___y_210_ = v___x_267_;
goto v___jp_209_;
}
else
{
lean_object* v_val_268_; 
v_val_268_ = lean_ctor_get(v___x_264_, 0);
lean_inc(v_val_268_);
lean_dec_ref_known(v___x_264_, 1);
v___y_210_ = v_val_268_;
goto v___jp_209_;
}
v___jp_209_:
{
lean_object* v_str_211_; lean_object* v_startInclusive_212_; lean_object* v_endExclusive_213_; lean_object* v___x_215_; uint8_t v_isShared_216_; uint8_t v_isSharedCheck_261_; 
v_str_211_ = lean_ctor_get(v_val_205_, 0);
v_startInclusive_212_ = lean_ctor_get(v_val_205_, 1);
v_endExclusive_213_ = lean_ctor_get(v_val_205_, 2);
v_isSharedCheck_261_ = !lean_is_exclusive(v_val_205_);
if (v_isSharedCheck_261_ == 0)
{
v___x_215_ = v_val_205_;
v_isShared_216_ = v_isSharedCheck_261_;
goto v_resetjp_214_;
}
else
{
lean_inc(v_endExclusive_213_);
lean_inc(v_startInclusive_212_);
lean_inc(v_str_211_);
lean_dec(v_val_205_);
v___x_215_ = lean_box(0);
v_isShared_216_ = v_isSharedCheck_261_;
goto v_resetjp_214_;
}
v_resetjp_214_:
{
lean_object* v___x_217_; uint8_t v_decide_218_; 
v___x_217_ = lean_nat_sub(v_endExclusive_213_, v_startInclusive_212_);
v_decide_218_ = lean_nat_dec_eq(v___y_210_, v___x_217_);
lean_dec(v___x_217_);
if (v_decide_218_ == 0)
{
lean_object* v___x_219_; lean_object* v___x_221_; 
v___x_219_ = lean_nat_add(v_startInclusive_212_, v___y_210_);
lean_dec(v___y_210_);
lean_inc(v___x_219_);
lean_inc(v_startInclusive_212_);
lean_inc_ref(v_str_211_);
if (v_isShared_216_ == 0)
{
lean_ctor_set(v___x_215_, 2, v___x_219_);
v___x_221_ = v___x_215_;
goto v_reusejp_220_;
}
else
{
lean_object* v_reuseFailAlloc_256_; 
v_reuseFailAlloc_256_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_256_, 0, v_str_211_);
lean_ctor_set(v_reuseFailAlloc_256_, 1, v_startInclusive_212_);
lean_ctor_set(v_reuseFailAlloc_256_, 2, v___x_219_);
v___x_221_ = v_reuseFailAlloc_256_;
goto v_reusejp_220_;
}
v_reusejp_220_:
{
lean_object* v_name_222_; lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v___x_225_; lean_object* v_val_226_; lean_object* v___x_227_; 
v_name_222_ = l_String_Slice_toName(v___x_221_);
lean_dec_ref(v___x_221_);
v___x_223_ = lean_string_utf8_next_fast(v_str_211_, v___x_219_);
lean_dec(v___x_219_);
v___x_224_ = lean_nat_sub(v___x_223_, v_startInclusive_212_);
v___x_225_ = lean_nat_add(v_startInclusive_212_, v___x_224_);
lean_dec(v___x_224_);
lean_dec(v_startInclusive_212_);
v_val_226_ = lean_string_utf8_extract_fast(v_str_211_, v___x_225_, v_endExclusive_213_);
lean_dec(v_endExclusive_213_);
lean_dec(v___x_225_);
lean_dec_ref(v_str_211_);
v___x_227_ = l_Lean_getOptionDecls();
if (lean_obj_tag(v___x_227_) == 0)
{
lean_object* v_a_228_; lean_object* v___x_230_; uint8_t v_isShared_231_; uint8_t v_isSharedCheck_247_; 
v_a_228_ = lean_ctor_get(v___x_227_, 0);
v_isSharedCheck_247_ = !lean_is_exclusive(v___x_227_);
if (v_isSharedCheck_247_ == 0)
{
v___x_230_ = v___x_227_;
v_isShared_231_ = v_isSharedCheck_247_;
goto v_resetjp_229_;
}
else
{
lean_inc(v_a_228_);
lean_dec(v___x_227_);
v___x_230_ = lean_box(0);
v_isShared_231_ = v_isSharedCheck_247_;
goto v_resetjp_229_;
}
v_resetjp_229_:
{
lean_object* v___x_232_; 
v___x_232_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_a_228_, v_name_222_);
lean_dec(v_a_228_);
if (lean_obj_tag(v___x_232_) == 0)
{
lean_object* v___x_233_; uint8_t v___x_234_; lean_object* v___x_235_; lean_object* v___x_236_; lean_object* v___x_237_; lean_object* v___x_238_; lean_object* v___x_240_; 
lean_dec_ref(v_val_226_);
lean_dec_ref(v_opts_195_);
v___x_233_ = ((lean_object*)(l___private_LeanIR_0__setConfigOption___closed__2));
v___x_234_ = 1;
v___x_235_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_222_, v___x_234_);
v___x_236_ = lean_string_append(v___x_233_, v___x_235_);
lean_dec_ref(v___x_235_);
v___x_237_ = ((lean_object*)(l___private_LeanIR_0__setConfigOption___closed__3));
v___x_238_ = lean_string_append(v___x_236_, v___x_237_);
if (v_isShared_208_ == 0)
{
lean_ctor_set_tag(v___x_207_, 18);
lean_ctor_set(v___x_207_, 0, v___x_238_);
v___x_240_ = v___x_207_;
goto v_reusejp_239_;
}
else
{
lean_object* v_reuseFailAlloc_244_; 
v_reuseFailAlloc_244_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_244_, 0, v___x_238_);
v___x_240_ = v_reuseFailAlloc_244_;
goto v_reusejp_239_;
}
v_reusejp_239_:
{
lean_object* v___x_242_; 
if (v_isShared_231_ == 0)
{
lean_ctor_set_tag(v___x_230_, 1);
lean_ctor_set(v___x_230_, 0, v___x_240_);
v___x_242_ = v___x_230_;
goto v_reusejp_241_;
}
else
{
lean_object* v_reuseFailAlloc_243_; 
v_reuseFailAlloc_243_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_243_, 0, v___x_240_);
v___x_242_ = v_reuseFailAlloc_243_;
goto v_reusejp_241_;
}
v_reusejp_241_:
{
return v___x_242_;
}
}
}
else
{
lean_object* v_val_245_; lean_object* v___x_246_; 
lean_del_object(v___x_230_);
lean_del_object(v___x_207_);
v_val_245_ = lean_ctor_get(v___x_232_, 0);
lean_inc(v_val_245_);
lean_dec_ref_known(v___x_232_, 1);
v___x_246_ = l_Lean_Language_Lean_setOption(v_opts_195_, v_val_245_, v_name_222_, v_val_226_);
return v___x_246_;
}
}
}
else
{
lean_object* v_a_248_; lean_object* v___x_250_; uint8_t v_isShared_251_; uint8_t v_isSharedCheck_255_; 
lean_dec_ref(v_val_226_);
lean_dec(v_name_222_);
lean_del_object(v___x_207_);
lean_dec_ref(v_opts_195_);
v_a_248_ = lean_ctor_get(v___x_227_, 0);
v_isSharedCheck_255_ = !lean_is_exclusive(v___x_227_);
if (v_isSharedCheck_255_ == 0)
{
v___x_250_ = v___x_227_;
v_isShared_251_ = v_isSharedCheck_255_;
goto v_resetjp_249_;
}
else
{
lean_inc(v_a_248_);
lean_dec(v___x_227_);
v___x_250_ = lean_box(0);
v_isShared_251_ = v_isSharedCheck_255_;
goto v_resetjp_249_;
}
v_resetjp_249_:
{
lean_object* v___x_253_; 
if (v_isShared_251_ == 0)
{
v___x_253_ = v___x_250_;
goto v_reusejp_252_;
}
else
{
lean_object* v_reuseFailAlloc_254_; 
v_reuseFailAlloc_254_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_254_, 0, v_a_248_);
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
else
{
lean_object* v___x_257_; lean_object* v___x_259_; 
lean_del_object(v___x_215_);
lean_dec(v_endExclusive_213_);
lean_dec(v_startInclusive_212_);
lean_dec_ref(v_str_211_);
lean_dec(v___y_210_);
lean_dec_ref(v_opts_195_);
v___x_257_ = ((lean_object*)(l___private_LeanIR_0__setConfigOption___closed__5));
if (v_isShared_208_ == 0)
{
lean_ctor_set(v___x_207_, 0, v___x_257_);
v___x_259_ = v___x_207_;
goto v_reusejp_258_;
}
else
{
lean_object* v_reuseFailAlloc_260_; 
v_reuseFailAlloc_260_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_260_, 0, v___x_257_);
v___x_259_ = v_reuseFailAlloc_260_;
goto v_reusejp_258_;
}
v_reusejp_258_:
{
return v___x_259_;
}
}
}
}
}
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
uint8_t v___x_35300__boxed_343_; lean_object* v_res_344_; 
v___x_35300__boxed_343_ = lean_unbox(v___x_338_);
v_res_344_ = l_main___elam__0___redArg(v___x_337_, v___x_35300__boxed_343_, v_inst_339_, v_ext_340_, v_env_341_);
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
uint8_t v___x_35380__boxed_364_; lean_object* v_res_365_; 
v___x_35380__boxed_364_ = lean_unbox(v___x_356_);
v_res_365_ = l_main___elam__0(v___x_355_, v___x_35380__boxed_364_, v_00_u03b1_357_, v_00_u03b2_358_, v_00_u03c3_359_, v_inst_360_, v_ext_361_, v_env_362_);
return v_res_365_;
}
}
static lean_object* _init_l_panic___at___00main_spec__5___closed__0(void){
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
LEAN_EXPORT lean_object* l_panic___at___00main_spec__5(lean_object* v_msg_368_){
_start:
{
lean_object* v___x_370_; lean_object* v___x_20204__overap_371_; lean_object* v___x_372_; 
v___x_370_ = lean_obj_once(&l_panic___at___00main_spec__5___closed__0, &l_panic___at___00main_spec__5___closed__0_once, _init_l_panic___at___00main_spec__5___closed__0);
v___x_20204__overap_371_ = lean_panic_fn_borrowed(v___x_370_, v_msg_368_);
v___x_372_ = lean_apply_1(v___x_20204__overap_371_, lean_box(0));
return v___x_372_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00main_spec__5___boxed(lean_object* v_msg_373_, lean_object* v___y_374_){
_start:
{
lean_object* v_res_375_; 
v_res_375_ = l_panic___at___00main_spec__5(v_msg_373_);
return v_res_375_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00main_spec__8(lean_object* v_opts_376_, lean_object* v_opt_377_){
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
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00main_spec__8___boxed(lean_object* v_opts_384_, lean_object* v_opt_385_){
_start:
{
lean_object* v_res_386_; 
v_res_386_ = l_Lean_Option_get___at___00main_spec__8(v_opts_384_, v_opt_385_);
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
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_modify___at___00Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00main_spec__4_spec__5(lean_object* v_a_398_, lean_object* v_x_399_){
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
v___x_407_ = l_Std_DHashMap_Internal_AssocList_Const_modify___at___00Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00main_spec__4_spec__5(v_a_398_, v_tail_402_);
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
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00main_spec__4(lean_object* v_m_436_, lean_object* v_a_437_){
_start:
{
lean_object* v_size_438_; lean_object* v_buckets_439_; lean_object* v___x_440_; uint64_t v___y_442_; 
v_size_438_ = lean_ctor_get(v_m_436_, 0);
v_buckets_439_ = lean_ctor_get(v_m_436_, 1);
v___x_440_ = lean_array_get_size(v_buckets_439_);
if (lean_obj_tag(v_a_437_) == 0)
{
uint64_t v___x_469_; 
v___x_469_ = 1723ULL;
v___y_442_ = v___x_469_;
goto v___jp_441_;
}
else
{
uint64_t v_hash_470_; 
v_hash_470_ = lean_ctor_get_uint64(v_a_437_, sizeof(void*)*2);
v___y_442_ = v_hash_470_;
goto v___jp_441_;
}
v___jp_441_:
{
uint64_t v___x_443_; uint64_t v___x_444_; uint64_t v_fold_445_; uint64_t v___x_446_; uint64_t v___x_447_; uint64_t v___x_448_; size_t v___x_449_; size_t v___x_450_; size_t v___x_451_; size_t v___x_452_; size_t v___x_453_; lean_object* v_bucket_454_; uint8_t v___x_455_; 
v___x_443_ = 32ULL;
v___x_444_ = lean_uint64_shift_right(v___y_442_, v___x_443_);
v_fold_445_ = lean_uint64_xor(v___y_442_, v___x_444_);
v___x_446_ = 16ULL;
v___x_447_ = lean_uint64_shift_right(v_fold_445_, v___x_446_);
v___x_448_ = lean_uint64_xor(v_fold_445_, v___x_447_);
v___x_449_ = lean_uint64_to_usize(v___x_448_);
v___x_450_ = lean_usize_of_nat(v___x_440_);
v___x_451_ = ((size_t)1ULL);
v___x_452_ = lean_usize_sub(v___x_450_, v___x_451_);
v___x_453_ = lean_usize_land(v___x_449_, v___x_452_);
v_bucket_454_ = lean_array_uget_borrowed(v_buckets_439_, v___x_453_);
v___x_455_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00__private_Lean_Compiler_CSimpAttr_0__Lean_Compiler_CSimp_initFn_00___x40_Lean_Compiler_CSimpAttr_309491121____hygCtx___hyg_2__spec__0_spec__1_spec__3___redArg(v_a_437_, v_bucket_454_);
if (v___x_455_ == 0)
{
lean_dec(v_a_437_);
return v_m_436_;
}
else
{
lean_object* v___x_457_; uint8_t v_isShared_458_; uint8_t v_isSharedCheck_466_; 
lean_inc(v_bucket_454_);
lean_inc_ref(v_buckets_439_);
lean_inc(v_size_438_);
v_isSharedCheck_466_ = !lean_is_exclusive(v_m_436_);
if (v_isSharedCheck_466_ == 0)
{
lean_object* v_unused_467_; lean_object* v_unused_468_; 
v_unused_467_ = lean_ctor_get(v_m_436_, 1);
lean_dec(v_unused_467_);
v_unused_468_ = lean_ctor_get(v_m_436_, 0);
lean_dec(v_unused_468_);
v___x_457_ = v_m_436_;
v_isShared_458_ = v_isSharedCheck_466_;
goto v_resetjp_456_;
}
else
{
lean_dec(v_m_436_);
v___x_457_ = lean_box(0);
v_isShared_458_ = v_isSharedCheck_466_;
goto v_resetjp_456_;
}
v_resetjp_456_:
{
lean_object* v___x_459_; lean_object* v_buckets_460_; lean_object* v_bucket_461_; lean_object* v___x_462_; lean_object* v___x_464_; 
v___x_459_ = lean_box(0);
v_buckets_460_ = lean_array_uset(v_buckets_439_, v___x_453_, v___x_459_);
v_bucket_461_ = l_Std_DHashMap_Internal_AssocList_Const_modify___at___00Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00main_spec__4_spec__5(v_a_437_, v_bucket_454_);
v___x_462_ = lean_array_uset(v_buckets_460_, v___x_453_, v_bucket_461_);
if (v_isShared_458_ == 0)
{
lean_ctor_set(v___x_457_, 1, v___x_462_);
v___x_464_ = v___x_457_;
goto v_reusejp_463_;
}
else
{
lean_object* v_reuseFailAlloc_465_; 
v_reuseFailAlloc_465_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_465_, 0, v_size_438_);
lean_ctor_set(v_reuseFailAlloc_465_, 1, v___x_462_);
v___x_464_ = v_reuseFailAlloc_465_;
goto v_reusejp_463_;
}
v_reusejp_463_:
{
return v___x_464_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_main___lam__1(lean_object* v___x_471_, lean_object* v___x_472_, uint8_t v___x_473_, lean_object* v_importArts_474_, uint8_t v___y_475_, uint8_t v___x_476_, lean_object* v_name_477_, lean_object* v___x_478_, uint8_t v___x_479_){
_start:
{
lean_object* v___x_481_; lean_object* v___x_482_; 
v___x_481_ = lean_st_mk_ref(v___x_471_);
v___x_482_ = l_Lean_importModulesCore(v___x_472_, v___x_473_, v_importArts_474_, v___y_475_, v___x_476_, v___x_481_);
if (lean_obj_tag(v___x_482_) == 0)
{
lean_object* v___x_483_; lean_object* v_moduleNameMap_484_; lean_object* v_moduleNames_485_; lean_object* v___x_487_; uint8_t v_isShared_488_; uint8_t v_isSharedCheck_495_; 
lean_dec_ref_known(v___x_482_, 1);
v___x_483_ = lean_st_ref_get(v___x_481_);
lean_dec(v___x_481_);
v_moduleNameMap_484_ = lean_ctor_get(v___x_483_, 0);
v_moduleNames_485_ = lean_ctor_get(v___x_483_, 1);
v_isSharedCheck_495_ = !lean_is_exclusive(v___x_483_);
if (v_isSharedCheck_495_ == 0)
{
v___x_487_ = v___x_483_;
v_isShared_488_ = v_isSharedCheck_495_;
goto v_resetjp_486_;
}
else
{
lean_inc(v_moduleNames_485_);
lean_inc(v_moduleNameMap_484_);
lean_dec(v___x_483_);
v___x_487_ = lean_box(0);
v_isShared_488_ = v_isSharedCheck_495_;
goto v_resetjp_486_;
}
v_resetjp_486_:
{
lean_object* v___x_489_; lean_object* v___x_491_; 
v___x_489_ = l_Std_DHashMap_Internal_Raw_u2080_Const_modify___at___00main_spec__4(v_moduleNameMap_484_, v_name_477_);
if (v_isShared_488_ == 0)
{
lean_ctor_set(v___x_487_, 0, v___x_489_);
v___x_491_ = v___x_487_;
goto v_reusejp_490_;
}
else
{
lean_object* v_reuseFailAlloc_494_; 
v_reuseFailAlloc_494_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_494_, 0, v___x_489_);
lean_ctor_set(v_reuseFailAlloc_494_, 1, v_moduleNames_485_);
v___x_491_ = v_reuseFailAlloc_494_;
goto v_reusejp_490_;
}
v_reusejp_490_:
{
uint32_t v___x_492_; lean_object* v___x_493_; 
v___x_492_ = 0;
v___x_493_ = l_Lean_finalizeImport(v___x_491_, v___x_472_, v___x_478_, v___x_492_, v___x_476_, v___x_479_, v___x_473_, v___x_476_, v___x_476_);
return v___x_493_;
}
}
}
else
{
lean_object* v_a_496_; lean_object* v___x_498_; uint8_t v_isShared_499_; uint8_t v_isSharedCheck_503_; 
lean_dec(v___x_481_);
lean_dec_ref(v___x_478_);
lean_dec(v_name_477_);
lean_dec_ref(v___x_472_);
v_a_496_ = lean_ctor_get(v___x_482_, 0);
v_isSharedCheck_503_ = !lean_is_exclusive(v___x_482_);
if (v_isSharedCheck_503_ == 0)
{
v___x_498_ = v___x_482_;
v_isShared_499_ = v_isSharedCheck_503_;
goto v_resetjp_497_;
}
else
{
lean_inc(v_a_496_);
lean_dec(v___x_482_);
v___x_498_ = lean_box(0);
v_isShared_499_ = v_isSharedCheck_503_;
goto v_resetjp_497_;
}
v_resetjp_497_:
{
lean_object* v___x_501_; 
if (v_isShared_499_ == 0)
{
v___x_501_ = v___x_498_;
goto v_reusejp_500_;
}
else
{
lean_object* v_reuseFailAlloc_502_; 
v_reuseFailAlloc_502_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_502_, 0, v_a_496_);
v___x_501_ = v_reuseFailAlloc_502_;
goto v_reusejp_500_;
}
v_reusejp_500_:
{
return v___x_501_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_main___lam__1___boxed(lean_object* v___x_504_, lean_object* v___x_505_, lean_object* v___x_506_, lean_object* v_importArts_507_, lean_object* v___y_508_, lean_object* v___x_509_, lean_object* v_name_510_, lean_object* v___x_511_, lean_object* v___x_512_, lean_object* v___y_513_){
_start:
{
uint8_t v___x_35548__boxed_514_; uint8_t v___y_35549__boxed_515_; uint8_t v___x_35550__boxed_516_; uint8_t v___x_35552__boxed_517_; lean_object* v_res_518_; 
v___x_35548__boxed_514_ = lean_unbox(v___x_506_);
v___y_35549__boxed_515_ = lean_unbox(v___y_508_);
v___x_35550__boxed_516_ = lean_unbox(v___x_509_);
v___x_35552__boxed_517_ = lean_unbox(v___x_512_);
v_res_518_ = l_main___lam__1(v___x_504_, v___x_505_, v___x_35548__boxed_514_, v_importArts_507_, v___y_35549__boxed_515_, v___x_35550__boxed_516_, v_name_510_, v___x_511_, v___x_35552__boxed_517_);
return v_res_518_;
}
}
LEAN_EXPORT lean_object* l_main___lam__2(lean_object* v___x_522_, lean_object* v___x_523_, uint16_t v___x_524_, lean_object* v_name_525_, lean_object* v_a_526_, uint8_t v___x_527_, lean_object* v___x_528_, lean_object* v_head_529_, lean_object* v___x_530_, lean_object* v___x_531_, lean_object* v___x_532_, lean_object* v___x_533_, lean_object* v___x_534_, lean_object* v___x_535_, lean_object* v___x_536_, lean_object* v___x_537_, uint8_t v___x_538_, uint8_t v___x_539_, uint8_t v___x_540_){
_start:
{
lean_object* v_a_543_; lean_object* v___x_546_; lean_object* v___x_547_; lean_object* v_fileName_549_; lean_object* v_fileMap_550_; lean_object* v_currNamespace_551_; lean_object* v_openDecls_552_; lean_object* v_initHeartbeats_553_; lean_object* v_maxHeartbeats_554_; lean_object* v_quotContext_555_; lean_object* v_currMacroScope_556_; lean_object* v_cancelTk_x3f_557_; lean_object* v_inheritedTraceOptions_558_; lean_object* v_currRecDepth_559_; lean_object* v_ref_560_; uint8_t v_suppressElabErrors_561_; uint8_t v_checkDeprecated_562_; uint8_t v_isRecordingDeps_563_; lean_object* v___x_595_; lean_object* v___x_596_; lean_object* v___x_597_; uint8_t v___y_599_; lean_object* v_env_620_; uint8_t v___x_621_; uint16_t v___x_622_; uint16_t v___x_623_; uint16_t v___x_624_; uint8_t v___x_625_; 
v___x_546_ = lean_io_get_num_heartbeats();
v___x_547_ = lean_st_mk_ref(v___x_522_);
v___x_595_ = l_Lean_inheritedTraceOptions;
v___x_596_ = lean_st_ref_get(v___x_595_);
v___x_597_ = lean_st_ref_get(v___x_547_);
v_env_620_ = lean_ctor_get(v___x_597_, 0);
lean_inc_ref(v_env_620_);
lean_dec(v___x_597_);
v___x_621_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_620_);
lean_dec_ref(v_env_620_);
v___x_622_ = 512;
v___x_623_ = lean_uint16_land(v___x_524_, v___x_622_);
v___x_624_ = 0;
v___x_625_ = lean_uint16_dec_eq(v___x_623_, v___x_624_);
if (v___x_625_ == 0)
{
if (v___x_621_ == 0)
{
v___y_599_ = v___x_527_;
goto v___jp_598_;
}
else
{
lean_dec_ref(v___x_528_);
lean_inc(v___x_531_);
v_fileName_549_ = v_head_529_;
v_fileMap_550_ = v___x_530_;
v_currNamespace_551_ = v___x_531_;
v_openDecls_552_ = v___x_532_;
v_initHeartbeats_553_ = v___x_546_;
v_maxHeartbeats_554_ = v___x_533_;
v_quotContext_555_ = v___x_531_;
v_currMacroScope_556_ = v___x_534_;
v_cancelTk_x3f_557_ = v___x_535_;
v_inheritedTraceOptions_558_ = v___x_596_;
v_currRecDepth_559_ = v___x_536_;
v_ref_560_ = v___x_537_;
v_suppressElabErrors_561_ = v___x_538_;
v_checkDeprecated_562_ = v___x_539_;
v_isRecordingDeps_563_ = v___x_538_;
goto v___jp_548_;
}
}
else
{
if (v___x_621_ == 0)
{
lean_dec_ref(v___x_528_);
lean_inc(v___x_531_);
v_fileName_549_ = v_head_529_;
v_fileMap_550_ = v___x_530_;
v_currNamespace_551_ = v___x_531_;
v_openDecls_552_ = v___x_532_;
v_initHeartbeats_553_ = v___x_546_;
v_maxHeartbeats_554_ = v___x_533_;
v_quotContext_555_ = v___x_531_;
v_currMacroScope_556_ = v___x_534_;
v_cancelTk_x3f_557_ = v___x_535_;
v_inheritedTraceOptions_558_ = v___x_596_;
v_currRecDepth_559_ = v___x_536_;
v_ref_560_ = v___x_537_;
v_suppressElabErrors_561_ = v___x_538_;
v_checkDeprecated_562_ = v___x_539_;
v_isRecordingDeps_563_ = v___x_538_;
goto v___jp_548_;
}
else
{
v___y_599_ = v___x_540_;
goto v___jp_598_;
}
}
v___jp_542_:
{
lean_object* v___x_544_; lean_object* v___x_545_; 
v___x_544_ = lean_mk_io_user_error(v_a_543_);
v___x_545_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_545_, 0, v___x_544_);
return v___x_545_;
}
v___jp_548_:
{
lean_object* v___x_564_; lean_object* v___x_565_; lean_object* v___x_566_; lean_object* v___x_567_; lean_object* v___x_568_; 
v___x_564_ = l_Lean_maxRecDepth;
v___x_565_ = l_Lean_Option_get___at___00main_spec__8(v___x_523_, v___x_564_);
v___x_566_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_566_, 0, v_fileName_549_);
lean_ctor_set(v___x_566_, 1, v_fileMap_550_);
lean_ctor_set(v___x_566_, 2, v___x_523_);
lean_ctor_set(v___x_566_, 3, v___x_565_);
lean_ctor_set(v___x_566_, 4, v_currNamespace_551_);
lean_ctor_set(v___x_566_, 5, v_openDecls_552_);
lean_ctor_set(v___x_566_, 6, v_initHeartbeats_553_);
lean_ctor_set(v___x_566_, 7, v_maxHeartbeats_554_);
lean_ctor_set(v___x_566_, 8, v_quotContext_555_);
lean_ctor_set(v___x_566_, 9, v_currMacroScope_556_);
lean_ctor_set(v___x_566_, 10, v_cancelTk_x3f_557_);
lean_ctor_set(v___x_566_, 11, v_inheritedTraceOptions_558_);
v___x_567_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_567_, 0, v___x_566_);
lean_ctor_set(v___x_567_, 1, v_currRecDepth_559_);
lean_ctor_set(v___x_567_, 2, v_ref_560_);
lean_ctor_set_uint16(v___x_567_, sizeof(void*)*3, v___x_524_);
lean_ctor_set_uint8(v___x_567_, sizeof(void*)*3 + 2, v_suppressElabErrors_561_);
lean_ctor_set_uint8(v___x_567_, sizeof(void*)*3 + 3, v_checkDeprecated_562_);
lean_ctor_set_uint8(v___x_567_, sizeof(void*)*3 + 4, v_isRecordingDeps_563_);
v___x_568_ = l_Lean_Compiler_LCNF_emitC(v_name_525_, v___x_567_, v___x_547_);
lean_dec_ref_known(v___x_567_, 3);
if (lean_obj_tag(v___x_568_) == 0)
{
lean_object* v_a_569_; lean_object* v___x_570_; lean_object* v___x_571_; lean_object* v___x_572_; 
v_a_569_ = lean_ctor_get(v___x_568_, 0);
lean_inc(v_a_569_);
lean_dec_ref_known(v___x_568_, 1);
v___x_570_ = lean_st_ref_get(v___x_547_);
lean_dec(v___x_547_);
lean_dec(v___x_570_);
v___x_571_ = lean_string_to_utf8(v_a_569_);
v___x_572_ = lean_io_prim_handle_write(v_a_526_, v___x_571_);
lean_dec_ref(v___x_571_);
return v___x_572_;
}
else
{
lean_object* v_a_573_; lean_object* v___x_575_; uint8_t v_isShared_576_; uint8_t v_isSharedCheck_594_; 
lean_dec(v___x_547_);
v_a_573_ = lean_ctor_get(v___x_568_, 0);
v_isSharedCheck_594_ = !lean_is_exclusive(v___x_568_);
if (v_isSharedCheck_594_ == 0)
{
v___x_575_ = v___x_568_;
v_isShared_576_ = v_isSharedCheck_594_;
goto v_resetjp_574_;
}
else
{
lean_inc(v_a_573_);
lean_dec(v___x_568_);
v___x_575_ = lean_box(0);
v_isShared_576_ = v_isSharedCheck_594_;
goto v_resetjp_574_;
}
v_resetjp_574_:
{
if (lean_obj_tag(v_a_573_) == 0)
{
lean_object* v_msg_577_; lean_object* v___x_578_; lean_object* v___x_579_; lean_object* v___x_581_; 
v_msg_577_ = lean_ctor_get(v_a_573_, 1);
lean_inc_ref(v_msg_577_);
lean_dec_ref_known(v_a_573_, 2);
v___x_578_ = l_Lean_MessageData_toString(v_msg_577_);
v___x_579_ = lean_mk_io_user_error(v___x_578_);
if (v_isShared_576_ == 0)
{
lean_ctor_set(v___x_575_, 0, v___x_579_);
v___x_581_ = v___x_575_;
goto v_reusejp_580_;
}
else
{
lean_object* v_reuseFailAlloc_582_; 
v_reuseFailAlloc_582_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_582_, 0, v___x_579_);
v___x_581_ = v_reuseFailAlloc_582_;
goto v_reusejp_580_;
}
v_reusejp_580_:
{
return v___x_581_;
}
}
else
{
lean_object* v_id_583_; lean_object* v___x_584_; 
lean_del_object(v___x_575_);
v_id_583_ = lean_ctor_get(v_a_573_, 0);
lean_inc(v_id_583_);
lean_dec_ref_known(v_a_573_, 2);
v___x_584_ = l_Lean_InternalExceptionId_getName(v_id_583_);
if (lean_obj_tag(v___x_584_) == 0)
{
lean_object* v_a_585_; lean_object* v___x_586_; lean_object* v___x_587_; lean_object* v___x_588_; 
lean_dec(v_id_583_);
v_a_585_ = lean_ctor_get(v___x_584_, 0);
lean_inc(v_a_585_);
lean_dec_ref_known(v___x_584_, 1);
v___x_586_ = ((lean_object*)(l_main___lam__2___closed__0));
v___x_587_ = l_Lean_Name_toString(v_a_585_, v___x_527_);
v___x_588_ = lean_string_append(v___x_586_, v___x_587_);
lean_dec_ref(v___x_587_);
v_a_543_ = v___x_588_;
goto v___jp_542_;
}
else
{
lean_object* v___x_589_; lean_object* v___x_590_; lean_object* v___x_591_; lean_object* v___x_592_; lean_object* v___x_593_; 
lean_dec_ref_known(v___x_584_, 1);
v___x_589_ = ((lean_object*)(l_main___lam__2___closed__1));
v___x_590_ = l_Nat_reprFast(v_id_583_);
lean_dec(v_id_583_);
v___x_591_ = lean_string_append(v___x_589_, v___x_590_);
lean_dec_ref(v___x_590_);
v___x_592_ = ((lean_object*)(l_main___lam__2___closed__2));
v___x_593_ = lean_string_append(v___x_591_, v___x_592_);
v_a_543_ = v___x_593_;
goto v___jp_542_;
}
}
}
}
}
v___jp_598_:
{
lean_object* v___x_600_; lean_object* v_env_601_; lean_object* v_nextMacroScope_602_; lean_object* v_ngen_603_; lean_object* v_auxDeclNGen_604_; lean_object* v_traceState_605_; lean_object* v_recordedDeps_606_; lean_object* v_messages_607_; lean_object* v_infoState_608_; lean_object* v_snapshotTasks_609_; lean_object* v___x_611_; uint8_t v_isShared_612_; uint8_t v_isSharedCheck_618_; 
v___x_600_ = lean_st_ref_take(v___x_547_);
v_env_601_ = lean_ctor_get(v___x_600_, 0);
v_nextMacroScope_602_ = lean_ctor_get(v___x_600_, 1);
v_ngen_603_ = lean_ctor_get(v___x_600_, 2);
v_auxDeclNGen_604_ = lean_ctor_get(v___x_600_, 3);
v_traceState_605_ = lean_ctor_get(v___x_600_, 4);
v_recordedDeps_606_ = lean_ctor_get(v___x_600_, 6);
v_messages_607_ = lean_ctor_get(v___x_600_, 7);
v_infoState_608_ = lean_ctor_get(v___x_600_, 8);
v_snapshotTasks_609_ = lean_ctor_get(v___x_600_, 9);
v_isSharedCheck_618_ = !lean_is_exclusive(v___x_600_);
if (v_isSharedCheck_618_ == 0)
{
lean_object* v_unused_619_; 
v_unused_619_ = lean_ctor_get(v___x_600_, 5);
lean_dec(v_unused_619_);
v___x_611_ = v___x_600_;
v_isShared_612_ = v_isSharedCheck_618_;
goto v_resetjp_610_;
}
else
{
lean_inc(v_snapshotTasks_609_);
lean_inc(v_infoState_608_);
lean_inc(v_messages_607_);
lean_inc(v_recordedDeps_606_);
lean_inc(v_traceState_605_);
lean_inc(v_auxDeclNGen_604_);
lean_inc(v_ngen_603_);
lean_inc(v_nextMacroScope_602_);
lean_inc(v_env_601_);
lean_dec(v___x_600_);
v___x_611_ = lean_box(0);
v_isShared_612_ = v_isSharedCheck_618_;
goto v_resetjp_610_;
}
v_resetjp_610_:
{
lean_object* v___x_613_; lean_object* v___x_615_; 
v___x_613_ = l_Lean_Kernel_enableDiag(v_env_601_, v___y_599_);
if (v_isShared_612_ == 0)
{
lean_ctor_set(v___x_611_, 5, v___x_528_);
lean_ctor_set(v___x_611_, 0, v___x_613_);
v___x_615_ = v___x_611_;
goto v_reusejp_614_;
}
else
{
lean_object* v_reuseFailAlloc_617_; 
v_reuseFailAlloc_617_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_617_, 0, v___x_613_);
lean_ctor_set(v_reuseFailAlloc_617_, 1, v_nextMacroScope_602_);
lean_ctor_set(v_reuseFailAlloc_617_, 2, v_ngen_603_);
lean_ctor_set(v_reuseFailAlloc_617_, 3, v_auxDeclNGen_604_);
lean_ctor_set(v_reuseFailAlloc_617_, 4, v_traceState_605_);
lean_ctor_set(v_reuseFailAlloc_617_, 5, v___x_528_);
lean_ctor_set(v_reuseFailAlloc_617_, 6, v_recordedDeps_606_);
lean_ctor_set(v_reuseFailAlloc_617_, 7, v_messages_607_);
lean_ctor_set(v_reuseFailAlloc_617_, 8, v_infoState_608_);
lean_ctor_set(v_reuseFailAlloc_617_, 9, v_snapshotTasks_609_);
v___x_615_ = v_reuseFailAlloc_617_;
goto v_reusejp_614_;
}
v_reusejp_614_:
{
lean_object* v___x_616_; 
v___x_616_ = lean_st_ref_put(v___x_547_, v___x_615_);
lean_inc(v___x_531_);
v_fileName_549_ = v_head_529_;
v_fileMap_550_ = v___x_530_;
v_currNamespace_551_ = v___x_531_;
v_openDecls_552_ = v___x_532_;
v_initHeartbeats_553_ = v___x_546_;
v_maxHeartbeats_554_ = v___x_533_;
v_quotContext_555_ = v___x_531_;
v_currMacroScope_556_ = v___x_534_;
v_cancelTk_x3f_557_ = v___x_535_;
v_inheritedTraceOptions_558_ = v___x_596_;
v_currRecDepth_559_ = v___x_536_;
v_ref_560_ = v___x_537_;
v_suppressElabErrors_561_ = v___x_538_;
v_checkDeprecated_562_ = v___x_539_;
v_isRecordingDeps_563_ = v___x_538_;
goto v___jp_548_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_main___lam__2___boxed(lean_object** _args){
lean_object* v___x_626_ = _args[0];
lean_object* v___x_627_ = _args[1];
lean_object* v___x_628_ = _args[2];
lean_object* v_name_629_ = _args[3];
lean_object* v_a_630_ = _args[4];
lean_object* v___x_631_ = _args[5];
lean_object* v___x_632_ = _args[6];
lean_object* v_head_633_ = _args[7];
lean_object* v___x_634_ = _args[8];
lean_object* v___x_635_ = _args[9];
lean_object* v___x_636_ = _args[10];
lean_object* v___x_637_ = _args[11];
lean_object* v___x_638_ = _args[12];
lean_object* v___x_639_ = _args[13];
lean_object* v___x_640_ = _args[14];
lean_object* v___x_641_ = _args[15];
lean_object* v___x_642_ = _args[16];
lean_object* v___x_643_ = _args[17];
lean_object* v___x_644_ = _args[18];
lean_object* v___y_645_ = _args[19];
_start:
{
uint16_t v___x_35621__boxed_646_; uint8_t v___x_35623__boxed_647_; uint8_t v___x_35634__boxed_648_; uint8_t v___x_35635__boxed_649_; uint8_t v___x_35636__boxed_650_; lean_object* v_res_651_; 
v___x_35621__boxed_646_ = lean_unbox(v___x_628_);
v___x_35623__boxed_647_ = lean_unbox(v___x_631_);
v___x_35634__boxed_648_ = lean_unbox(v___x_642_);
v___x_35635__boxed_649_ = lean_unbox(v___x_643_);
v___x_35636__boxed_650_ = lean_unbox(v___x_644_);
v_res_651_ = l_main___lam__2(v___x_626_, v___x_627_, v___x_35621__boxed_646_, v_name_629_, v_a_630_, v___x_35623__boxed_647_, v___x_632_, v_head_633_, v___x_634_, v___x_635_, v___x_636_, v___x_637_, v___x_638_, v___x_639_, v___x_640_, v___x_641_, v___x_35634__boxed_648_, v___x_35635__boxed_649_, v___x_35636__boxed_650_);
lean_dec(v_a_630_);
return v_res_651_;
}
}
LEAN_EXPORT lean_object* l_main___lam__3(lean_object* v___x_652_, lean_object* v_x_653_){
_start:
{
lean_inc_ref(v___x_652_);
return v___x_652_;
}
}
LEAN_EXPORT lean_object* l_main___lam__3___boxed(lean_object* v___x_654_, lean_object* v_x_655_){
_start:
{
lean_object* v_res_656_; 
v_res_656_ = l_main___lam__3(v___x_654_, v_x_655_);
lean_dec_ref(v_x_655_);
lean_dec_ref(v___x_654_);
return v_res_656_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__2(lean_object* v_x2_657_, lean_object* v_as_658_, size_t v_i_659_, size_t v_stop_660_, lean_object* v_b_661_){
_start:
{
uint8_t v___x_662_; 
v___x_662_ = lean_usize_dec_eq(v_i_659_, v_stop_660_);
if (v___x_662_ == 0)
{
lean_object* v___x_663_; lean_object* v___x_664_; size_t v___x_665_; size_t v___x_666_; 
v___x_663_ = lean_array_uget_borrowed(v_as_658_, v_i_659_);
lean_inc_ref(v_x2_657_);
lean_inc(v___x_663_);
v___x_664_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v___x_663_, v_x2_657_, v_b_661_);
v___x_665_ = ((size_t)1ULL);
v___x_666_ = lean_usize_add(v_i_659_, v___x_665_);
v_i_659_ = v___x_666_;
v_b_661_ = v___x_664_;
goto _start;
}
else
{
lean_dec_ref(v_x2_657_);
return v_b_661_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__2___boxed(lean_object* v_x2_668_, lean_object* v_as_669_, lean_object* v_i_670_, lean_object* v_stop_671_, lean_object* v_b_672_){
_start:
{
size_t v_i_boxed_673_; size_t v_stop_boxed_674_; lean_object* v_res_675_; 
v_i_boxed_673_ = lean_unbox_usize(v_i_670_);
lean_dec(v_i_670_);
v_stop_boxed_674_ = lean_unbox_usize(v_stop_671_);
lean_dec(v_stop_671_);
v_res_675_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__2(v_x2_668_, v_as_669_, v_i_boxed_673_, v_stop_boxed_674_, v_b_672_);
lean_dec_ref(v_as_669_);
return v_res_675_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__14(lean_object* v_as_676_, size_t v_i_677_, size_t v_stop_678_, lean_object* v_b_679_){
_start:
{
lean_object* v___y_681_; uint8_t v___x_685_; 
v___x_685_ = lean_usize_dec_eq(v_i_677_, v_stop_678_);
if (v___x_685_ == 0)
{
lean_object* v___x_686_; lean_object* v_declNames_687_; lean_object* v___x_688_; lean_object* v___x_689_; uint8_t v___x_690_; 
v___x_686_ = lean_array_uget_borrowed(v_as_676_, v_i_677_);
v_declNames_687_ = lean_ctor_get(v___x_686_, 0);
v___x_688_ = lean_unsigned_to_nat(0u);
v___x_689_ = lean_array_get_size(v_declNames_687_);
v___x_690_ = lean_nat_dec_lt(v___x_688_, v___x_689_);
if (v___x_690_ == 0)
{
v___y_681_ = v_b_679_;
goto v___jp_680_;
}
else
{
size_t v___x_691_; size_t v___x_692_; lean_object* v___x_693_; 
v___x_691_ = ((size_t)0ULL);
v___x_692_ = lean_usize_of_nat(v___x_689_);
lean_inc(v___x_686_);
v___x_693_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__2(v___x_686_, v_declNames_687_, v___x_691_, v___x_692_, v_b_679_);
v___y_681_ = v___x_693_;
goto v___jp_680_;
}
}
else
{
return v_b_679_;
}
v___jp_680_:
{
size_t v___x_682_; size_t v___x_683_; 
v___x_682_ = ((size_t)1ULL);
v___x_683_ = lean_usize_add(v_i_677_, v___x_682_);
v_i_677_ = v___x_683_;
v_b_679_ = v___y_681_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__14___boxed(lean_object* v_as_694_, lean_object* v_i_695_, lean_object* v_stop_696_, lean_object* v_b_697_){
_start:
{
size_t v_i_boxed_698_; size_t v_stop_boxed_699_; lean_object* v_res_700_; 
v_i_boxed_698_ = lean_unbox_usize(v_i_695_);
lean_dec(v_i_695_);
v_stop_boxed_699_ = lean_unbox_usize(v_stop_696_);
lean_dec(v_stop_696_);
v_res_700_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__14(v_as_694_, v_i_boxed_698_, v_stop_boxed_699_, v_b_697_);
lean_dec_ref(v_as_694_);
return v_res_700_;
}
}
LEAN_EXPORT lean_object* l_IO_eprint___at___00IO_eprintln___at___00main_spec__6_spec__8(lean_object* v_s_701_){
_start:
{
lean_object* v___x_703_; lean_object* v_putStr_704_; lean_object* v___x_705_; 
v___x_703_ = lean_get_stderr();
v_putStr_704_ = lean_ctor_get(v___x_703_, 4);
lean_inc_ref(v_putStr_704_);
lean_dec_ref(v___x_703_);
v___x_705_ = lean_apply_2(v_putStr_704_, v_s_701_, lean_box(0));
return v___x_705_;
}
}
LEAN_EXPORT lean_object* l_IO_eprint___at___00IO_eprintln___at___00main_spec__6_spec__8___boxed(lean_object* v_s_706_, lean_object* v_a_707_){
_start:
{
lean_object* v_res_708_; 
v_res_708_ = l_IO_eprint___at___00IO_eprintln___at___00main_spec__6_spec__8(v_s_706_);
return v_res_708_;
}
}
LEAN_EXPORT lean_object* l_IO_eprintln___at___00main_spec__6(lean_object* v_s_709_){
_start:
{
uint32_t v___x_711_; lean_object* v___x_712_; lean_object* v___x_713_; 
v___x_711_ = 10;
v___x_712_ = lean_string_push(v_s_709_, v___x_711_);
v___x_713_ = l_IO_eprint___at___00IO_eprintln___at___00main_spec__6_spec__8(v___x_712_);
return v___x_713_;
}
}
LEAN_EXPORT lean_object* l_IO_eprintln___at___00main_spec__6___boxed(lean_object* v_s_714_, lean_object* v_a_715_){
_start:
{
lean_object* v_res_716_; 
v_res_716_ = l_IO_eprintln___at___00main_spec__6(v_s_714_);
return v_res_716_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__3_spec__3(lean_object* v_o_720_, lean_object* v_k_721_, lean_object* v_v_722_){
_start:
{
lean_object* v_map_723_; uint8_t v_hasTrace_724_; lean_object* v___x_726_; uint8_t v_isShared_727_; uint8_t v_isSharedCheck_738_; 
v_map_723_ = lean_ctor_get(v_o_720_, 0);
v_hasTrace_724_ = lean_ctor_get_uint8(v_o_720_, sizeof(void*)*1);
v_isSharedCheck_738_ = !lean_is_exclusive(v_o_720_);
if (v_isSharedCheck_738_ == 0)
{
v___x_726_ = v_o_720_;
v_isShared_727_ = v_isSharedCheck_738_;
goto v_resetjp_725_;
}
else
{
lean_inc(v_map_723_);
lean_dec(v_o_720_);
v___x_726_ = lean_box(0);
v_isShared_727_ = v_isSharedCheck_738_;
goto v_resetjp_725_;
}
v_resetjp_725_:
{
lean_object* v___x_728_; lean_object* v___x_729_; 
v___x_728_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_728_, 0, v_v_722_);
lean_inc(v_k_721_);
v___x_729_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_721_, v___x_728_, v_map_723_);
if (v_hasTrace_724_ == 0)
{
lean_object* v___x_730_; uint8_t v___x_731_; lean_object* v___x_733_; 
v___x_730_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__3_spec__3___closed__1));
v___x_731_ = l_Lean_Name_isPrefixOf(v___x_730_, v_k_721_);
lean_dec(v_k_721_);
if (v_isShared_727_ == 0)
{
lean_ctor_set(v___x_726_, 0, v___x_729_);
v___x_733_ = v___x_726_;
goto v_reusejp_732_;
}
else
{
lean_object* v_reuseFailAlloc_734_; 
v_reuseFailAlloc_734_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_734_, 0, v___x_729_);
v___x_733_ = v_reuseFailAlloc_734_;
goto v_reusejp_732_;
}
v_reusejp_732_:
{
lean_ctor_set_uint8(v___x_733_, sizeof(void*)*1, v___x_731_);
return v___x_733_;
}
}
else
{
lean_object* v___x_736_; 
lean_dec(v_k_721_);
if (v_isShared_727_ == 0)
{
lean_ctor_set(v___x_726_, 0, v___x_729_);
v___x_736_ = v___x_726_;
goto v_reusejp_735_;
}
else
{
lean_object* v_reuseFailAlloc_737_; 
v_reuseFailAlloc_737_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_737_, 0, v___x_729_);
lean_ctor_set_uint8(v_reuseFailAlloc_737_, sizeof(void*)*1, v_hasTrace_724_);
v___x_736_ = v_reuseFailAlloc_737_;
goto v_reusejp_735_;
}
v_reusejp_735_:
{
return v___x_736_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00main_spec__3(lean_object* v_opts_739_, lean_object* v_opt_740_, lean_object* v_val_741_){
_start:
{
lean_object* v_name_742_; lean_object* v___x_743_; 
v_name_742_ = lean_ctor_get(v_opt_740_, 0);
lean_inc(v_name_742_);
lean_dec_ref(v_opt_740_);
v___x_743_ = l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__3_spec__3(v_opts_739_, v_name_742_, v_val_741_);
return v___x_743_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__16(lean_object* v_as_744_, size_t v_i_745_, size_t v_stop_746_, lean_object* v_b_747_){
_start:
{
uint8_t v___x_748_; 
v___x_748_ = lean_usize_dec_eq(v_i_745_, v_stop_746_);
if (v___x_748_ == 0)
{
lean_object* v___x_749_; lean_object* v_name_750_; lean_object* v___x_751_; size_t v___x_752_; size_t v___x_753_; 
v___x_749_ = lean_array_uget_borrowed(v_as_744_, v_i_745_);
v_name_750_ = lean_ctor_get(v___x_749_, 0);
lean_inc(v_name_750_);
v___x_751_ = l_Lean_Compiler_LCNF_setDeclPublic(v_b_747_, v_name_750_);
v___x_752_ = ((size_t)1ULL);
v___x_753_ = lean_usize_add(v_i_745_, v___x_752_);
v_i_745_ = v___x_753_;
v_b_747_ = v___x_751_;
goto _start;
}
else
{
return v_b_747_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__16___boxed(lean_object* v_as_755_, lean_object* v_i_756_, lean_object* v_stop_757_, lean_object* v_b_758_){
_start:
{
size_t v_i_boxed_759_; size_t v_stop_boxed_760_; lean_object* v_res_761_; 
v_i_boxed_759_ = lean_unbox_usize(v_i_756_);
lean_dec(v_i_756_);
v_stop_boxed_760_ = lean_unbox_usize(v_stop_757_);
lean_dec(v_stop_757_);
v_res_761_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__16(v_as_755_, v_i_boxed_759_, v_stop_boxed_760_, v_b_758_);
lean_dec_ref(v_as_755_);
return v_res_761_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__1___redArg(lean_object* v_as_x27_763_, lean_object* v_b_764_){
_start:
{
if (lean_obj_tag(v_as_x27_763_) == 0)
{
lean_object* v___x_766_; 
v___x_766_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_766_, 0, v_b_764_);
return v___x_766_;
}
else
{
lean_object* v_head_767_; lean_object* v_tail_768_; lean_object* v_fst_769_; lean_object* v_snd_770_; lean_object* v___x_772_; uint8_t v_isShared_773_; uint8_t v_isSharedCheck_795_; 
v_head_767_ = lean_ctor_get(v_as_x27_763_, 0);
v_tail_768_ = lean_ctor_get(v_as_x27_763_, 1);
v_fst_769_ = lean_ctor_get(v_b_764_, 0);
v_snd_770_ = lean_ctor_get(v_b_764_, 1);
v_isSharedCheck_795_ = !lean_is_exclusive(v_b_764_);
if (v_isSharedCheck_795_ == 0)
{
v___x_772_ = v_b_764_;
v_isShared_773_ = v_isSharedCheck_795_;
goto v_resetjp_771_;
}
else
{
lean_inc(v_snd_770_);
lean_inc(v_fst_769_);
lean_dec(v_b_764_);
v___x_772_ = lean_box(0);
v_isShared_773_ = v_isSharedCheck_795_;
goto v_resetjp_771_;
}
v_resetjp_771_:
{
lean_object* v___x_774_; uint8_t v___x_775_; 
v___x_774_ = ((lean_object*)(l_List_forIn_x27_loop___at___00main_spec__1___redArg___closed__0));
v___x_775_ = lean_string_dec_eq(v_head_767_, v___x_774_);
if (v___x_775_ == 0)
{
lean_object* v___x_776_; 
lean_inc(v_head_767_);
v___x_776_ = l___private_LeanIR_0__setConfigOption(v_snd_770_, v_head_767_);
if (lean_obj_tag(v___x_776_) == 0)
{
lean_object* v_a_777_; lean_object* v___x_779_; 
v_a_777_ = lean_ctor_get(v___x_776_, 0);
lean_inc(v_a_777_);
lean_dec_ref_known(v___x_776_, 1);
if (v_isShared_773_ == 0)
{
lean_ctor_set(v___x_772_, 1, v_a_777_);
v___x_779_ = v___x_772_;
goto v_reusejp_778_;
}
else
{
lean_object* v_reuseFailAlloc_781_; 
v_reuseFailAlloc_781_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_781_, 0, v_fst_769_);
lean_ctor_set(v_reuseFailAlloc_781_, 1, v_a_777_);
v___x_779_ = v_reuseFailAlloc_781_;
goto v_reusejp_778_;
}
v_reusejp_778_:
{
v_as_x27_763_ = v_tail_768_;
v_b_764_ = v___x_779_;
goto _start;
}
}
else
{
lean_object* v_a_782_; lean_object* v___x_784_; uint8_t v_isShared_785_; uint8_t v_isSharedCheck_789_; 
lean_del_object(v___x_772_);
lean_dec(v_fst_769_);
v_a_782_ = lean_ctor_get(v___x_776_, 0);
v_isSharedCheck_789_ = !lean_is_exclusive(v___x_776_);
if (v_isSharedCheck_789_ == 0)
{
v___x_784_ = v___x_776_;
v_isShared_785_ = v_isSharedCheck_789_;
goto v_resetjp_783_;
}
else
{
lean_inc(v_a_782_);
lean_dec(v___x_776_);
v___x_784_ = lean_box(0);
v_isShared_785_ = v_isSharedCheck_789_;
goto v_resetjp_783_;
}
v_resetjp_783_:
{
lean_object* v___x_787_; 
if (v_isShared_785_ == 0)
{
v___x_787_ = v___x_784_;
goto v_reusejp_786_;
}
else
{
lean_object* v_reuseFailAlloc_788_; 
v_reuseFailAlloc_788_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_788_, 0, v_a_782_);
v___x_787_ = v_reuseFailAlloc_788_;
goto v_reusejp_786_;
}
v_reusejp_786_:
{
return v___x_787_;
}
}
}
}
else
{
lean_object* v___x_790_; lean_object* v___x_792_; 
lean_dec(v_fst_769_);
v___x_790_ = lean_box(v___x_775_);
if (v_isShared_773_ == 0)
{
lean_ctor_set(v___x_772_, 0, v___x_790_);
v___x_792_ = v___x_772_;
goto v_reusejp_791_;
}
else
{
lean_object* v_reuseFailAlloc_794_; 
v_reuseFailAlloc_794_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_794_, 0, v___x_790_);
lean_ctor_set(v_reuseFailAlloc_794_, 1, v_snd_770_);
v___x_792_ = v_reuseFailAlloc_794_;
goto v_reusejp_791_;
}
v_reusejp_791_:
{
v_as_x27_763_ = v_tail_768_;
v_b_764_ = v___x_792_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__1___redArg___boxed(lean_object* v_as_x27_796_, lean_object* v_b_797_, lean_object* v___y_798_){
_start:
{
lean_object* v_res_799_; 
v_res_799_ = l_List_forIn_x27_loop___at___00main_spec__1___redArg(v_as_x27_796_, v_b_797_);
lean_dec(v_as_x27_796_);
return v_res_799_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__18(lean_object* v_a_800_, lean_object* v_as_801_, size_t v_i_802_, size_t v_stop_803_, lean_object* v_b_804_){
_start:
{
lean_object* v___y_806_; uint8_t v___x_810_; 
v___x_810_ = lean_usize_dec_eq(v_i_802_, v_stop_803_);
if (v___x_810_ == 0)
{
lean_object* v___x_811_; lean_object* v_name_812_; uint8_t v___x_813_; 
v___x_811_ = lean_array_uget_borrowed(v_as_801_, v_i_802_);
v_name_812_ = lean_ctor_get(v___x_811_, 0);
lean_inc(v_name_812_);
lean_inc_ref(v_a_800_);
v___x_813_ = l_Lean_isExtern(v_a_800_, v_name_812_);
if (v___x_813_ == 0)
{
v___y_806_ = v_b_804_;
goto v___jp_805_;
}
else
{
lean_object* v___x_814_; 
lean_inc(v___x_811_);
v___x_814_ = lean_array_push(v_b_804_, v___x_811_);
v___y_806_ = v___x_814_;
goto v___jp_805_;
}
}
else
{
lean_dec_ref(v_a_800_);
return v_b_804_;
}
v___jp_805_:
{
size_t v___x_807_; size_t v___x_808_; 
v___x_807_ = ((size_t)1ULL);
v___x_808_ = lean_usize_add(v_i_802_, v___x_807_);
v_i_802_ = v___x_808_;
v_b_804_ = v___y_806_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__18___boxed(lean_object* v_a_815_, lean_object* v_as_816_, lean_object* v_i_817_, lean_object* v_stop_818_, lean_object* v_b_819_){
_start:
{
size_t v_i_boxed_820_; size_t v_stop_boxed_821_; lean_object* v_res_822_; 
v_i_boxed_820_ = lean_unbox_usize(v_i_817_);
lean_dec(v_i_817_);
v_stop_boxed_821_ = lean_unbox_usize(v_stop_818_);
lean_dec(v_stop_818_);
v_res_822_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__18(v_a_815_, v_as_816_, v_i_boxed_820_, v_stop_boxed_821_, v_b_819_);
lean_dec_ref(v_as_816_);
return v_res_822_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__17___lam__0(lean_object* v_addEntryFn_823_, lean_object* v___x_824_, lean_object* v_s_825_){
_start:
{
lean_object* v_importedEntries_826_; lean_object* v_state_827_; lean_object* v___x_829_; uint8_t v_isShared_830_; uint8_t v_isSharedCheck_835_; 
v_importedEntries_826_ = lean_ctor_get(v_s_825_, 0);
v_state_827_ = lean_ctor_get(v_s_825_, 1);
v_isSharedCheck_835_ = !lean_is_exclusive(v_s_825_);
if (v_isSharedCheck_835_ == 0)
{
v___x_829_ = v_s_825_;
v_isShared_830_ = v_isSharedCheck_835_;
goto v_resetjp_828_;
}
else
{
lean_inc(v_state_827_);
lean_inc(v_importedEntries_826_);
lean_dec(v_s_825_);
v___x_829_ = lean_box(0);
v_isShared_830_ = v_isSharedCheck_835_;
goto v_resetjp_828_;
}
v_resetjp_828_:
{
lean_object* v_state_831_; lean_object* v___x_833_; 
v_state_831_ = lean_apply_2(v_addEntryFn_823_, v_state_827_, v___x_824_);
if (v_isShared_830_ == 0)
{
lean_ctor_set(v___x_829_, 1, v_state_831_);
v___x_833_ = v___x_829_;
goto v_reusejp_832_;
}
else
{
lean_object* v_reuseFailAlloc_834_; 
v_reuseFailAlloc_834_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_834_, 0, v_importedEntries_826_);
lean_ctor_set(v_reuseFailAlloc_834_, 1, v_state_831_);
v___x_833_ = v_reuseFailAlloc_834_;
goto v_reusejp_832_;
}
v_reusejp_832_:
{
return v___x_833_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__17(lean_object* v_as_836_, size_t v_i_837_, size_t v_stop_838_, lean_object* v_b_839_){
_start:
{
lean_object* v___y_841_; uint8_t v___x_845_; 
v___x_845_ = lean_usize_dec_eq(v_i_837_, v_stop_838_);
if (v___x_845_ == 0)
{
lean_object* v___x_846_; lean_object* v_toEnvExtension_847_; lean_object* v_addEntryFn_848_; lean_object* v_asyncMode_849_; uint8_t v_logWrites_850_; lean_object* v___x_851_; lean_object* v___x_852_; lean_object* v___f_853_; uint8_t v___x_854_; 
v___x_846_ = l_Lean_Compiler_LCNF_impureSigExt;
v_toEnvExtension_847_ = lean_ctor_get(v___x_846_, 0);
v_addEntryFn_848_ = lean_ctor_get(v___x_846_, 3);
v_asyncMode_849_ = lean_ctor_get(v_toEnvExtension_847_, 2);
v_logWrites_850_ = lean_ctor_get_uint8(v_toEnvExtension_847_, sizeof(void*)*6);
v___x_851_ = lean_box(0);
v___x_852_ = lean_array_uget_borrowed(v_as_836_, v_i_837_);
lean_inc(v___x_852_);
lean_inc(v_addEntryFn_848_);
v___f_853_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__17___lam__0), 3, 2);
lean_closure_set(v___f_853_, 0, v_addEntryFn_848_);
lean_closure_set(v___f_853_, 1, v___x_852_);
v___x_854_ = 1;
if (v_logWrites_850_ == 0)
{
lean_object* v___x_855_; 
lean_inc_ref(v_toEnvExtension_847_);
v___x_855_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore___redArg(v_toEnvExtension_847_, v_b_839_, v___f_853_, v_asyncMode_849_, v___x_851_, v___x_854_);
v___y_841_ = v___x_855_;
goto v___jp_840_;
}
else
{
lean_object* v___x_856_; lean_object* v___x_857_; 
lean_inc_ref_n(v_toEnvExtension_847_, 2);
v___x_856_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite___redArg(v_toEnvExtension_847_, v_b_839_);
lean_dec_ref(v_b_839_);
v___x_857_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore___redArg(v_toEnvExtension_847_, v___x_856_, v___f_853_, v_asyncMode_849_, v___x_851_, v___x_854_);
v___y_841_ = v___x_857_;
goto v___jp_840_;
}
}
else
{
return v_b_839_;
}
v___jp_840_:
{
size_t v___x_842_; size_t v___x_843_; 
v___x_842_ = ((size_t)1ULL);
v___x_843_ = lean_usize_add(v_i_837_, v___x_842_);
v_i_837_ = v___x_843_;
v_b_839_ = v___y_841_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__17___boxed(lean_object* v_as_858_, lean_object* v_i_859_, lean_object* v_stop_860_, lean_object* v_b_861_){
_start:
{
size_t v_i_boxed_862_; size_t v_stop_boxed_863_; lean_object* v_res_864_; 
v_i_boxed_862_ = lean_unbox_usize(v_i_859_);
lean_dec(v_i_859_);
v_stop_boxed_863_ = lean_unbox_usize(v_stop_860_);
lean_dec(v_stop_860_);
v_res_864_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__17(v_as_858_, v_i_boxed_862_, v_stop_boxed_863_, v_b_861_);
lean_dec_ref(v_as_858_);
return v_res_864_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__15(lean_object* v___y_866_, lean_object* v_as_867_, size_t v_i_868_, size_t v_stop_869_, lean_object* v_b_870_){
_start:
{
lean_object* v___y_872_; uint8_t v___x_876_; 
v___x_876_ = lean_usize_dec_eq(v_i_868_, v_stop_869_);
if (v___x_876_ == 0)
{
lean_object* v_fst_877_; lean_object* v_snd_878_; lean_object* v___x_879_; lean_object* v___x_880_; lean_object* v___y_882_; 
v_fst_877_ = lean_ctor_get(v_b_870_, 0);
v_snd_878_ = lean_ctor_get(v_b_870_, 1);
v___x_879_ = lean_array_uget_borrowed(v_as_867_, v_i_868_);
v___x_880_ = l_Lean_IR_Decl_name(v___x_879_);
switch(lean_obj_tag(v___x_880_))
{
case 0:
{
lean_object* v___x_895_; 
v___x_895_ = lean_box(0);
v___y_882_ = v___x_895_;
goto v___jp_881_;
}
case 1:
{
lean_object* v_pre_896_; lean_object* v_str_897_; lean_object* v___x_898_; uint8_t v___x_899_; 
v_pre_896_ = lean_ctor_get(v___x_880_, 0);
v_str_897_ = lean_ctor_get(v___x_880_, 1);
v___x_898_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__15___closed__0));
v___x_899_ = lean_string_dec_eq(v_str_897_, v___x_898_);
if (v___x_899_ == 0)
{
lean_inc_ref(v___x_880_);
v___y_882_ = v___x_880_;
goto v___jp_881_;
}
else
{
lean_inc(v_pre_896_);
v___y_882_ = v_pre_896_;
goto v___jp_881_;
}
}
default: 
{
lean_inc_ref(v___x_880_);
v___y_882_ = v___x_880_;
goto v___jp_881_;
}
}
v___jp_881_:
{
uint8_t v___x_883_; 
lean_inc_ref(v___y_866_);
v___x_883_ = l_Lean_isExtern(v___y_866_, v___y_882_);
if (v___x_883_ == 0)
{
lean_dec(v___x_880_);
v___y_872_ = v_b_870_;
goto v___jp_871_;
}
else
{
lean_object* v___x_885_; uint8_t v_isShared_886_; uint8_t v_isSharedCheck_892_; 
lean_inc(v_snd_878_);
lean_inc(v_fst_877_);
v_isSharedCheck_892_ = !lean_is_exclusive(v_b_870_);
if (v_isSharedCheck_892_ == 0)
{
lean_object* v_unused_893_; lean_object* v_unused_894_; 
v_unused_893_ = lean_ctor_get(v_b_870_, 1);
lean_dec(v_unused_893_);
v_unused_894_ = lean_ctor_get(v_b_870_, 0);
lean_dec(v_unused_894_);
v___x_885_ = v_b_870_;
v_isShared_886_ = v_isSharedCheck_892_;
goto v_resetjp_884_;
}
else
{
lean_dec(v_b_870_);
v___x_885_ = lean_box(0);
v_isShared_886_ = v_isSharedCheck_892_;
goto v_resetjp_884_;
}
v_resetjp_884_:
{
lean_object* v___x_887_; lean_object* v___x_888_; lean_object* v___x_890_; 
lean_inc_n(v___x_879_, 2);
v___x_887_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_887_, 0, v___x_879_);
lean_ctor_set(v___x_887_, 1, v_fst_877_);
v___x_888_ = l_Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00__private_Lean_Compiler_CSimpAttr_0__Lean_Compiler_CSimp_initFn_00___x40_Lean_Compiler_CSimpAttr_309491121____hygCtx___hyg_2__spec__0_spec__0___redArg(v_snd_878_, v___x_880_, v___x_879_);
if (v_isShared_886_ == 0)
{
lean_ctor_set(v___x_885_, 1, v___x_888_);
lean_ctor_set(v___x_885_, 0, v___x_887_);
v___x_890_ = v___x_885_;
goto v_reusejp_889_;
}
else
{
lean_object* v_reuseFailAlloc_891_; 
v_reuseFailAlloc_891_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_891_, 0, v___x_887_);
lean_ctor_set(v_reuseFailAlloc_891_, 1, v___x_888_);
v___x_890_ = v_reuseFailAlloc_891_;
goto v_reusejp_889_;
}
v_reusejp_889_:
{
v___y_872_ = v___x_890_;
goto v___jp_871_;
}
}
}
}
}
else
{
lean_dec_ref(v___y_866_);
return v_b_870_;
}
v___jp_871_:
{
size_t v___x_873_; size_t v___x_874_; 
v___x_873_ = ((size_t)1ULL);
v___x_874_ = lean_usize_add(v_i_868_, v___x_873_);
v_i_868_ = v___x_874_;
v_b_870_ = v___y_872_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__15___boxed(lean_object* v___y_900_, lean_object* v_as_901_, lean_object* v_i_902_, lean_object* v_stop_903_, lean_object* v_b_904_){
_start:
{
size_t v_i_boxed_905_; size_t v_stop_boxed_906_; lean_object* v_res_907_; 
v_i_boxed_905_ = lean_unbox_usize(v_i_902_);
lean_dec(v_i_902_);
v_stop_boxed_906_ = lean_unbox_usize(v_stop_903_);
lean_dec(v_stop_903_);
v_res_907_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__15(v___y_900_, v_as_901_, v_i_boxed_905_, v_stop_boxed_906_, v_b_904_);
lean_dec_ref(v_as_901_);
return v_res_907_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__7_spec__10_spec__13_spec__26(lean_object* v_as_911_, size_t v_sz_912_, size_t v_i_913_, lean_object* v_b_914_){
_start:
{
uint8_t v___x_916_; 
v___x_916_ = lean_usize_dec_lt(v_i_913_, v_sz_912_);
if (v___x_916_ == 0)
{
lean_object* v___x_917_; 
v___x_917_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_917_, 0, v_b_914_);
return v___x_917_;
}
else
{
uint8_t v___x_918_; lean_object* v_a_919_; lean_object* v___x_920_; lean_object* v___x_921_; 
lean_dec_ref(v_b_914_);
v___x_918_ = 0;
v_a_919_ = lean_array_uget_borrowed(v_as_911_, v_i_913_);
lean_inc(v_a_919_);
v___x_920_ = l_Lean_Message_toString(v_a_919_, v___x_918_);
v___x_921_ = l_IO_eprintln___at___00main_spec__6(v___x_920_);
if (lean_obj_tag(v___x_921_) == 0)
{
lean_object* v___x_922_; size_t v___x_923_; size_t v___x_924_; 
lean_dec_ref_known(v___x_921_, 1);
v___x_922_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__7_spec__10_spec__13_spec__26___closed__0));
v___x_923_ = ((size_t)1ULL);
v___x_924_ = lean_usize_add(v_i_913_, v___x_923_);
v_i_913_ = v___x_924_;
v_b_914_ = v___x_922_;
goto _start;
}
else
{
lean_object* v_a_926_; lean_object* v___x_928_; uint8_t v_isShared_929_; uint8_t v_isSharedCheck_933_; 
v_a_926_ = lean_ctor_get(v___x_921_, 0);
v_isSharedCheck_933_ = !lean_is_exclusive(v___x_921_);
if (v_isSharedCheck_933_ == 0)
{
v___x_928_ = v___x_921_;
v_isShared_929_ = v_isSharedCheck_933_;
goto v_resetjp_927_;
}
else
{
lean_inc(v_a_926_);
lean_dec(v___x_921_);
v___x_928_ = lean_box(0);
v_isShared_929_ = v_isSharedCheck_933_;
goto v_resetjp_927_;
}
v_resetjp_927_:
{
lean_object* v___x_931_; 
if (v_isShared_929_ == 0)
{
v___x_931_ = v___x_928_;
goto v_reusejp_930_;
}
else
{
lean_object* v_reuseFailAlloc_932_; 
v_reuseFailAlloc_932_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_932_, 0, v_a_926_);
v___x_931_ = v_reuseFailAlloc_932_;
goto v_reusejp_930_;
}
v_reusejp_930_:
{
return v___x_931_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__7_spec__10_spec__13_spec__26___boxed(lean_object* v_as_934_, lean_object* v_sz_935_, lean_object* v_i_936_, lean_object* v_b_937_, lean_object* v___y_938_){
_start:
{
size_t v_sz_boxed_939_; size_t v_i_boxed_940_; lean_object* v_res_941_; 
v_sz_boxed_939_ = lean_unbox_usize(v_sz_935_);
lean_dec(v_sz_935_);
v_i_boxed_940_ = lean_unbox_usize(v_i_936_);
lean_dec(v_i_936_);
v_res_941_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__7_spec__10_spec__13_spec__26(v_as_934_, v_sz_boxed_939_, v_i_boxed_940_, v_b_937_);
lean_dec_ref(v_as_934_);
return v_res_941_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__7_spec__10_spec__13(lean_object* v_as_942_, size_t v_sz_943_, size_t v_i_944_, lean_object* v_b_945_){
_start:
{
uint8_t v___x_947_; 
v___x_947_ = lean_usize_dec_lt(v_i_944_, v_sz_943_);
if (v___x_947_ == 0)
{
lean_object* v___x_948_; 
v___x_948_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_948_, 0, v_b_945_);
return v___x_948_;
}
else
{
uint8_t v___x_949_; lean_object* v_a_950_; lean_object* v___x_951_; lean_object* v___x_952_; 
lean_dec_ref(v_b_945_);
v___x_949_ = 0;
v_a_950_ = lean_array_uget_borrowed(v_as_942_, v_i_944_);
lean_inc(v_a_950_);
v___x_951_ = l_Lean_Message_toString(v_a_950_, v___x_949_);
v___x_952_ = l_IO_eprintln___at___00main_spec__6(v___x_951_);
if (lean_obj_tag(v___x_952_) == 0)
{
lean_object* v___x_953_; size_t v___x_954_; size_t v___x_955_; lean_object* v___x_956_; 
lean_dec_ref_known(v___x_952_, 1);
v___x_953_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__7_spec__10_spec__13_spec__26___closed__0));
v___x_954_ = ((size_t)1ULL);
v___x_955_ = lean_usize_add(v_i_944_, v___x_954_);
v___x_956_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__7_spec__10_spec__13_spec__26(v_as_942_, v_sz_943_, v___x_955_, v___x_953_);
return v___x_956_;
}
else
{
lean_object* v_a_957_; lean_object* v___x_959_; uint8_t v_isShared_960_; uint8_t v_isSharedCheck_964_; 
v_a_957_ = lean_ctor_get(v___x_952_, 0);
v_isSharedCheck_964_ = !lean_is_exclusive(v___x_952_);
if (v_isSharedCheck_964_ == 0)
{
v___x_959_ = v___x_952_;
v_isShared_960_ = v_isSharedCheck_964_;
goto v_resetjp_958_;
}
else
{
lean_inc(v_a_957_);
lean_dec(v___x_952_);
v___x_959_ = lean_box(0);
v_isShared_960_ = v_isSharedCheck_964_;
goto v_resetjp_958_;
}
v_resetjp_958_:
{
lean_object* v___x_962_; 
if (v_isShared_960_ == 0)
{
v___x_962_ = v___x_959_;
goto v_reusejp_961_;
}
else
{
lean_object* v_reuseFailAlloc_963_; 
v_reuseFailAlloc_963_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_963_, 0, v_a_957_);
v___x_962_ = v_reuseFailAlloc_963_;
goto v_reusejp_961_;
}
v_reusejp_961_:
{
return v___x_962_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__7_spec__10_spec__13___boxed(lean_object* v_as_965_, lean_object* v_sz_966_, lean_object* v_i_967_, lean_object* v_b_968_, lean_object* v___y_969_){
_start:
{
size_t v_sz_boxed_970_; size_t v_i_boxed_971_; lean_object* v_res_972_; 
v_sz_boxed_970_ = lean_unbox_usize(v_sz_966_);
lean_dec(v_sz_966_);
v_i_boxed_971_ = lean_unbox_usize(v_i_967_);
lean_dec(v_i_967_);
v_res_972_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__7_spec__10_spec__13(v_as_965_, v_sz_boxed_970_, v_i_boxed_971_, v_b_968_);
lean_dec_ref(v_as_965_);
return v_res_972_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__7_spec__10(lean_object* v_init_973_, lean_object* v_n_974_, lean_object* v_b_975_){
_start:
{
if (lean_obj_tag(v_n_974_) == 0)
{
lean_object* v_cs_977_; lean_object* v___x_978_; lean_object* v___x_979_; size_t v_sz_980_; size_t v___x_981_; lean_object* v___x_982_; 
v_cs_977_ = lean_ctor_get(v_n_974_, 0);
v___x_978_ = lean_box(0);
v___x_979_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_979_, 0, v___x_978_);
lean_ctor_set(v___x_979_, 1, v_b_975_);
v_sz_980_ = lean_array_size(v_cs_977_);
v___x_981_ = ((size_t)0ULL);
v___x_982_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__7_spec__10_spec__12(v_init_973_, v_cs_977_, v_sz_980_, v___x_981_, v___x_979_);
if (lean_obj_tag(v___x_982_) == 0)
{
lean_object* v_a_983_; lean_object* v___x_985_; uint8_t v_isShared_986_; uint8_t v_isSharedCheck_997_; 
v_a_983_ = lean_ctor_get(v___x_982_, 0);
v_isSharedCheck_997_ = !lean_is_exclusive(v___x_982_);
if (v_isSharedCheck_997_ == 0)
{
v___x_985_ = v___x_982_;
v_isShared_986_ = v_isSharedCheck_997_;
goto v_resetjp_984_;
}
else
{
lean_inc(v_a_983_);
lean_dec(v___x_982_);
v___x_985_ = lean_box(0);
v_isShared_986_ = v_isSharedCheck_997_;
goto v_resetjp_984_;
}
v_resetjp_984_:
{
lean_object* v_fst_987_; 
v_fst_987_ = lean_ctor_get(v_a_983_, 0);
if (lean_obj_tag(v_fst_987_) == 0)
{
lean_object* v_snd_988_; lean_object* v___x_989_; lean_object* v___x_991_; 
v_snd_988_ = lean_ctor_get(v_a_983_, 1);
lean_inc(v_snd_988_);
lean_dec(v_a_983_);
v___x_989_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_989_, 0, v_snd_988_);
if (v_isShared_986_ == 0)
{
lean_ctor_set(v___x_985_, 0, v___x_989_);
v___x_991_ = v___x_985_;
goto v_reusejp_990_;
}
else
{
lean_object* v_reuseFailAlloc_992_; 
v_reuseFailAlloc_992_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_992_, 0, v___x_989_);
v___x_991_ = v_reuseFailAlloc_992_;
goto v_reusejp_990_;
}
v_reusejp_990_:
{
return v___x_991_;
}
}
else
{
lean_object* v_val_993_; lean_object* v___x_995_; 
lean_inc_ref(v_fst_987_);
lean_dec(v_a_983_);
v_val_993_ = lean_ctor_get(v_fst_987_, 0);
lean_inc(v_val_993_);
lean_dec_ref_known(v_fst_987_, 1);
if (v_isShared_986_ == 0)
{
lean_ctor_set(v___x_985_, 0, v_val_993_);
v___x_995_ = v___x_985_;
goto v_reusejp_994_;
}
else
{
lean_object* v_reuseFailAlloc_996_; 
v_reuseFailAlloc_996_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_996_, 0, v_val_993_);
v___x_995_ = v_reuseFailAlloc_996_;
goto v_reusejp_994_;
}
v_reusejp_994_:
{
return v___x_995_;
}
}
}
}
else
{
lean_object* v_a_998_; lean_object* v___x_1000_; uint8_t v_isShared_1001_; uint8_t v_isSharedCheck_1005_; 
v_a_998_ = lean_ctor_get(v___x_982_, 0);
v_isSharedCheck_1005_ = !lean_is_exclusive(v___x_982_);
if (v_isSharedCheck_1005_ == 0)
{
v___x_1000_ = v___x_982_;
v_isShared_1001_ = v_isSharedCheck_1005_;
goto v_resetjp_999_;
}
else
{
lean_inc(v_a_998_);
lean_dec(v___x_982_);
v___x_1000_ = lean_box(0);
v_isShared_1001_ = v_isSharedCheck_1005_;
goto v_resetjp_999_;
}
v_resetjp_999_:
{
lean_object* v___x_1003_; 
if (v_isShared_1001_ == 0)
{
v___x_1003_ = v___x_1000_;
goto v_reusejp_1002_;
}
else
{
lean_object* v_reuseFailAlloc_1004_; 
v_reuseFailAlloc_1004_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1004_, 0, v_a_998_);
v___x_1003_ = v_reuseFailAlloc_1004_;
goto v_reusejp_1002_;
}
v_reusejp_1002_:
{
return v___x_1003_;
}
}
}
}
else
{
lean_object* v_vs_1006_; lean_object* v___x_1007_; lean_object* v___x_1008_; size_t v_sz_1009_; size_t v___x_1010_; lean_object* v___x_1011_; 
v_vs_1006_ = lean_ctor_get(v_n_974_, 0);
v___x_1007_ = lean_box(0);
v___x_1008_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1008_, 0, v___x_1007_);
lean_ctor_set(v___x_1008_, 1, v_b_975_);
v_sz_1009_ = lean_array_size(v_vs_1006_);
v___x_1010_ = ((size_t)0ULL);
v___x_1011_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__7_spec__10_spec__13(v_vs_1006_, v_sz_1009_, v___x_1010_, v___x_1008_);
if (lean_obj_tag(v___x_1011_) == 0)
{
lean_object* v_a_1012_; lean_object* v___x_1014_; uint8_t v_isShared_1015_; uint8_t v_isSharedCheck_1026_; 
v_a_1012_ = lean_ctor_get(v___x_1011_, 0);
v_isSharedCheck_1026_ = !lean_is_exclusive(v___x_1011_);
if (v_isSharedCheck_1026_ == 0)
{
v___x_1014_ = v___x_1011_;
v_isShared_1015_ = v_isSharedCheck_1026_;
goto v_resetjp_1013_;
}
else
{
lean_inc(v_a_1012_);
lean_dec(v___x_1011_);
v___x_1014_ = lean_box(0);
v_isShared_1015_ = v_isSharedCheck_1026_;
goto v_resetjp_1013_;
}
v_resetjp_1013_:
{
lean_object* v_fst_1016_; 
v_fst_1016_ = lean_ctor_get(v_a_1012_, 0);
if (lean_obj_tag(v_fst_1016_) == 0)
{
lean_object* v_snd_1017_; lean_object* v___x_1018_; lean_object* v___x_1020_; 
v_snd_1017_ = lean_ctor_get(v_a_1012_, 1);
lean_inc(v_snd_1017_);
lean_dec(v_a_1012_);
v___x_1018_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1018_, 0, v_snd_1017_);
if (v_isShared_1015_ == 0)
{
lean_ctor_set(v___x_1014_, 0, v___x_1018_);
v___x_1020_ = v___x_1014_;
goto v_reusejp_1019_;
}
else
{
lean_object* v_reuseFailAlloc_1021_; 
v_reuseFailAlloc_1021_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1021_, 0, v___x_1018_);
v___x_1020_ = v_reuseFailAlloc_1021_;
goto v_reusejp_1019_;
}
v_reusejp_1019_:
{
return v___x_1020_;
}
}
else
{
lean_object* v_val_1022_; lean_object* v___x_1024_; 
lean_inc_ref(v_fst_1016_);
lean_dec(v_a_1012_);
v_val_1022_ = lean_ctor_get(v_fst_1016_, 0);
lean_inc(v_val_1022_);
lean_dec_ref_known(v_fst_1016_, 1);
if (v_isShared_1015_ == 0)
{
lean_ctor_set(v___x_1014_, 0, v_val_1022_);
v___x_1024_ = v___x_1014_;
goto v_reusejp_1023_;
}
else
{
lean_object* v_reuseFailAlloc_1025_; 
v_reuseFailAlloc_1025_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1025_, 0, v_val_1022_);
v___x_1024_ = v_reuseFailAlloc_1025_;
goto v_reusejp_1023_;
}
v_reusejp_1023_:
{
return v___x_1024_;
}
}
}
}
else
{
lean_object* v_a_1027_; lean_object* v___x_1029_; uint8_t v_isShared_1030_; uint8_t v_isSharedCheck_1034_; 
v_a_1027_ = lean_ctor_get(v___x_1011_, 0);
v_isSharedCheck_1034_ = !lean_is_exclusive(v___x_1011_);
if (v_isSharedCheck_1034_ == 0)
{
v___x_1029_ = v___x_1011_;
v_isShared_1030_ = v_isSharedCheck_1034_;
goto v_resetjp_1028_;
}
else
{
lean_inc(v_a_1027_);
lean_dec(v___x_1011_);
v___x_1029_ = lean_box(0);
v_isShared_1030_ = v_isSharedCheck_1034_;
goto v_resetjp_1028_;
}
v_resetjp_1028_:
{
lean_object* v___x_1032_; 
if (v_isShared_1030_ == 0)
{
v___x_1032_ = v___x_1029_;
goto v_reusejp_1031_;
}
else
{
lean_object* v_reuseFailAlloc_1033_; 
v_reuseFailAlloc_1033_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1033_, 0, v_a_1027_);
v___x_1032_ = v_reuseFailAlloc_1033_;
goto v_reusejp_1031_;
}
v_reusejp_1031_:
{
return v___x_1032_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__7_spec__10_spec__12(lean_object* v_init_1035_, lean_object* v_as_1036_, size_t v_sz_1037_, size_t v_i_1038_, lean_object* v_b_1039_){
_start:
{
uint8_t v___x_1041_; 
v___x_1041_ = lean_usize_dec_lt(v_i_1038_, v_sz_1037_);
if (v___x_1041_ == 0)
{
lean_object* v___x_1042_; 
v___x_1042_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1042_, 0, v_b_1039_);
return v___x_1042_;
}
else
{
lean_object* v_snd_1043_; lean_object* v___x_1045_; uint8_t v_isShared_1046_; uint8_t v_isSharedCheck_1077_; 
v_snd_1043_ = lean_ctor_get(v_b_1039_, 1);
v_isSharedCheck_1077_ = !lean_is_exclusive(v_b_1039_);
if (v_isSharedCheck_1077_ == 0)
{
lean_object* v_unused_1078_; 
v_unused_1078_ = lean_ctor_get(v_b_1039_, 0);
lean_dec(v_unused_1078_);
v___x_1045_ = v_b_1039_;
v_isShared_1046_ = v_isSharedCheck_1077_;
goto v_resetjp_1044_;
}
else
{
lean_inc(v_snd_1043_);
lean_dec(v_b_1039_);
v___x_1045_ = lean_box(0);
v_isShared_1046_ = v_isSharedCheck_1077_;
goto v_resetjp_1044_;
}
v_resetjp_1044_:
{
lean_object* v___x_1047_; lean_object* v_a_1048_; lean_object* v___x_1049_; 
v___x_1047_ = lean_box(0);
v_a_1048_ = lean_array_uget_borrowed(v_as_1036_, v_i_1038_);
lean_inc(v_snd_1043_);
v___x_1049_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__7_spec__10(v_init_1035_, v_a_1048_, v_snd_1043_);
if (lean_obj_tag(v___x_1049_) == 0)
{
lean_object* v_a_1050_; lean_object* v___x_1052_; uint8_t v_isShared_1053_; uint8_t v_isSharedCheck_1068_; 
v_a_1050_ = lean_ctor_get(v___x_1049_, 0);
v_isSharedCheck_1068_ = !lean_is_exclusive(v___x_1049_);
if (v_isSharedCheck_1068_ == 0)
{
v___x_1052_ = v___x_1049_;
v_isShared_1053_ = v_isSharedCheck_1068_;
goto v_resetjp_1051_;
}
else
{
lean_inc(v_a_1050_);
lean_dec(v___x_1049_);
v___x_1052_ = lean_box(0);
v_isShared_1053_ = v_isSharedCheck_1068_;
goto v_resetjp_1051_;
}
v_resetjp_1051_:
{
if (lean_obj_tag(v_a_1050_) == 0)
{
lean_object* v___x_1054_; lean_object* v___x_1056_; 
v___x_1054_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1054_, 0, v_a_1050_);
if (v_isShared_1046_ == 0)
{
lean_ctor_set(v___x_1045_, 0, v___x_1054_);
v___x_1056_ = v___x_1045_;
goto v_reusejp_1055_;
}
else
{
lean_object* v_reuseFailAlloc_1060_; 
v_reuseFailAlloc_1060_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1060_, 0, v___x_1054_);
lean_ctor_set(v_reuseFailAlloc_1060_, 1, v_snd_1043_);
v___x_1056_ = v_reuseFailAlloc_1060_;
goto v_reusejp_1055_;
}
v_reusejp_1055_:
{
lean_object* v___x_1058_; 
if (v_isShared_1053_ == 0)
{
lean_ctor_set(v___x_1052_, 0, v___x_1056_);
v___x_1058_ = v___x_1052_;
goto v_reusejp_1057_;
}
else
{
lean_object* v_reuseFailAlloc_1059_; 
v_reuseFailAlloc_1059_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1059_, 0, v___x_1056_);
v___x_1058_ = v_reuseFailAlloc_1059_;
goto v_reusejp_1057_;
}
v_reusejp_1057_:
{
return v___x_1058_;
}
}
}
else
{
lean_object* v_a_1061_; lean_object* v___x_1063_; 
lean_del_object(v___x_1052_);
lean_dec(v_snd_1043_);
v_a_1061_ = lean_ctor_get(v_a_1050_, 0);
lean_inc(v_a_1061_);
lean_dec_ref_known(v_a_1050_, 1);
if (v_isShared_1046_ == 0)
{
lean_ctor_set(v___x_1045_, 1, v_a_1061_);
lean_ctor_set(v___x_1045_, 0, v___x_1047_);
v___x_1063_ = v___x_1045_;
goto v_reusejp_1062_;
}
else
{
lean_object* v_reuseFailAlloc_1067_; 
v_reuseFailAlloc_1067_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1067_, 0, v___x_1047_);
lean_ctor_set(v_reuseFailAlloc_1067_, 1, v_a_1061_);
v___x_1063_ = v_reuseFailAlloc_1067_;
goto v_reusejp_1062_;
}
v_reusejp_1062_:
{
size_t v___x_1064_; size_t v___x_1065_; 
v___x_1064_ = ((size_t)1ULL);
v___x_1065_ = lean_usize_add(v_i_1038_, v___x_1064_);
v_i_1038_ = v___x_1065_;
v_b_1039_ = v___x_1063_;
goto _start;
}
}
}
}
else
{
lean_object* v_a_1069_; lean_object* v___x_1071_; uint8_t v_isShared_1072_; uint8_t v_isSharedCheck_1076_; 
lean_del_object(v___x_1045_);
lean_dec(v_snd_1043_);
v_a_1069_ = lean_ctor_get(v___x_1049_, 0);
v_isSharedCheck_1076_ = !lean_is_exclusive(v___x_1049_);
if (v_isSharedCheck_1076_ == 0)
{
v___x_1071_ = v___x_1049_;
v_isShared_1072_ = v_isSharedCheck_1076_;
goto v_resetjp_1070_;
}
else
{
lean_inc(v_a_1069_);
lean_dec(v___x_1049_);
v___x_1071_ = lean_box(0);
v_isShared_1072_ = v_isSharedCheck_1076_;
goto v_resetjp_1070_;
}
v_resetjp_1070_:
{
lean_object* v___x_1074_; 
if (v_isShared_1072_ == 0)
{
v___x_1074_ = v___x_1071_;
goto v_reusejp_1073_;
}
else
{
lean_object* v_reuseFailAlloc_1075_; 
v_reuseFailAlloc_1075_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1075_, 0, v_a_1069_);
v___x_1074_ = v_reuseFailAlloc_1075_;
goto v_reusejp_1073_;
}
v_reusejp_1073_:
{
return v___x_1074_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__7_spec__10_spec__12___boxed(lean_object* v_init_1079_, lean_object* v_as_1080_, lean_object* v_sz_1081_, lean_object* v_i_1082_, lean_object* v_b_1083_, lean_object* v___y_1084_){
_start:
{
size_t v_sz_boxed_1085_; size_t v_i_boxed_1086_; lean_object* v_res_1087_; 
v_sz_boxed_1085_ = lean_unbox_usize(v_sz_1081_);
lean_dec(v_sz_1081_);
v_i_boxed_1086_ = lean_unbox_usize(v_i_1082_);
lean_dec(v_i_1082_);
v_res_1087_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__7_spec__10_spec__12(v_init_1079_, v_as_1080_, v_sz_boxed_1085_, v_i_boxed_1086_, v_b_1083_);
lean_dec_ref(v_as_1080_);
return v_res_1087_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__7_spec__10___boxed(lean_object* v_init_1088_, lean_object* v_n_1089_, lean_object* v_b_1090_, lean_object* v___y_1091_){
_start:
{
lean_object* v_res_1092_; 
v_res_1092_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__7_spec__10(v_init_1088_, v_n_1089_, v_b_1090_);
lean_dec_ref(v_n_1089_);
return v_res_1092_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__7_spec__11_spec__15(lean_object* v_as_1096_, size_t v_sz_1097_, size_t v_i_1098_, lean_object* v_b_1099_){
_start:
{
uint8_t v___x_1101_; 
v___x_1101_ = lean_usize_dec_lt(v_i_1098_, v_sz_1097_);
if (v___x_1101_ == 0)
{
lean_object* v___x_1102_; 
v___x_1102_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1102_, 0, v_b_1099_);
return v___x_1102_;
}
else
{
uint8_t v___x_1103_; lean_object* v_a_1104_; lean_object* v___x_1105_; lean_object* v___x_1106_; 
lean_dec_ref(v_b_1099_);
v___x_1103_ = 0;
v_a_1104_ = lean_array_uget_borrowed(v_as_1096_, v_i_1098_);
lean_inc(v_a_1104_);
v___x_1105_ = l_Lean_Message_toString(v_a_1104_, v___x_1103_);
v___x_1106_ = l_IO_eprintln___at___00main_spec__6(v___x_1105_);
if (lean_obj_tag(v___x_1106_) == 0)
{
lean_object* v___x_1107_; size_t v___x_1108_; size_t v___x_1109_; 
lean_dec_ref_known(v___x_1106_, 1);
v___x_1107_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__7_spec__11_spec__15___closed__0));
v___x_1108_ = ((size_t)1ULL);
v___x_1109_ = lean_usize_add(v_i_1098_, v___x_1108_);
v_i_1098_ = v___x_1109_;
v_b_1099_ = v___x_1107_;
goto _start;
}
else
{
lean_object* v_a_1111_; lean_object* v___x_1113_; uint8_t v_isShared_1114_; uint8_t v_isSharedCheck_1118_; 
v_a_1111_ = lean_ctor_get(v___x_1106_, 0);
v_isSharedCheck_1118_ = !lean_is_exclusive(v___x_1106_);
if (v_isSharedCheck_1118_ == 0)
{
v___x_1113_ = v___x_1106_;
v_isShared_1114_ = v_isSharedCheck_1118_;
goto v_resetjp_1112_;
}
else
{
lean_inc(v_a_1111_);
lean_dec(v___x_1106_);
v___x_1113_ = lean_box(0);
v_isShared_1114_ = v_isSharedCheck_1118_;
goto v_resetjp_1112_;
}
v_resetjp_1112_:
{
lean_object* v___x_1116_; 
if (v_isShared_1114_ == 0)
{
v___x_1116_ = v___x_1113_;
goto v_reusejp_1115_;
}
else
{
lean_object* v_reuseFailAlloc_1117_; 
v_reuseFailAlloc_1117_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1117_, 0, v_a_1111_);
v___x_1116_ = v_reuseFailAlloc_1117_;
goto v_reusejp_1115_;
}
v_reusejp_1115_:
{
return v___x_1116_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__7_spec__11_spec__15___boxed(lean_object* v_as_1119_, lean_object* v_sz_1120_, lean_object* v_i_1121_, lean_object* v_b_1122_, lean_object* v___y_1123_){
_start:
{
size_t v_sz_boxed_1124_; size_t v_i_boxed_1125_; lean_object* v_res_1126_; 
v_sz_boxed_1124_ = lean_unbox_usize(v_sz_1120_);
lean_dec(v_sz_1120_);
v_i_boxed_1125_ = lean_unbox_usize(v_i_1121_);
lean_dec(v_i_1121_);
v_res_1126_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__7_spec__11_spec__15(v_as_1119_, v_sz_boxed_1124_, v_i_boxed_1125_, v_b_1122_);
lean_dec_ref(v_as_1119_);
return v_res_1126_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__7_spec__11(lean_object* v_as_1127_, size_t v_sz_1128_, size_t v_i_1129_, lean_object* v_b_1130_){
_start:
{
uint8_t v___x_1132_; 
v___x_1132_ = lean_usize_dec_lt(v_i_1129_, v_sz_1128_);
if (v___x_1132_ == 0)
{
lean_object* v___x_1133_; 
v___x_1133_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1133_, 0, v_b_1130_);
return v___x_1133_;
}
else
{
uint8_t v___x_1134_; lean_object* v_a_1135_; lean_object* v___x_1136_; lean_object* v___x_1137_; 
lean_dec_ref(v_b_1130_);
v___x_1134_ = 0;
v_a_1135_ = lean_array_uget_borrowed(v_as_1127_, v_i_1129_);
lean_inc(v_a_1135_);
v___x_1136_ = l_Lean_Message_toString(v_a_1135_, v___x_1134_);
v___x_1137_ = l_IO_eprintln___at___00main_spec__6(v___x_1136_);
if (lean_obj_tag(v___x_1137_) == 0)
{
lean_object* v___x_1138_; size_t v___x_1139_; size_t v___x_1140_; lean_object* v___x_1141_; 
lean_dec_ref_known(v___x_1137_, 1);
v___x_1138_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__7_spec__11_spec__15___closed__0));
v___x_1139_ = ((size_t)1ULL);
v___x_1140_ = lean_usize_add(v_i_1129_, v___x_1139_);
v___x_1141_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__7_spec__11_spec__15(v_as_1127_, v_sz_1128_, v___x_1140_, v___x_1138_);
return v___x_1141_;
}
else
{
lean_object* v_a_1142_; lean_object* v___x_1144_; uint8_t v_isShared_1145_; uint8_t v_isSharedCheck_1149_; 
v_a_1142_ = lean_ctor_get(v___x_1137_, 0);
v_isSharedCheck_1149_ = !lean_is_exclusive(v___x_1137_);
if (v_isSharedCheck_1149_ == 0)
{
v___x_1144_ = v___x_1137_;
v_isShared_1145_ = v_isSharedCheck_1149_;
goto v_resetjp_1143_;
}
else
{
lean_inc(v_a_1142_);
lean_dec(v___x_1137_);
v___x_1144_ = lean_box(0);
v_isShared_1145_ = v_isSharedCheck_1149_;
goto v_resetjp_1143_;
}
v_resetjp_1143_:
{
lean_object* v___x_1147_; 
if (v_isShared_1145_ == 0)
{
v___x_1147_ = v___x_1144_;
goto v_reusejp_1146_;
}
else
{
lean_object* v_reuseFailAlloc_1148_; 
v_reuseFailAlloc_1148_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1148_, 0, v_a_1142_);
v___x_1147_ = v_reuseFailAlloc_1148_;
goto v_reusejp_1146_;
}
v_reusejp_1146_:
{
return v___x_1147_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__7_spec__11___boxed(lean_object* v_as_1150_, lean_object* v_sz_1151_, lean_object* v_i_1152_, lean_object* v_b_1153_, lean_object* v___y_1154_){
_start:
{
size_t v_sz_boxed_1155_; size_t v_i_boxed_1156_; lean_object* v_res_1157_; 
v_sz_boxed_1155_ = lean_unbox_usize(v_sz_1151_);
lean_dec(v_sz_1151_);
v_i_boxed_1156_ = lean_unbox_usize(v_i_1152_);
lean_dec(v_i_1152_);
v_res_1157_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__7_spec__11(v_as_1150_, v_sz_boxed_1155_, v_i_boxed_1156_, v_b_1153_);
lean_dec_ref(v_as_1150_);
return v_res_1157_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00main_spec__7(lean_object* v_t_1158_, lean_object* v_init_1159_){
_start:
{
lean_object* v_root_1161_; lean_object* v_tail_1162_; lean_object* v___x_1163_; 
v_root_1161_ = lean_ctor_get(v_t_1158_, 0);
v_tail_1162_ = lean_ctor_get(v_t_1158_, 1);
v___x_1163_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__7_spec__10(v_init_1159_, v_root_1161_, v_init_1159_);
if (lean_obj_tag(v___x_1163_) == 0)
{
lean_object* v_a_1164_; lean_object* v___x_1166_; uint8_t v_isShared_1167_; uint8_t v_isSharedCheck_1200_; 
v_a_1164_ = lean_ctor_get(v___x_1163_, 0);
v_isSharedCheck_1200_ = !lean_is_exclusive(v___x_1163_);
if (v_isSharedCheck_1200_ == 0)
{
v___x_1166_ = v___x_1163_;
v_isShared_1167_ = v_isSharedCheck_1200_;
goto v_resetjp_1165_;
}
else
{
lean_inc(v_a_1164_);
lean_dec(v___x_1163_);
v___x_1166_ = lean_box(0);
v_isShared_1167_ = v_isSharedCheck_1200_;
goto v_resetjp_1165_;
}
v_resetjp_1165_:
{
if (lean_obj_tag(v_a_1164_) == 0)
{
lean_object* v_a_1168_; lean_object* v___x_1170_; 
v_a_1168_ = lean_ctor_get(v_a_1164_, 0);
lean_inc(v_a_1168_);
lean_dec_ref_known(v_a_1164_, 1);
if (v_isShared_1167_ == 0)
{
lean_ctor_set(v___x_1166_, 0, v_a_1168_);
v___x_1170_ = v___x_1166_;
goto v_reusejp_1169_;
}
else
{
lean_object* v_reuseFailAlloc_1171_; 
v_reuseFailAlloc_1171_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1171_, 0, v_a_1168_);
v___x_1170_ = v_reuseFailAlloc_1171_;
goto v_reusejp_1169_;
}
v_reusejp_1169_:
{
return v___x_1170_;
}
}
else
{
lean_object* v_a_1172_; lean_object* v___x_1173_; lean_object* v___x_1174_; size_t v_sz_1175_; size_t v___x_1176_; lean_object* v___x_1177_; 
lean_del_object(v___x_1166_);
v_a_1172_ = lean_ctor_get(v_a_1164_, 0);
lean_inc(v_a_1172_);
lean_dec_ref_known(v_a_1164_, 1);
v___x_1173_ = lean_box(0);
v___x_1174_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1174_, 0, v___x_1173_);
lean_ctor_set(v___x_1174_, 1, v_a_1172_);
v_sz_1175_ = lean_array_size(v_tail_1162_);
v___x_1176_ = ((size_t)0ULL);
v___x_1177_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__7_spec__11(v_tail_1162_, v_sz_1175_, v___x_1176_, v___x_1174_);
if (lean_obj_tag(v___x_1177_) == 0)
{
lean_object* v_a_1178_; lean_object* v___x_1180_; uint8_t v_isShared_1181_; uint8_t v_isSharedCheck_1191_; 
v_a_1178_ = lean_ctor_get(v___x_1177_, 0);
v_isSharedCheck_1191_ = !lean_is_exclusive(v___x_1177_);
if (v_isSharedCheck_1191_ == 0)
{
v___x_1180_ = v___x_1177_;
v_isShared_1181_ = v_isSharedCheck_1191_;
goto v_resetjp_1179_;
}
else
{
lean_inc(v_a_1178_);
lean_dec(v___x_1177_);
v___x_1180_ = lean_box(0);
v_isShared_1181_ = v_isSharedCheck_1191_;
goto v_resetjp_1179_;
}
v_resetjp_1179_:
{
lean_object* v_fst_1182_; 
v_fst_1182_ = lean_ctor_get(v_a_1178_, 0);
if (lean_obj_tag(v_fst_1182_) == 0)
{
lean_object* v_snd_1183_; lean_object* v___x_1185_; 
v_snd_1183_ = lean_ctor_get(v_a_1178_, 1);
lean_inc(v_snd_1183_);
lean_dec(v_a_1178_);
if (v_isShared_1181_ == 0)
{
lean_ctor_set(v___x_1180_, 0, v_snd_1183_);
v___x_1185_ = v___x_1180_;
goto v_reusejp_1184_;
}
else
{
lean_object* v_reuseFailAlloc_1186_; 
v_reuseFailAlloc_1186_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1186_, 0, v_snd_1183_);
v___x_1185_ = v_reuseFailAlloc_1186_;
goto v_reusejp_1184_;
}
v_reusejp_1184_:
{
return v___x_1185_;
}
}
else
{
lean_object* v_val_1187_; lean_object* v___x_1189_; 
lean_inc_ref(v_fst_1182_);
lean_dec(v_a_1178_);
v_val_1187_ = lean_ctor_get(v_fst_1182_, 0);
lean_inc(v_val_1187_);
lean_dec_ref_known(v_fst_1182_, 1);
if (v_isShared_1181_ == 0)
{
lean_ctor_set(v___x_1180_, 0, v_val_1187_);
v___x_1189_ = v___x_1180_;
goto v_reusejp_1188_;
}
else
{
lean_object* v_reuseFailAlloc_1190_; 
v_reuseFailAlloc_1190_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1190_, 0, v_val_1187_);
v___x_1189_ = v_reuseFailAlloc_1190_;
goto v_reusejp_1188_;
}
v_reusejp_1188_:
{
return v___x_1189_;
}
}
}
}
else
{
lean_object* v_a_1192_; lean_object* v___x_1194_; uint8_t v_isShared_1195_; uint8_t v_isSharedCheck_1199_; 
v_a_1192_ = lean_ctor_get(v___x_1177_, 0);
v_isSharedCheck_1199_ = !lean_is_exclusive(v___x_1177_);
if (v_isSharedCheck_1199_ == 0)
{
v___x_1194_ = v___x_1177_;
v_isShared_1195_ = v_isSharedCheck_1199_;
goto v_resetjp_1193_;
}
else
{
lean_inc(v_a_1192_);
lean_dec(v___x_1177_);
v___x_1194_ = lean_box(0);
v_isShared_1195_ = v_isSharedCheck_1199_;
goto v_resetjp_1193_;
}
v_resetjp_1193_:
{
lean_object* v___x_1197_; 
if (v_isShared_1195_ == 0)
{
v___x_1197_ = v___x_1194_;
goto v_reusejp_1196_;
}
else
{
lean_object* v_reuseFailAlloc_1198_; 
v_reuseFailAlloc_1198_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1198_, 0, v_a_1192_);
v___x_1197_ = v_reuseFailAlloc_1198_;
goto v_reusejp_1196_;
}
v_reusejp_1196_:
{
return v___x_1197_;
}
}
}
}
}
}
else
{
lean_object* v_a_1201_; lean_object* v___x_1203_; uint8_t v_isShared_1204_; uint8_t v_isSharedCheck_1208_; 
v_a_1201_ = lean_ctor_get(v___x_1163_, 0);
v_isSharedCheck_1208_ = !lean_is_exclusive(v___x_1163_);
if (v_isSharedCheck_1208_ == 0)
{
v___x_1203_ = v___x_1163_;
v_isShared_1204_ = v_isSharedCheck_1208_;
goto v_resetjp_1202_;
}
else
{
lean_inc(v_a_1201_);
lean_dec(v___x_1163_);
v___x_1203_ = lean_box(0);
v_isShared_1204_ = v_isSharedCheck_1208_;
goto v_resetjp_1202_;
}
v_resetjp_1202_:
{
lean_object* v___x_1206_; 
if (v_isShared_1204_ == 0)
{
v___x_1206_ = v___x_1203_;
goto v_reusejp_1205_;
}
else
{
lean_object* v_reuseFailAlloc_1207_; 
v_reuseFailAlloc_1207_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1207_, 0, v_a_1201_);
v___x_1206_ = v_reuseFailAlloc_1207_;
goto v_reusejp_1205_;
}
v_reusejp_1205_:
{
return v___x_1206_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00main_spec__7___boxed(lean_object* v_t_1209_, lean_object* v_init_1210_, lean_object* v___y_1211_){
_start:
{
lean_object* v_res_1212_; 
v_res_1212_ = l_Lean_PersistentArray_forIn___at___00main_spec__7(v_t_1209_, v_init_1210_);
lean_dec_ref(v_t_1209_);
return v_res_1212_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00main_spec__13_spec__29(lean_object* v_msgData_1213_, uint8_t v_severity_1214_, uint8_t v_isSilent_1215_, lean_object* v___y_1216_, lean_object* v___y_1217_){
_start:
{
lean_object* v_ref_1219_; lean_object* v___x_1220_; 
v_ref_1219_ = lean_ctor_get(v___y_1216_, 2);
v___x_1220_ = l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Compiler_CSimpAttr_0__Lean_Compiler_CSimp_lintComputable_spec__2_spec__3_spec__4(v_ref_1219_, v_msgData_1213_, v_severity_1214_, v_isSilent_1215_, v___y_1216_, v___y_1217_);
return v___x_1220_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00main_spec__13_spec__29___boxed(lean_object* v_msgData_1221_, lean_object* v_severity_1222_, lean_object* v_isSilent_1223_, lean_object* v___y_1224_, lean_object* v___y_1225_, lean_object* v___y_1226_){
_start:
{
uint8_t v_severity_boxed_1227_; uint8_t v_isSilent_boxed_1228_; lean_object* v_res_1229_; 
v_severity_boxed_1227_ = lean_unbox(v_severity_1222_);
v_isSilent_boxed_1228_ = lean_unbox(v_isSilent_1223_);
v_res_1229_ = l_Lean_log___at___00Lean_logError___at___00main_spec__13_spec__29(v_msgData_1221_, v_severity_boxed_1227_, v_isSilent_boxed_1228_, v___y_1224_, v___y_1225_);
lean_dec(v___y_1225_);
lean_dec_ref(v___y_1224_);
return v_res_1229_;
}
}
LEAN_EXPORT lean_object* l_Lean_logError___at___00main_spec__13(lean_object* v_msgData_1230_, lean_object* v___y_1231_, lean_object* v___y_1232_){
_start:
{
uint8_t v___x_1234_; uint8_t v___x_1235_; lean_object* v___x_1236_; 
v___x_1234_ = 2;
v___x_1235_ = 0;
v___x_1236_ = l_Lean_log___at___00Lean_logError___at___00main_spec__13_spec__29(v_msgData_1230_, v___x_1234_, v___x_1235_, v___y_1231_, v___y_1232_);
return v___x_1236_;
}
}
LEAN_EXPORT lean_object* l_Lean_logError___at___00main_spec__13___boxed(lean_object* v_msgData_1237_, lean_object* v___y_1238_, lean_object* v___y_1239_, lean_object* v___y_1240_){
_start:
{
lean_object* v_res_1241_; 
v_res_1241_ = l_Lean_logError___at___00main_spec__13(v_msgData_1237_, v___y_1238_, v___y_1239_);
lean_dec(v___y_1239_);
lean_dec_ref(v___y_1238_);
return v_res_1241_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__20___redArg___lam__0(lean_object* v_x_1242_, lean_object* v_x_1243_){
_start:
{
lean_object* v_fst_1244_; lean_object* v_fst_1245_; lean_object* v_fst_1246_; lean_object* v_fst_1247_; lean_object* v___x_1248_; lean_object* v___x_1249_; uint8_t v___x_1250_; 
v_fst_1244_ = lean_ctor_get(v_x_1242_, 0);
v_fst_1245_ = lean_ctor_get(v_x_1243_, 0);
v_fst_1246_ = lean_ctor_get(v_fst_1244_, 0);
v_fst_1247_ = lean_ctor_get(v_fst_1245_, 0);
v___x_1248_ = lean_unsigned_to_nat(1u);
v___x_1249_ = lean_nat_add(v_fst_1246_, v___x_1248_);
v___x_1250_ = lean_nat_dec_le(v___x_1249_, v_fst_1247_);
lean_dec(v___x_1249_);
return v___x_1250_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__20___redArg___lam__0___boxed(lean_object* v_x_1251_, lean_object* v_x_1252_){
_start:
{
uint8_t v_res_1253_; lean_object* v_r_1254_; 
v_res_1253_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__20___redArg___lam__0(v_x_1251_, v_x_1252_);
lean_dec_ref(v_x_1252_);
lean_dec_ref(v_x_1251_);
v_r_1254_ = lean_box(v_res_1253_);
return v_r_1254_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__20_spec__30___redArg(lean_object* v_hi_1255_, lean_object* v_pivot_1256_, lean_object* v_as_1257_, lean_object* v_i_1258_, lean_object* v_k_1259_){
_start:
{
uint8_t v___x_1260_; 
v___x_1260_ = lean_nat_dec_lt(v_k_1259_, v_hi_1255_);
if (v___x_1260_ == 0)
{
lean_object* v___x_1261_; lean_object* v___x_1262_; 
lean_dec(v_k_1259_);
v___x_1261_ = lean_array_fswap(v_as_1257_, v_i_1258_, v_hi_1255_);
v___x_1262_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1262_, 0, v_i_1258_);
lean_ctor_set(v___x_1262_, 1, v___x_1261_);
return v___x_1262_;
}
else
{
lean_object* v___x_1263_; lean_object* v_fst_1264_; lean_object* v_fst_1265_; lean_object* v_fst_1266_; lean_object* v_fst_1267_; lean_object* v___x_1268_; lean_object* v___x_1269_; uint8_t v___x_1270_; 
v___x_1263_ = lean_array_fget_borrowed(v_as_1257_, v_k_1259_);
v_fst_1264_ = lean_ctor_get(v___x_1263_, 0);
v_fst_1265_ = lean_ctor_get(v_pivot_1256_, 0);
v_fst_1266_ = lean_ctor_get(v_fst_1264_, 0);
v_fst_1267_ = lean_ctor_get(v_fst_1265_, 0);
v___x_1268_ = lean_unsigned_to_nat(1u);
v___x_1269_ = lean_nat_add(v_fst_1266_, v___x_1268_);
v___x_1270_ = lean_nat_dec_le(v___x_1269_, v_fst_1267_);
lean_dec(v___x_1269_);
if (v___x_1270_ == 0)
{
lean_object* v___x_1271_; 
v___x_1271_ = lean_nat_add(v_k_1259_, v___x_1268_);
lean_dec(v_k_1259_);
v_k_1259_ = v___x_1271_;
goto _start;
}
else
{
lean_object* v___x_1273_; lean_object* v___x_1274_; lean_object* v___x_1275_; 
v___x_1273_ = lean_array_fswap(v_as_1257_, v_i_1258_, v_k_1259_);
v___x_1274_ = lean_nat_add(v_i_1258_, v___x_1268_);
lean_dec(v_i_1258_);
v___x_1275_ = lean_nat_add(v_k_1259_, v___x_1268_);
lean_dec(v_k_1259_);
v_as_1257_ = v___x_1273_;
v_i_1258_ = v___x_1274_;
v_k_1259_ = v___x_1275_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__20_spec__30___redArg___boxed(lean_object* v_hi_1277_, lean_object* v_pivot_1278_, lean_object* v_as_1279_, lean_object* v_i_1280_, lean_object* v_k_1281_){
_start:
{
lean_object* v_res_1282_; 
v_res_1282_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__20_spec__30___redArg(v_hi_1277_, v_pivot_1278_, v_as_1279_, v_i_1280_, v_k_1281_);
lean_dec_ref(v_pivot_1278_);
lean_dec(v_hi_1277_);
return v_res_1282_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__20___redArg(lean_object* v_n_1283_, lean_object* v_as_1284_, lean_object* v_lo_1285_, lean_object* v_hi_1286_){
_start:
{
lean_object* v___y_1288_; uint8_t v___x_1298_; 
v___x_1298_ = lean_nat_dec_lt(v_lo_1285_, v_hi_1286_);
if (v___x_1298_ == 0)
{
lean_dec(v_lo_1285_);
return v_as_1284_;
}
else
{
lean_object* v___x_1299_; lean_object* v___x_1300_; lean_object* v_mid_1301_; lean_object* v___y_1303_; lean_object* v___y_1309_; lean_object* v___x_1314_; lean_object* v___x_1315_; uint8_t v___x_1316_; 
v___x_1299_ = lean_nat_add(v_lo_1285_, v_hi_1286_);
v___x_1300_ = lean_unsigned_to_nat(1u);
v_mid_1301_ = lean_nat_shiftr(v___x_1299_, v___x_1300_);
lean_dec(v___x_1299_);
v___x_1314_ = lean_array_fget_borrowed(v_as_1284_, v_mid_1301_);
v___x_1315_ = lean_array_fget_borrowed(v_as_1284_, v_lo_1285_);
v___x_1316_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__20___redArg___lam__0(v___x_1314_, v___x_1315_);
if (v___x_1316_ == 0)
{
v___y_1309_ = v_as_1284_;
goto v___jp_1308_;
}
else
{
lean_object* v___x_1317_; 
v___x_1317_ = lean_array_fswap(v_as_1284_, v_lo_1285_, v_mid_1301_);
v___y_1309_ = v___x_1317_;
goto v___jp_1308_;
}
v___jp_1302_:
{
lean_object* v___x_1304_; lean_object* v___x_1305_; uint8_t v___x_1306_; 
v___x_1304_ = lean_array_fget_borrowed(v___y_1303_, v_mid_1301_);
v___x_1305_ = lean_array_fget_borrowed(v___y_1303_, v_hi_1286_);
v___x_1306_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__20___redArg___lam__0(v___x_1304_, v___x_1305_);
if (v___x_1306_ == 0)
{
lean_dec(v_mid_1301_);
v___y_1288_ = v___y_1303_;
goto v___jp_1287_;
}
else
{
lean_object* v___x_1307_; 
v___x_1307_ = lean_array_fswap(v___y_1303_, v_mid_1301_, v_hi_1286_);
lean_dec(v_mid_1301_);
v___y_1288_ = v___x_1307_;
goto v___jp_1287_;
}
}
v___jp_1308_:
{
lean_object* v___x_1310_; lean_object* v___x_1311_; uint8_t v___x_1312_; 
v___x_1310_ = lean_array_fget_borrowed(v___y_1309_, v_hi_1286_);
v___x_1311_ = lean_array_fget_borrowed(v___y_1309_, v_lo_1285_);
v___x_1312_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__20___redArg___lam__0(v___x_1310_, v___x_1311_);
if (v___x_1312_ == 0)
{
v___y_1303_ = v___y_1309_;
goto v___jp_1302_;
}
else
{
lean_object* v___x_1313_; 
v___x_1313_ = lean_array_fswap(v___y_1309_, v_lo_1285_, v_hi_1286_);
v___y_1303_ = v___x_1313_;
goto v___jp_1302_;
}
}
}
v___jp_1287_:
{
lean_object* v_pivot_1289_; lean_object* v___x_1290_; lean_object* v_fst_1291_; lean_object* v_snd_1292_; uint8_t v___x_1293_; 
v_pivot_1289_ = lean_array_fget(v___y_1288_, v_hi_1286_);
lean_inc_n(v_lo_1285_, 2);
v___x_1290_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__20_spec__30___redArg(v_hi_1286_, v_pivot_1289_, v___y_1288_, v_lo_1285_, v_lo_1285_);
lean_dec(v_pivot_1289_);
v_fst_1291_ = lean_ctor_get(v___x_1290_, 0);
lean_inc(v_fst_1291_);
v_snd_1292_ = lean_ctor_get(v___x_1290_, 1);
lean_inc(v_snd_1292_);
lean_dec_ref(v___x_1290_);
v___x_1293_ = lean_nat_dec_le(v_hi_1286_, v_fst_1291_);
if (v___x_1293_ == 0)
{
lean_object* v___x_1294_; lean_object* v___x_1295_; lean_object* v___x_1296_; 
v___x_1294_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__20___redArg(v_n_1283_, v_snd_1292_, v_lo_1285_, v_fst_1291_);
v___x_1295_ = lean_unsigned_to_nat(1u);
v___x_1296_ = lean_nat_add(v_fst_1291_, v___x_1295_);
lean_dec(v_fst_1291_);
v_as_1284_ = v___x_1294_;
v_lo_1285_ = v___x_1296_;
goto _start;
}
else
{
lean_dec(v_fst_1291_);
lean_dec(v_lo_1285_);
return v_snd_1292_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__20___redArg___boxed(lean_object* v_n_1318_, lean_object* v_as_1319_, lean_object* v_lo_1320_, lean_object* v_hi_1321_){
_start:
{
lean_object* v_res_1322_; 
v_res_1322_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__20___redArg(v_n_1318_, v_as_1319_, v_lo_1320_, v_hi_1321_);
lean_dec(v_hi_1321_);
lean_dec(v_n_1318_);
return v_res_1322_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get_x3f___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__14(lean_object* v_opts_1323_, lean_object* v_opt_1324_){
_start:
{
lean_object* v_name_1325_; lean_object* v_map_1326_; lean_object* v___x_1327_; 
v_name_1325_ = lean_ctor_get(v_opt_1324_, 0);
v_map_1326_ = lean_ctor_get(v_opts_1323_, 0);
v___x_1327_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1326_, v_name_1325_);
if (lean_obj_tag(v___x_1327_) == 0)
{
lean_object* v___x_1328_; 
v___x_1328_ = lean_box(0);
return v___x_1328_;
}
else
{
lean_object* v_val_1329_; lean_object* v___x_1331_; uint8_t v_isShared_1332_; uint8_t v_isSharedCheck_1338_; 
v_val_1329_ = lean_ctor_get(v___x_1327_, 0);
v_isSharedCheck_1338_ = !lean_is_exclusive(v___x_1327_);
if (v_isSharedCheck_1338_ == 0)
{
v___x_1331_ = v___x_1327_;
v_isShared_1332_ = v_isSharedCheck_1338_;
goto v_resetjp_1330_;
}
else
{
lean_inc(v_val_1329_);
lean_dec(v___x_1327_);
v___x_1331_ = lean_box(0);
v_isShared_1332_ = v_isSharedCheck_1338_;
goto v_resetjp_1330_;
}
v_resetjp_1330_:
{
if (lean_obj_tag(v_val_1329_) == 0)
{
lean_object* v_v_1333_; lean_object* v___x_1335_; 
v_v_1333_ = lean_ctor_get(v_val_1329_, 0);
lean_inc_ref(v_v_1333_);
lean_dec_ref_known(v_val_1329_, 1);
if (v_isShared_1332_ == 0)
{
lean_ctor_set(v___x_1331_, 0, v_v_1333_);
v___x_1335_ = v___x_1331_;
goto v_reusejp_1334_;
}
else
{
lean_object* v_reuseFailAlloc_1336_; 
v_reuseFailAlloc_1336_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1336_, 0, v_v_1333_);
v___x_1335_ = v_reuseFailAlloc_1336_;
goto v_reusejp_1334_;
}
v_reusejp_1334_:
{
return v___x_1335_;
}
}
else
{
lean_object* v___x_1337_; 
lean_del_object(v___x_1331_);
lean_dec(v_val_1329_);
v___x_1337_ = lean_box(0);
return v___x_1337_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get_x3f___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__14___boxed(lean_object* v_opts_1339_, lean_object* v_opt_1340_){
_start:
{
lean_object* v_res_1341_; 
v_res_1341_ = l_Lean_Option_get_x3f___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__14(v_opts_1339_, v_opt_1340_);
lean_dec_ref(v_opt_1340_);
lean_dec_ref(v_opts_1339_);
return v_res_1341_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__16_spec__20___redArg(lean_object* v_a_1342_, lean_object* v_fallback_1343_, lean_object* v_x_1344_){
_start:
{
if (lean_obj_tag(v_x_1344_) == 0)
{
lean_inc(v_fallback_1343_);
return v_fallback_1343_;
}
else
{
lean_object* v_key_1345_; lean_object* v_value_1346_; lean_object* v_tail_1347_; lean_object* v_fst_1348_; lean_object* v_snd_1349_; lean_object* v_fst_1350_; lean_object* v_snd_1351_; uint8_t v_decide_1352_; 
v_key_1345_ = lean_ctor_get(v_x_1344_, 0);
v_value_1346_ = lean_ctor_get(v_x_1344_, 1);
v_tail_1347_ = lean_ctor_get(v_x_1344_, 2);
v_fst_1348_ = lean_ctor_get(v_key_1345_, 0);
v_snd_1349_ = lean_ctor_get(v_key_1345_, 1);
v_fst_1350_ = lean_ctor_get(v_a_1342_, 0);
v_snd_1351_ = lean_ctor_get(v_a_1342_, 1);
v_decide_1352_ = lean_nat_dec_eq(v_fst_1348_, v_fst_1350_);
if (v_decide_1352_ == 0)
{
v_x_1344_ = v_tail_1347_;
goto _start;
}
else
{
uint8_t v_decide_1354_; 
v_decide_1354_ = lean_nat_dec_eq(v_snd_1349_, v_snd_1351_);
if (v_decide_1354_ == 0)
{
v_x_1344_ = v_tail_1347_;
goto _start;
}
else
{
lean_inc(v_value_1346_);
return v_value_1346_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__16_spec__20___redArg___boxed(lean_object* v_a_1356_, lean_object* v_fallback_1357_, lean_object* v_x_1358_){
_start:
{
lean_object* v_res_1359_; 
v_res_1359_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__16_spec__20___redArg(v_a_1356_, v_fallback_1357_, v_x_1358_);
lean_dec(v_x_1358_);
lean_dec(v_fallback_1357_);
lean_dec_ref(v_a_1356_);
return v_res_1359_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__16___redArg(lean_object* v_m_1360_, lean_object* v_a_1361_, lean_object* v_fallback_1362_){
_start:
{
lean_object* v_buckets_1363_; lean_object* v_fst_1364_; lean_object* v_snd_1365_; lean_object* v___x_1366_; uint64_t v___x_1367_; uint64_t v___x_1368_; uint64_t v___x_1369_; uint64_t v___x_1370_; uint64_t v___x_1371_; uint64_t v_fold_1372_; uint64_t v___x_1373_; uint64_t v___x_1374_; uint64_t v___x_1375_; size_t v___x_1376_; size_t v___x_1377_; size_t v___x_1378_; size_t v___x_1379_; size_t v___x_1380_; lean_object* v___x_1381_; lean_object* v___x_1382_; 
v_buckets_1363_ = lean_ctor_get(v_m_1360_, 1);
v_fst_1364_ = lean_ctor_get(v_a_1361_, 0);
v_snd_1365_ = lean_ctor_get(v_a_1361_, 1);
v___x_1366_ = lean_array_get_size(v_buckets_1363_);
v___x_1367_ = l_String_instHashableRaw_hash(v_fst_1364_);
v___x_1368_ = l_String_instHashableRaw_hash(v_snd_1365_);
v___x_1369_ = lean_uint64_mix_hash(v___x_1367_, v___x_1368_);
v___x_1370_ = 32ULL;
v___x_1371_ = lean_uint64_shift_right(v___x_1369_, v___x_1370_);
v_fold_1372_ = lean_uint64_xor(v___x_1369_, v___x_1371_);
v___x_1373_ = 16ULL;
v___x_1374_ = lean_uint64_shift_right(v_fold_1372_, v___x_1373_);
v___x_1375_ = lean_uint64_xor(v_fold_1372_, v___x_1374_);
v___x_1376_ = lean_uint64_to_usize(v___x_1375_);
v___x_1377_ = lean_usize_of_nat(v___x_1366_);
v___x_1378_ = ((size_t)1ULL);
v___x_1379_ = lean_usize_sub(v___x_1377_, v___x_1378_);
v___x_1380_ = lean_usize_land(v___x_1376_, v___x_1379_);
v___x_1381_ = lean_array_uget_borrowed(v_buckets_1363_, v___x_1380_);
v___x_1382_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__16_spec__20___redArg(v_a_1361_, v_fallback_1362_, v___x_1381_);
return v___x_1382_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__16___redArg___boxed(lean_object* v_m_1383_, lean_object* v_a_1384_, lean_object* v_fallback_1385_){
_start:
{
lean_object* v_res_1386_; 
v_res_1386_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__16___redArg(v_m_1383_, v_a_1384_, v_fallback_1385_);
lean_dec(v_fallback_1385_);
lean_dec_ref(v_a_1384_);
lean_dec_ref(v_m_1383_);
return v_res_1386_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__17_spec__22___redArg(lean_object* v_a_1387_, lean_object* v_x_1388_){
_start:
{
if (lean_obj_tag(v_x_1388_) == 0)
{
uint8_t v___x_1389_; 
v___x_1389_ = 0;
return v___x_1389_;
}
else
{
lean_object* v_key_1390_; lean_object* v_tail_1391_; lean_object* v_fst_1392_; lean_object* v_snd_1393_; lean_object* v_fst_1394_; lean_object* v_snd_1395_; uint8_t v_decide_1396_; 
v_key_1390_ = lean_ctor_get(v_x_1388_, 0);
v_tail_1391_ = lean_ctor_get(v_x_1388_, 2);
v_fst_1392_ = lean_ctor_get(v_key_1390_, 0);
v_snd_1393_ = lean_ctor_get(v_key_1390_, 1);
v_fst_1394_ = lean_ctor_get(v_a_1387_, 0);
v_snd_1395_ = lean_ctor_get(v_a_1387_, 1);
v_decide_1396_ = lean_nat_dec_eq(v_fst_1392_, v_fst_1394_);
if (v_decide_1396_ == 0)
{
v_x_1388_ = v_tail_1391_;
goto _start;
}
else
{
uint8_t v_decide_1398_; 
v_decide_1398_ = lean_nat_dec_eq(v_snd_1393_, v_snd_1395_);
if (v_decide_1398_ == 0)
{
v_x_1388_ = v_tail_1391_;
goto _start;
}
else
{
return v_decide_1398_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__17_spec__22___redArg___boxed(lean_object* v_a_1400_, lean_object* v_x_1401_){
_start:
{
uint8_t v_res_1402_; lean_object* v_r_1403_; 
v_res_1402_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__17_spec__22___redArg(v_a_1400_, v_x_1401_);
lean_dec(v_x_1401_);
lean_dec_ref(v_a_1400_);
v_r_1403_ = lean_box(v_res_1402_);
return v_r_1403_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__17_spec__24___redArg(lean_object* v_a_1404_, lean_object* v_b_1405_, lean_object* v_x_1406_){
_start:
{
if (lean_obj_tag(v_x_1406_) == 0)
{
lean_dec(v_b_1405_);
lean_dec_ref(v_a_1404_);
return v_x_1406_;
}
else
{
lean_object* v_key_1407_; lean_object* v_value_1408_; lean_object* v_tail_1409_; lean_object* v___x_1411_; uint8_t v_isShared_1412_; uint8_t v_isSharedCheck_1425_; 
v_key_1407_ = lean_ctor_get(v_x_1406_, 0);
v_value_1408_ = lean_ctor_get(v_x_1406_, 1);
v_tail_1409_ = lean_ctor_get(v_x_1406_, 2);
v_isSharedCheck_1425_ = !lean_is_exclusive(v_x_1406_);
if (v_isSharedCheck_1425_ == 0)
{
v___x_1411_ = v_x_1406_;
v_isShared_1412_ = v_isSharedCheck_1425_;
goto v_resetjp_1410_;
}
else
{
lean_inc(v_tail_1409_);
lean_inc(v_value_1408_);
lean_inc(v_key_1407_);
lean_dec(v_x_1406_);
v___x_1411_ = lean_box(0);
v_isShared_1412_ = v_isSharedCheck_1425_;
goto v_resetjp_1410_;
}
v_resetjp_1410_:
{
lean_object* v_fst_1418_; lean_object* v_snd_1419_; lean_object* v_fst_1420_; lean_object* v_snd_1421_; uint8_t v_decide_1422_; 
v_fst_1418_ = lean_ctor_get(v_key_1407_, 0);
v_snd_1419_ = lean_ctor_get(v_key_1407_, 1);
v_fst_1420_ = lean_ctor_get(v_a_1404_, 0);
v_snd_1421_ = lean_ctor_get(v_a_1404_, 1);
v_decide_1422_ = lean_nat_dec_eq(v_fst_1418_, v_fst_1420_);
if (v_decide_1422_ == 0)
{
goto v___jp_1413_;
}
else
{
uint8_t v_decide_1423_; 
v_decide_1423_ = lean_nat_dec_eq(v_snd_1419_, v_snd_1421_);
if (v_decide_1423_ == 0)
{
goto v___jp_1413_;
}
else
{
lean_object* v___x_1424_; 
lean_del_object(v___x_1411_);
lean_dec(v_value_1408_);
lean_dec(v_key_1407_);
v___x_1424_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1424_, 0, v_a_1404_);
lean_ctor_set(v___x_1424_, 1, v_b_1405_);
lean_ctor_set(v___x_1424_, 2, v_tail_1409_);
return v___x_1424_;
}
}
v___jp_1413_:
{
lean_object* v___x_1414_; lean_object* v___x_1416_; 
v___x_1414_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__17_spec__24___redArg(v_a_1404_, v_b_1405_, v_tail_1409_);
if (v_isShared_1412_ == 0)
{
lean_ctor_set(v___x_1411_, 2, v___x_1414_);
v___x_1416_ = v___x_1411_;
goto v_reusejp_1415_;
}
else
{
lean_object* v_reuseFailAlloc_1417_; 
v_reuseFailAlloc_1417_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1417_, 0, v_key_1407_);
lean_ctor_set(v_reuseFailAlloc_1417_, 1, v_value_1408_);
lean_ctor_set(v_reuseFailAlloc_1417_, 2, v___x_1414_);
v___x_1416_ = v_reuseFailAlloc_1417_;
goto v_reusejp_1415_;
}
v_reusejp_1415_:
{
return v___x_1416_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__17_spec__23_spec__34_spec__43___redArg(lean_object* v_x_1426_, lean_object* v_x_1427_){
_start:
{
if (lean_obj_tag(v_x_1427_) == 0)
{
return v_x_1426_;
}
else
{
lean_object* v_key_1428_; lean_object* v_value_1429_; lean_object* v_tail_1430_; lean_object* v___x_1432_; uint8_t v_isShared_1433_; uint8_t v_isSharedCheck_1457_; 
v_key_1428_ = lean_ctor_get(v_x_1427_, 0);
v_value_1429_ = lean_ctor_get(v_x_1427_, 1);
v_tail_1430_ = lean_ctor_get(v_x_1427_, 2);
v_isSharedCheck_1457_ = !lean_is_exclusive(v_x_1427_);
if (v_isSharedCheck_1457_ == 0)
{
v___x_1432_ = v_x_1427_;
v_isShared_1433_ = v_isSharedCheck_1457_;
goto v_resetjp_1431_;
}
else
{
lean_inc(v_tail_1430_);
lean_inc(v_value_1429_);
lean_inc(v_key_1428_);
lean_dec(v_x_1427_);
v___x_1432_ = lean_box(0);
v_isShared_1433_ = v_isSharedCheck_1457_;
goto v_resetjp_1431_;
}
v_resetjp_1431_:
{
lean_object* v_fst_1434_; lean_object* v_snd_1435_; lean_object* v___x_1436_; uint64_t v___x_1437_; uint64_t v___x_1438_; uint64_t v___x_1439_; uint64_t v___x_1440_; uint64_t v___x_1441_; uint64_t v_fold_1442_; uint64_t v___x_1443_; uint64_t v___x_1444_; uint64_t v___x_1445_; size_t v___x_1446_; size_t v___x_1447_; size_t v___x_1448_; size_t v___x_1449_; size_t v___x_1450_; lean_object* v___x_1451_; lean_object* v___x_1453_; 
v_fst_1434_ = lean_ctor_get(v_key_1428_, 0);
v_snd_1435_ = lean_ctor_get(v_key_1428_, 1);
v___x_1436_ = lean_array_get_size(v_x_1426_);
v___x_1437_ = l_String_instHashableRaw_hash(v_fst_1434_);
v___x_1438_ = l_String_instHashableRaw_hash(v_snd_1435_);
v___x_1439_ = lean_uint64_mix_hash(v___x_1437_, v___x_1438_);
v___x_1440_ = 32ULL;
v___x_1441_ = lean_uint64_shift_right(v___x_1439_, v___x_1440_);
v_fold_1442_ = lean_uint64_xor(v___x_1439_, v___x_1441_);
v___x_1443_ = 16ULL;
v___x_1444_ = lean_uint64_shift_right(v_fold_1442_, v___x_1443_);
v___x_1445_ = lean_uint64_xor(v_fold_1442_, v___x_1444_);
v___x_1446_ = lean_uint64_to_usize(v___x_1445_);
v___x_1447_ = lean_usize_of_nat(v___x_1436_);
v___x_1448_ = ((size_t)1ULL);
v___x_1449_ = lean_usize_sub(v___x_1447_, v___x_1448_);
v___x_1450_ = lean_usize_land(v___x_1446_, v___x_1449_);
v___x_1451_ = lean_array_uget_borrowed(v_x_1426_, v___x_1450_);
lean_inc(v___x_1451_);
if (v_isShared_1433_ == 0)
{
lean_ctor_set(v___x_1432_, 2, v___x_1451_);
v___x_1453_ = v___x_1432_;
goto v_reusejp_1452_;
}
else
{
lean_object* v_reuseFailAlloc_1456_; 
v_reuseFailAlloc_1456_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1456_, 0, v_key_1428_);
lean_ctor_set(v_reuseFailAlloc_1456_, 1, v_value_1429_);
lean_ctor_set(v_reuseFailAlloc_1456_, 2, v___x_1451_);
v___x_1453_ = v_reuseFailAlloc_1456_;
goto v_reusejp_1452_;
}
v_reusejp_1452_:
{
lean_object* v___x_1454_; 
v___x_1454_ = lean_array_uset(v_x_1426_, v___x_1450_, v___x_1453_);
v_x_1426_ = v___x_1454_;
v_x_1427_ = v_tail_1430_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__17_spec__23_spec__34___redArg(lean_object* v_i_1458_, lean_object* v_source_1459_, lean_object* v_target_1460_){
_start:
{
lean_object* v___x_1461_; uint8_t v___x_1462_; 
v___x_1461_ = lean_array_get_size(v_source_1459_);
v___x_1462_ = lean_nat_dec_lt(v_i_1458_, v___x_1461_);
if (v___x_1462_ == 0)
{
lean_dec_ref(v_source_1459_);
lean_dec(v_i_1458_);
return v_target_1460_;
}
else
{
lean_object* v_es_1463_; lean_object* v___x_1464_; lean_object* v_source_1465_; lean_object* v_target_1466_; lean_object* v___x_1467_; lean_object* v___x_1468_; 
v_es_1463_ = lean_array_fget(v_source_1459_, v_i_1458_);
v___x_1464_ = lean_box(0);
v_source_1465_ = lean_array_fset(v_source_1459_, v_i_1458_, v___x_1464_);
v_target_1466_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__17_spec__23_spec__34_spec__43___redArg(v_target_1460_, v_es_1463_);
v___x_1467_ = lean_unsigned_to_nat(1u);
v___x_1468_ = lean_nat_add(v_i_1458_, v___x_1467_);
lean_dec(v_i_1458_);
v_i_1458_ = v___x_1468_;
v_source_1459_ = v_source_1465_;
v_target_1460_ = v_target_1466_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__17_spec__23___redArg(lean_object* v_data_1470_){
_start:
{
lean_object* v___x_1471_; lean_object* v___x_1472_; lean_object* v_nbuckets_1473_; lean_object* v___x_1474_; lean_object* v___x_1475_; lean_object* v___x_1476_; lean_object* v___x_1477_; lean_object* v___x_1478_; 
v___x_1471_ = lean_array_get_size(v_data_1470_);
v___x_1472_ = lean_unsigned_to_nat(2u);
v_nbuckets_1473_ = lean_nat_mul(v___x_1471_, v___x_1472_);
v___x_1474_ = lean_unsigned_to_nat(0u);
v___x_1475_ = lean_box(0);
v___x_1476_ = lean_mk_array(v_nbuckets_1473_, v___x_1475_);
v___x_1477_ = lean_array_propagate_mark(v_data_1470_, v___x_1476_);
v___x_1478_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__17_spec__23_spec__34___redArg(v___x_1474_, v_data_1470_, v___x_1477_);
return v___x_1478_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__17___redArg(lean_object* v_m_1479_, lean_object* v_a_1480_, lean_object* v_b_1481_){
_start:
{
lean_object* v_size_1482_; lean_object* v_buckets_1483_; lean_object* v___x_1485_; uint8_t v_isShared_1486_; uint8_t v_isSharedCheck_1530_; 
v_size_1482_ = lean_ctor_get(v_m_1479_, 0);
v_buckets_1483_ = lean_ctor_get(v_m_1479_, 1);
v_isSharedCheck_1530_ = !lean_is_exclusive(v_m_1479_);
if (v_isSharedCheck_1530_ == 0)
{
v___x_1485_ = v_m_1479_;
v_isShared_1486_ = v_isSharedCheck_1530_;
goto v_resetjp_1484_;
}
else
{
lean_inc(v_buckets_1483_);
lean_inc(v_size_1482_);
lean_dec(v_m_1479_);
v___x_1485_ = lean_box(0);
v_isShared_1486_ = v_isSharedCheck_1530_;
goto v_resetjp_1484_;
}
v_resetjp_1484_:
{
lean_object* v_fst_1487_; lean_object* v_snd_1488_; lean_object* v___x_1489_; uint64_t v___x_1490_; uint64_t v___x_1491_; uint64_t v___x_1492_; uint64_t v___x_1493_; uint64_t v___x_1494_; uint64_t v_fold_1495_; uint64_t v___x_1496_; uint64_t v___x_1497_; uint64_t v___x_1498_; size_t v___x_1499_; size_t v___x_1500_; size_t v___x_1501_; size_t v___x_1502_; size_t v___x_1503_; lean_object* v_bkt_1504_; uint8_t v___x_1505_; 
v_fst_1487_ = lean_ctor_get(v_a_1480_, 0);
v_snd_1488_ = lean_ctor_get(v_a_1480_, 1);
v___x_1489_ = lean_array_get_size(v_buckets_1483_);
v___x_1490_ = l_String_instHashableRaw_hash(v_fst_1487_);
v___x_1491_ = l_String_instHashableRaw_hash(v_snd_1488_);
v___x_1492_ = lean_uint64_mix_hash(v___x_1490_, v___x_1491_);
v___x_1493_ = 32ULL;
v___x_1494_ = lean_uint64_shift_right(v___x_1492_, v___x_1493_);
v_fold_1495_ = lean_uint64_xor(v___x_1492_, v___x_1494_);
v___x_1496_ = 16ULL;
v___x_1497_ = lean_uint64_shift_right(v_fold_1495_, v___x_1496_);
v___x_1498_ = lean_uint64_xor(v_fold_1495_, v___x_1497_);
v___x_1499_ = lean_uint64_to_usize(v___x_1498_);
v___x_1500_ = lean_usize_of_nat(v___x_1489_);
v___x_1501_ = ((size_t)1ULL);
v___x_1502_ = lean_usize_sub(v___x_1500_, v___x_1501_);
v___x_1503_ = lean_usize_land(v___x_1499_, v___x_1502_);
v_bkt_1504_ = lean_array_uget_borrowed(v_buckets_1483_, v___x_1503_);
v___x_1505_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__17_spec__22___redArg(v_a_1480_, v_bkt_1504_);
if (v___x_1505_ == 0)
{
lean_object* v___x_1506_; lean_object* v_size_x27_1507_; lean_object* v___x_1508_; lean_object* v_buckets_x27_1509_; lean_object* v___x_1510_; lean_object* v___x_1511_; lean_object* v___x_1512_; lean_object* v___x_1513_; lean_object* v___x_1514_; uint8_t v___x_1515_; 
v___x_1506_ = lean_unsigned_to_nat(1u);
v_size_x27_1507_ = lean_nat_add(v_size_1482_, v___x_1506_);
lean_dec(v_size_1482_);
lean_inc(v_bkt_1504_);
v___x_1508_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1508_, 0, v_a_1480_);
lean_ctor_set(v___x_1508_, 1, v_b_1481_);
lean_ctor_set(v___x_1508_, 2, v_bkt_1504_);
v_buckets_x27_1509_ = lean_array_uset(v_buckets_1483_, v___x_1503_, v___x_1508_);
v___x_1510_ = lean_unsigned_to_nat(4u);
v___x_1511_ = lean_nat_mul(v_size_x27_1507_, v___x_1510_);
v___x_1512_ = lean_unsigned_to_nat(3u);
v___x_1513_ = lean_nat_div(v___x_1511_, v___x_1512_);
lean_dec(v___x_1511_);
v___x_1514_ = lean_array_get_size(v_buckets_x27_1509_);
v___x_1515_ = lean_nat_dec_le(v___x_1513_, v___x_1514_);
lean_dec(v___x_1513_);
if (v___x_1515_ == 0)
{
lean_object* v_val_1516_; lean_object* v___x_1518_; 
v_val_1516_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__17_spec__23___redArg(v_buckets_x27_1509_);
if (v_isShared_1486_ == 0)
{
lean_ctor_set(v___x_1485_, 1, v_val_1516_);
lean_ctor_set(v___x_1485_, 0, v_size_x27_1507_);
v___x_1518_ = v___x_1485_;
goto v_reusejp_1517_;
}
else
{
lean_object* v_reuseFailAlloc_1519_; 
v_reuseFailAlloc_1519_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1519_, 0, v_size_x27_1507_);
lean_ctor_set(v_reuseFailAlloc_1519_, 1, v_val_1516_);
v___x_1518_ = v_reuseFailAlloc_1519_;
goto v_reusejp_1517_;
}
v_reusejp_1517_:
{
return v___x_1518_;
}
}
else
{
lean_object* v___x_1521_; 
if (v_isShared_1486_ == 0)
{
lean_ctor_set(v___x_1485_, 1, v_buckets_x27_1509_);
lean_ctor_set(v___x_1485_, 0, v_size_x27_1507_);
v___x_1521_ = v___x_1485_;
goto v_reusejp_1520_;
}
else
{
lean_object* v_reuseFailAlloc_1522_; 
v_reuseFailAlloc_1522_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1522_, 0, v_size_x27_1507_);
lean_ctor_set(v_reuseFailAlloc_1522_, 1, v_buckets_x27_1509_);
v___x_1521_ = v_reuseFailAlloc_1522_;
goto v_reusejp_1520_;
}
v_reusejp_1520_:
{
return v___x_1521_;
}
}
}
else
{
lean_object* v___x_1523_; lean_object* v_buckets_x27_1524_; lean_object* v___x_1525_; lean_object* v___x_1526_; lean_object* v___x_1528_; 
lean_inc(v_bkt_1504_);
v___x_1523_ = lean_box(0);
v_buckets_x27_1524_ = lean_array_uset(v_buckets_1483_, v___x_1503_, v___x_1523_);
v___x_1525_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__17_spec__24___redArg(v_a_1480_, v_b_1481_, v_bkt_1504_);
v___x_1526_ = lean_array_uset(v_buckets_x27_1524_, v___x_1503_, v___x_1525_);
if (v_isShared_1486_ == 0)
{
lean_ctor_set(v___x_1485_, 1, v___x_1526_);
v___x_1528_ = v___x_1485_;
goto v_reusejp_1527_;
}
else
{
lean_object* v_reuseFailAlloc_1529_; 
v_reuseFailAlloc_1529_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1529_, 0, v_size_1482_);
lean_ctor_set(v_reuseFailAlloc_1529_, 1, v___x_1526_);
v___x_1528_ = v_reuseFailAlloc_1529_;
goto v_reusejp_1527_;
}
v_reusejp_1527_:
{
return v___x_1528_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18_spec__27_spec__41___redArg(uint8_t v___x_1533_, lean_object* v_as_1534_, size_t v_sz_1535_, size_t v_i_1536_, lean_object* v_b_1537_, lean_object* v___y_1538_){
_start:
{
uint8_t v___x_1540_; 
v___x_1540_ = lean_usize_dec_lt(v_i_1536_, v_sz_1535_);
if (v___x_1540_ == 0)
{
lean_object* v___x_1541_; 
v___x_1541_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1541_, 0, v_b_1537_);
return v___x_1541_;
}
else
{
lean_object* v_snd_1542_; lean_object* v___x_1544_; uint8_t v_isShared_1545_; uint8_t v_isSharedCheck_1579_; 
v_snd_1542_ = lean_ctor_get(v_b_1537_, 1);
v_isSharedCheck_1579_ = !lean_is_exclusive(v_b_1537_);
if (v_isSharedCheck_1579_ == 0)
{
lean_object* v_unused_1580_; 
v_unused_1580_ = lean_ctor_get(v_b_1537_, 0);
lean_dec(v_unused_1580_);
v___x_1544_ = v_b_1537_;
v_isShared_1545_ = v_isSharedCheck_1579_;
goto v_resetjp_1543_;
}
else
{
lean_inc(v_snd_1542_);
lean_dec(v_b_1537_);
v___x_1544_ = lean_box(0);
v_isShared_1545_ = v_isSharedCheck_1579_;
goto v_resetjp_1543_;
}
v_resetjp_1543_:
{
lean_object* v_ref_1546_; lean_object* v_a_1547_; lean_object* v_ref_1548_; lean_object* v_msg_1549_; lean_object* v___x_1551_; uint8_t v_isShared_1552_; uint8_t v_isSharedCheck_1578_; 
v_ref_1546_ = lean_ctor_get(v___y_1538_, 2);
v_a_1547_ = lean_array_uget(v_as_1534_, v_i_1536_);
v_ref_1548_ = lean_ctor_get(v_a_1547_, 0);
v_msg_1549_ = lean_ctor_get(v_a_1547_, 1);
v_isSharedCheck_1578_ = !lean_is_exclusive(v_a_1547_);
if (v_isSharedCheck_1578_ == 0)
{
v___x_1551_ = v_a_1547_;
v_isShared_1552_ = v_isSharedCheck_1578_;
goto v_resetjp_1550_;
}
else
{
lean_inc(v_msg_1549_);
lean_inc(v_ref_1548_);
lean_dec(v_a_1547_);
v___x_1551_ = lean_box(0);
v_isShared_1552_ = v_isSharedCheck_1578_;
goto v_resetjp_1550_;
}
v_resetjp_1550_:
{
lean_object* v___x_1553_; lean_object* v___y_1555_; lean_object* v___y_1556_; lean_object* v_ref_1570_; lean_object* v___y_1572_; lean_object* v___x_1575_; 
v___x_1553_ = lean_box(0);
v_ref_1570_ = l_Lean_replaceRef(v_ref_1548_, v_ref_1546_);
lean_dec(v_ref_1548_);
v___x_1575_ = l_Lean_Syntax_getPos_x3f(v_ref_1570_, v___x_1533_);
if (lean_obj_tag(v___x_1575_) == 0)
{
lean_object* v___x_1576_; 
v___x_1576_ = lean_unsigned_to_nat(0u);
v___y_1572_ = v___x_1576_;
goto v___jp_1571_;
}
else
{
lean_object* v_val_1577_; 
v_val_1577_ = lean_ctor_get(v___x_1575_, 0);
lean_inc(v_val_1577_);
lean_dec_ref_known(v___x_1575_, 1);
v___y_1572_ = v_val_1577_;
goto v___jp_1571_;
}
v___jp_1554_:
{
lean_object* v___x_1558_; 
if (v_isShared_1545_ == 0)
{
lean_ctor_set(v___x_1544_, 1, v___y_1556_);
lean_ctor_set(v___x_1544_, 0, v___y_1555_);
v___x_1558_ = v___x_1544_;
goto v_reusejp_1557_;
}
else
{
lean_object* v_reuseFailAlloc_1569_; 
v_reuseFailAlloc_1569_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1569_, 0, v___y_1555_);
lean_ctor_set(v_reuseFailAlloc_1569_, 1, v___y_1556_);
v___x_1558_ = v_reuseFailAlloc_1569_;
goto v_reusejp_1557_;
}
v_reusejp_1557_:
{
lean_object* v___x_1559_; lean_object* v___x_1560_; lean_object* v___x_1561_; lean_object* v_pos2traces_1562_; lean_object* v___x_1564_; 
v___x_1559_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18_spec__27_spec__41___redArg___closed__0));
v___x_1560_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__16___redArg(v_snd_1542_, v___x_1558_, v___x_1559_);
v___x_1561_ = lean_array_push(v___x_1560_, v_msg_1549_);
v_pos2traces_1562_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__17___redArg(v_snd_1542_, v___x_1558_, v___x_1561_);
if (v_isShared_1552_ == 0)
{
lean_ctor_set(v___x_1551_, 1, v_pos2traces_1562_);
lean_ctor_set(v___x_1551_, 0, v___x_1553_);
v___x_1564_ = v___x_1551_;
goto v_reusejp_1563_;
}
else
{
lean_object* v_reuseFailAlloc_1568_; 
v_reuseFailAlloc_1568_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1568_, 0, v___x_1553_);
lean_ctor_set(v_reuseFailAlloc_1568_, 1, v_pos2traces_1562_);
v___x_1564_ = v_reuseFailAlloc_1568_;
goto v_reusejp_1563_;
}
v_reusejp_1563_:
{
size_t v___x_1565_; size_t v___x_1566_; 
v___x_1565_ = ((size_t)1ULL);
v___x_1566_ = lean_usize_add(v_i_1536_, v___x_1565_);
v_i_1536_ = v___x_1566_;
v_b_1537_ = v___x_1564_;
goto _start;
}
}
}
v___jp_1571_:
{
lean_object* v___x_1573_; 
v___x_1573_ = l_Lean_Syntax_getTailPos_x3f(v_ref_1570_, v___x_1533_);
lean_dec(v_ref_1570_);
if (lean_obj_tag(v___x_1573_) == 0)
{
lean_inc(v___y_1572_);
v___y_1555_ = v___y_1572_;
v___y_1556_ = v___y_1572_;
goto v___jp_1554_;
}
else
{
lean_object* v_val_1574_; 
v_val_1574_ = lean_ctor_get(v___x_1573_, 0);
lean_inc(v_val_1574_);
lean_dec_ref_known(v___x_1573_, 1);
v___y_1555_ = v___y_1572_;
v___y_1556_ = v_val_1574_;
goto v___jp_1554_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18_spec__27_spec__41___redArg___boxed(lean_object* v___x_1581_, lean_object* v_as_1582_, lean_object* v_sz_1583_, lean_object* v_i_1584_, lean_object* v_b_1585_, lean_object* v___y_1586_, lean_object* v___y_1587_){
_start:
{
uint8_t v___x_37031__boxed_1588_; size_t v_sz_boxed_1589_; size_t v_i_boxed_1590_; lean_object* v_res_1591_; 
v___x_37031__boxed_1588_ = lean_unbox(v___x_1581_);
v_sz_boxed_1589_ = lean_unbox_usize(v_sz_1583_);
lean_dec(v_sz_1583_);
v_i_boxed_1590_ = lean_unbox_usize(v_i_1584_);
lean_dec(v_i_1584_);
v_res_1591_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18_spec__27_spec__41___redArg(v___x_37031__boxed_1588_, v_as_1582_, v_sz_boxed_1589_, v_i_boxed_1590_, v_b_1585_, v___y_1586_);
lean_dec_ref(v___y_1586_);
lean_dec_ref(v_as_1582_);
return v_res_1591_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18_spec__27(uint8_t v___x_1592_, lean_object* v_as_1593_, size_t v_sz_1594_, size_t v_i_1595_, lean_object* v_b_1596_, lean_object* v___y_1597_, lean_object* v___y_1598_){
_start:
{
uint8_t v___x_1600_; 
v___x_1600_ = lean_usize_dec_lt(v_i_1595_, v_sz_1594_);
if (v___x_1600_ == 0)
{
lean_object* v___x_1601_; 
v___x_1601_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1601_, 0, v_b_1596_);
return v___x_1601_;
}
else
{
lean_object* v_snd_1602_; lean_object* v___x_1604_; uint8_t v_isShared_1605_; uint8_t v_isSharedCheck_1639_; 
v_snd_1602_ = lean_ctor_get(v_b_1596_, 1);
v_isSharedCheck_1639_ = !lean_is_exclusive(v_b_1596_);
if (v_isSharedCheck_1639_ == 0)
{
lean_object* v_unused_1640_; 
v_unused_1640_ = lean_ctor_get(v_b_1596_, 0);
lean_dec(v_unused_1640_);
v___x_1604_ = v_b_1596_;
v_isShared_1605_ = v_isSharedCheck_1639_;
goto v_resetjp_1603_;
}
else
{
lean_inc(v_snd_1602_);
lean_dec(v_b_1596_);
v___x_1604_ = lean_box(0);
v_isShared_1605_ = v_isSharedCheck_1639_;
goto v_resetjp_1603_;
}
v_resetjp_1603_:
{
lean_object* v_ref_1606_; lean_object* v_a_1607_; lean_object* v_ref_1608_; lean_object* v_msg_1609_; lean_object* v___x_1611_; uint8_t v_isShared_1612_; uint8_t v_isSharedCheck_1638_; 
v_ref_1606_ = lean_ctor_get(v___y_1597_, 2);
v_a_1607_ = lean_array_uget(v_as_1593_, v_i_1595_);
v_ref_1608_ = lean_ctor_get(v_a_1607_, 0);
v_msg_1609_ = lean_ctor_get(v_a_1607_, 1);
v_isSharedCheck_1638_ = !lean_is_exclusive(v_a_1607_);
if (v_isSharedCheck_1638_ == 0)
{
v___x_1611_ = v_a_1607_;
v_isShared_1612_ = v_isSharedCheck_1638_;
goto v_resetjp_1610_;
}
else
{
lean_inc(v_msg_1609_);
lean_inc(v_ref_1608_);
lean_dec(v_a_1607_);
v___x_1611_ = lean_box(0);
v_isShared_1612_ = v_isSharedCheck_1638_;
goto v_resetjp_1610_;
}
v_resetjp_1610_:
{
lean_object* v___x_1613_; lean_object* v___y_1615_; lean_object* v___y_1616_; lean_object* v_ref_1630_; lean_object* v___y_1632_; lean_object* v___x_1635_; 
v___x_1613_ = lean_box(0);
v_ref_1630_ = l_Lean_replaceRef(v_ref_1608_, v_ref_1606_);
lean_dec(v_ref_1608_);
v___x_1635_ = l_Lean_Syntax_getPos_x3f(v_ref_1630_, v___x_1592_);
if (lean_obj_tag(v___x_1635_) == 0)
{
lean_object* v___x_1636_; 
v___x_1636_ = lean_unsigned_to_nat(0u);
v___y_1632_ = v___x_1636_;
goto v___jp_1631_;
}
else
{
lean_object* v_val_1637_; 
v_val_1637_ = lean_ctor_get(v___x_1635_, 0);
lean_inc(v_val_1637_);
lean_dec_ref_known(v___x_1635_, 1);
v___y_1632_ = v_val_1637_;
goto v___jp_1631_;
}
v___jp_1614_:
{
lean_object* v___x_1618_; 
if (v_isShared_1605_ == 0)
{
lean_ctor_set(v___x_1604_, 1, v___y_1616_);
lean_ctor_set(v___x_1604_, 0, v___y_1615_);
v___x_1618_ = v___x_1604_;
goto v_reusejp_1617_;
}
else
{
lean_object* v_reuseFailAlloc_1629_; 
v_reuseFailAlloc_1629_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1629_, 0, v___y_1615_);
lean_ctor_set(v_reuseFailAlloc_1629_, 1, v___y_1616_);
v___x_1618_ = v_reuseFailAlloc_1629_;
goto v_reusejp_1617_;
}
v_reusejp_1617_:
{
lean_object* v___x_1619_; lean_object* v___x_1620_; lean_object* v___x_1621_; lean_object* v_pos2traces_1622_; lean_object* v___x_1624_; 
v___x_1619_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18_spec__27_spec__41___redArg___closed__0));
v___x_1620_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__16___redArg(v_snd_1602_, v___x_1618_, v___x_1619_);
v___x_1621_ = lean_array_push(v___x_1620_, v_msg_1609_);
v_pos2traces_1622_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__17___redArg(v_snd_1602_, v___x_1618_, v___x_1621_);
if (v_isShared_1612_ == 0)
{
lean_ctor_set(v___x_1611_, 1, v_pos2traces_1622_);
lean_ctor_set(v___x_1611_, 0, v___x_1613_);
v___x_1624_ = v___x_1611_;
goto v_reusejp_1623_;
}
else
{
lean_object* v_reuseFailAlloc_1628_; 
v_reuseFailAlloc_1628_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1628_, 0, v___x_1613_);
lean_ctor_set(v_reuseFailAlloc_1628_, 1, v_pos2traces_1622_);
v___x_1624_ = v_reuseFailAlloc_1628_;
goto v_reusejp_1623_;
}
v_reusejp_1623_:
{
size_t v___x_1625_; size_t v___x_1626_; lean_object* v___x_1627_; 
v___x_1625_ = ((size_t)1ULL);
v___x_1626_ = lean_usize_add(v_i_1595_, v___x_1625_);
v___x_1627_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18_spec__27_spec__41___redArg(v___x_1592_, v_as_1593_, v_sz_1594_, v___x_1626_, v___x_1624_, v___y_1597_);
return v___x_1627_;
}
}
}
v___jp_1631_:
{
lean_object* v___x_1633_; 
v___x_1633_ = l_Lean_Syntax_getTailPos_x3f(v_ref_1630_, v___x_1592_);
lean_dec(v_ref_1630_);
if (lean_obj_tag(v___x_1633_) == 0)
{
lean_inc(v___y_1632_);
v___y_1615_ = v___y_1632_;
v___y_1616_ = v___y_1632_;
goto v___jp_1614_;
}
else
{
lean_object* v_val_1634_; 
v_val_1634_ = lean_ctor_get(v___x_1633_, 0);
lean_inc(v_val_1634_);
lean_dec_ref_known(v___x_1633_, 1);
v___y_1615_ = v___y_1632_;
v___y_1616_ = v_val_1634_;
goto v___jp_1614_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18_spec__27___boxed(lean_object* v___x_1641_, lean_object* v_as_1642_, lean_object* v_sz_1643_, lean_object* v_i_1644_, lean_object* v_b_1645_, lean_object* v___y_1646_, lean_object* v___y_1647_, lean_object* v___y_1648_){
_start:
{
uint8_t v___x_37112__boxed_1649_; size_t v_sz_boxed_1650_; size_t v_i_boxed_1651_; lean_object* v_res_1652_; 
v___x_37112__boxed_1649_ = lean_unbox(v___x_1641_);
v_sz_boxed_1650_ = lean_unbox_usize(v_sz_1643_);
lean_dec(v_sz_1643_);
v_i_boxed_1651_ = lean_unbox_usize(v_i_1644_);
lean_dec(v_i_1644_);
v_res_1652_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18_spec__27(v___x_37112__boxed_1649_, v_as_1642_, v_sz_boxed_1650_, v_i_boxed_1651_, v_b_1645_, v___y_1646_, v___y_1647_);
lean_dec(v___y_1647_);
lean_dec_ref(v___y_1646_);
lean_dec_ref(v_as_1642_);
return v_res_1652_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18_spec__26_spec__39_spec__48___redArg(uint8_t v___x_1653_, lean_object* v_as_1654_, size_t v_sz_1655_, size_t v_i_1656_, lean_object* v_b_1657_, lean_object* v___y_1658_){
_start:
{
uint8_t v___x_1660_; 
v___x_1660_ = lean_usize_dec_lt(v_i_1656_, v_sz_1655_);
if (v___x_1660_ == 0)
{
lean_object* v___x_1661_; 
v___x_1661_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1661_, 0, v_b_1657_);
return v___x_1661_;
}
else
{
lean_object* v_snd_1662_; lean_object* v___x_1664_; uint8_t v_isShared_1665_; uint8_t v_isSharedCheck_1699_; 
v_snd_1662_ = lean_ctor_get(v_b_1657_, 1);
v_isSharedCheck_1699_ = !lean_is_exclusive(v_b_1657_);
if (v_isSharedCheck_1699_ == 0)
{
lean_object* v_unused_1700_; 
v_unused_1700_ = lean_ctor_get(v_b_1657_, 0);
lean_dec(v_unused_1700_);
v___x_1664_ = v_b_1657_;
v_isShared_1665_ = v_isSharedCheck_1699_;
goto v_resetjp_1663_;
}
else
{
lean_inc(v_snd_1662_);
lean_dec(v_b_1657_);
v___x_1664_ = lean_box(0);
v_isShared_1665_ = v_isSharedCheck_1699_;
goto v_resetjp_1663_;
}
v_resetjp_1663_:
{
lean_object* v_ref_1666_; lean_object* v_a_1667_; lean_object* v_ref_1668_; lean_object* v_msg_1669_; lean_object* v___x_1671_; uint8_t v_isShared_1672_; uint8_t v_isSharedCheck_1698_; 
v_ref_1666_ = lean_ctor_get(v___y_1658_, 2);
v_a_1667_ = lean_array_uget(v_as_1654_, v_i_1656_);
v_ref_1668_ = lean_ctor_get(v_a_1667_, 0);
v_msg_1669_ = lean_ctor_get(v_a_1667_, 1);
v_isSharedCheck_1698_ = !lean_is_exclusive(v_a_1667_);
if (v_isSharedCheck_1698_ == 0)
{
v___x_1671_ = v_a_1667_;
v_isShared_1672_ = v_isSharedCheck_1698_;
goto v_resetjp_1670_;
}
else
{
lean_inc(v_msg_1669_);
lean_inc(v_ref_1668_);
lean_dec(v_a_1667_);
v___x_1671_ = lean_box(0);
v_isShared_1672_ = v_isSharedCheck_1698_;
goto v_resetjp_1670_;
}
v_resetjp_1670_:
{
lean_object* v___x_1673_; lean_object* v___y_1675_; lean_object* v___y_1676_; lean_object* v_ref_1690_; lean_object* v___y_1692_; lean_object* v___x_1695_; 
v___x_1673_ = lean_box(0);
v_ref_1690_ = l_Lean_replaceRef(v_ref_1668_, v_ref_1666_);
lean_dec(v_ref_1668_);
v___x_1695_ = l_Lean_Syntax_getPos_x3f(v_ref_1690_, v___x_1653_);
if (lean_obj_tag(v___x_1695_) == 0)
{
lean_object* v___x_1696_; 
v___x_1696_ = lean_unsigned_to_nat(0u);
v___y_1692_ = v___x_1696_;
goto v___jp_1691_;
}
else
{
lean_object* v_val_1697_; 
v_val_1697_ = lean_ctor_get(v___x_1695_, 0);
lean_inc(v_val_1697_);
lean_dec_ref_known(v___x_1695_, 1);
v___y_1692_ = v_val_1697_;
goto v___jp_1691_;
}
v___jp_1674_:
{
lean_object* v___x_1678_; 
if (v_isShared_1665_ == 0)
{
lean_ctor_set(v___x_1664_, 1, v___y_1676_);
lean_ctor_set(v___x_1664_, 0, v___y_1675_);
v___x_1678_ = v___x_1664_;
goto v_reusejp_1677_;
}
else
{
lean_object* v_reuseFailAlloc_1689_; 
v_reuseFailAlloc_1689_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1689_, 0, v___y_1675_);
lean_ctor_set(v_reuseFailAlloc_1689_, 1, v___y_1676_);
v___x_1678_ = v_reuseFailAlloc_1689_;
goto v_reusejp_1677_;
}
v_reusejp_1677_:
{
lean_object* v___x_1679_; lean_object* v___x_1680_; lean_object* v___x_1681_; lean_object* v_pos2traces_1682_; lean_object* v___x_1684_; 
v___x_1679_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18_spec__27_spec__41___redArg___closed__0));
v___x_1680_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__16___redArg(v_snd_1662_, v___x_1678_, v___x_1679_);
v___x_1681_ = lean_array_push(v___x_1680_, v_msg_1669_);
v_pos2traces_1682_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__17___redArg(v_snd_1662_, v___x_1678_, v___x_1681_);
if (v_isShared_1672_ == 0)
{
lean_ctor_set(v___x_1671_, 1, v_pos2traces_1682_);
lean_ctor_set(v___x_1671_, 0, v___x_1673_);
v___x_1684_ = v___x_1671_;
goto v_reusejp_1683_;
}
else
{
lean_object* v_reuseFailAlloc_1688_; 
v_reuseFailAlloc_1688_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1688_, 0, v___x_1673_);
lean_ctor_set(v_reuseFailAlloc_1688_, 1, v_pos2traces_1682_);
v___x_1684_ = v_reuseFailAlloc_1688_;
goto v_reusejp_1683_;
}
v_reusejp_1683_:
{
size_t v___x_1685_; size_t v___x_1686_; 
v___x_1685_ = ((size_t)1ULL);
v___x_1686_ = lean_usize_add(v_i_1656_, v___x_1685_);
v_i_1656_ = v___x_1686_;
v_b_1657_ = v___x_1684_;
goto _start;
}
}
}
v___jp_1691_:
{
lean_object* v___x_1693_; 
v___x_1693_ = l_Lean_Syntax_getTailPos_x3f(v_ref_1690_, v___x_1653_);
lean_dec(v_ref_1690_);
if (lean_obj_tag(v___x_1693_) == 0)
{
lean_inc(v___y_1692_);
v___y_1675_ = v___y_1692_;
v___y_1676_ = v___y_1692_;
goto v___jp_1674_;
}
else
{
lean_object* v_val_1694_; 
v_val_1694_ = lean_ctor_get(v___x_1693_, 0);
lean_inc(v_val_1694_);
lean_dec_ref_known(v___x_1693_, 1);
v___y_1675_ = v___y_1692_;
v___y_1676_ = v_val_1694_;
goto v___jp_1674_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18_spec__26_spec__39_spec__48___redArg___boxed(lean_object* v___x_1701_, lean_object* v_as_1702_, lean_object* v_sz_1703_, lean_object* v_i_1704_, lean_object* v_b_1705_, lean_object* v___y_1706_, lean_object* v___y_1707_){
_start:
{
uint8_t v___x_37195__boxed_1708_; size_t v_sz_boxed_1709_; size_t v_i_boxed_1710_; lean_object* v_res_1711_; 
v___x_37195__boxed_1708_ = lean_unbox(v___x_1701_);
v_sz_boxed_1709_ = lean_unbox_usize(v_sz_1703_);
lean_dec(v_sz_1703_);
v_i_boxed_1710_ = lean_unbox_usize(v_i_1704_);
lean_dec(v_i_1704_);
v_res_1711_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18_spec__26_spec__39_spec__48___redArg(v___x_37195__boxed_1708_, v_as_1702_, v_sz_boxed_1709_, v_i_boxed_1710_, v_b_1705_, v___y_1706_);
lean_dec_ref(v___y_1706_);
lean_dec_ref(v_as_1702_);
return v_res_1711_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18_spec__26_spec__39(uint8_t v___x_1712_, lean_object* v_as_1713_, size_t v_sz_1714_, size_t v_i_1715_, lean_object* v_b_1716_, lean_object* v___y_1717_, lean_object* v___y_1718_){
_start:
{
uint8_t v___x_1720_; 
v___x_1720_ = lean_usize_dec_lt(v_i_1715_, v_sz_1714_);
if (v___x_1720_ == 0)
{
lean_object* v___x_1721_; 
v___x_1721_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1721_, 0, v_b_1716_);
return v___x_1721_;
}
else
{
lean_object* v_snd_1722_; lean_object* v___x_1724_; uint8_t v_isShared_1725_; uint8_t v_isSharedCheck_1759_; 
v_snd_1722_ = lean_ctor_get(v_b_1716_, 1);
v_isSharedCheck_1759_ = !lean_is_exclusive(v_b_1716_);
if (v_isSharedCheck_1759_ == 0)
{
lean_object* v_unused_1760_; 
v_unused_1760_ = lean_ctor_get(v_b_1716_, 0);
lean_dec(v_unused_1760_);
v___x_1724_ = v_b_1716_;
v_isShared_1725_ = v_isSharedCheck_1759_;
goto v_resetjp_1723_;
}
else
{
lean_inc(v_snd_1722_);
lean_dec(v_b_1716_);
v___x_1724_ = lean_box(0);
v_isShared_1725_ = v_isSharedCheck_1759_;
goto v_resetjp_1723_;
}
v_resetjp_1723_:
{
lean_object* v_ref_1726_; lean_object* v_a_1727_; lean_object* v_ref_1728_; lean_object* v_msg_1729_; lean_object* v___x_1731_; uint8_t v_isShared_1732_; uint8_t v_isSharedCheck_1758_; 
v_ref_1726_ = lean_ctor_get(v___y_1717_, 2);
v_a_1727_ = lean_array_uget(v_as_1713_, v_i_1715_);
v_ref_1728_ = lean_ctor_get(v_a_1727_, 0);
v_msg_1729_ = lean_ctor_get(v_a_1727_, 1);
v_isSharedCheck_1758_ = !lean_is_exclusive(v_a_1727_);
if (v_isSharedCheck_1758_ == 0)
{
v___x_1731_ = v_a_1727_;
v_isShared_1732_ = v_isSharedCheck_1758_;
goto v_resetjp_1730_;
}
else
{
lean_inc(v_msg_1729_);
lean_inc(v_ref_1728_);
lean_dec(v_a_1727_);
v___x_1731_ = lean_box(0);
v_isShared_1732_ = v_isSharedCheck_1758_;
goto v_resetjp_1730_;
}
v_resetjp_1730_:
{
lean_object* v___x_1733_; lean_object* v___y_1735_; lean_object* v___y_1736_; lean_object* v_ref_1750_; lean_object* v___y_1752_; lean_object* v___x_1755_; 
v___x_1733_ = lean_box(0);
v_ref_1750_ = l_Lean_replaceRef(v_ref_1728_, v_ref_1726_);
lean_dec(v_ref_1728_);
v___x_1755_ = l_Lean_Syntax_getPos_x3f(v_ref_1750_, v___x_1712_);
if (lean_obj_tag(v___x_1755_) == 0)
{
lean_object* v___x_1756_; 
v___x_1756_ = lean_unsigned_to_nat(0u);
v___y_1752_ = v___x_1756_;
goto v___jp_1751_;
}
else
{
lean_object* v_val_1757_; 
v_val_1757_ = lean_ctor_get(v___x_1755_, 0);
lean_inc(v_val_1757_);
lean_dec_ref_known(v___x_1755_, 1);
v___y_1752_ = v_val_1757_;
goto v___jp_1751_;
}
v___jp_1734_:
{
lean_object* v___x_1738_; 
if (v_isShared_1725_ == 0)
{
lean_ctor_set(v___x_1724_, 1, v___y_1736_);
lean_ctor_set(v___x_1724_, 0, v___y_1735_);
v___x_1738_ = v___x_1724_;
goto v_reusejp_1737_;
}
else
{
lean_object* v_reuseFailAlloc_1749_; 
v_reuseFailAlloc_1749_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1749_, 0, v___y_1735_);
lean_ctor_set(v_reuseFailAlloc_1749_, 1, v___y_1736_);
v___x_1738_ = v_reuseFailAlloc_1749_;
goto v_reusejp_1737_;
}
v_reusejp_1737_:
{
lean_object* v___x_1739_; lean_object* v___x_1740_; lean_object* v___x_1741_; lean_object* v_pos2traces_1742_; lean_object* v___x_1744_; 
v___x_1739_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18_spec__27_spec__41___redArg___closed__0));
v___x_1740_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__16___redArg(v_snd_1722_, v___x_1738_, v___x_1739_);
v___x_1741_ = lean_array_push(v___x_1740_, v_msg_1729_);
v_pos2traces_1742_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__17___redArg(v_snd_1722_, v___x_1738_, v___x_1741_);
if (v_isShared_1732_ == 0)
{
lean_ctor_set(v___x_1731_, 1, v_pos2traces_1742_);
lean_ctor_set(v___x_1731_, 0, v___x_1733_);
v___x_1744_ = v___x_1731_;
goto v_reusejp_1743_;
}
else
{
lean_object* v_reuseFailAlloc_1748_; 
v_reuseFailAlloc_1748_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1748_, 0, v___x_1733_);
lean_ctor_set(v_reuseFailAlloc_1748_, 1, v_pos2traces_1742_);
v___x_1744_ = v_reuseFailAlloc_1748_;
goto v_reusejp_1743_;
}
v_reusejp_1743_:
{
size_t v___x_1745_; size_t v___x_1746_; lean_object* v___x_1747_; 
v___x_1745_ = ((size_t)1ULL);
v___x_1746_ = lean_usize_add(v_i_1715_, v___x_1745_);
v___x_1747_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18_spec__26_spec__39_spec__48___redArg(v___x_1712_, v_as_1713_, v_sz_1714_, v___x_1746_, v___x_1744_, v___y_1717_);
return v___x_1747_;
}
}
}
v___jp_1751_:
{
lean_object* v___x_1753_; 
v___x_1753_ = l_Lean_Syntax_getTailPos_x3f(v_ref_1750_, v___x_1712_);
lean_dec(v_ref_1750_);
if (lean_obj_tag(v___x_1753_) == 0)
{
lean_inc(v___y_1752_);
v___y_1735_ = v___y_1752_;
v___y_1736_ = v___y_1752_;
goto v___jp_1734_;
}
else
{
lean_object* v_val_1754_; 
v_val_1754_ = lean_ctor_get(v___x_1753_, 0);
lean_inc(v_val_1754_);
lean_dec_ref_known(v___x_1753_, 1);
v___y_1735_ = v___y_1752_;
v___y_1736_ = v_val_1754_;
goto v___jp_1734_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18_spec__26_spec__39___boxed(lean_object* v___x_1761_, lean_object* v_as_1762_, lean_object* v_sz_1763_, lean_object* v_i_1764_, lean_object* v_b_1765_, lean_object* v___y_1766_, lean_object* v___y_1767_, lean_object* v___y_1768_){
_start:
{
uint8_t v___x_37275__boxed_1769_; size_t v_sz_boxed_1770_; size_t v_i_boxed_1771_; lean_object* v_res_1772_; 
v___x_37275__boxed_1769_ = lean_unbox(v___x_1761_);
v_sz_boxed_1770_ = lean_unbox_usize(v_sz_1763_);
lean_dec(v_sz_1763_);
v_i_boxed_1771_ = lean_unbox_usize(v_i_1764_);
lean_dec(v_i_1764_);
v_res_1772_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18_spec__26_spec__39(v___x_37275__boxed_1769_, v_as_1762_, v_sz_boxed_1770_, v_i_boxed_1771_, v_b_1765_, v___y_1766_, v___y_1767_);
lean_dec(v___y_1767_);
lean_dec_ref(v___y_1766_);
lean_dec_ref(v_as_1762_);
return v_res_1772_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18_spec__26(lean_object* v_init_1773_, uint8_t v___x_1774_, lean_object* v_n_1775_, lean_object* v_b_1776_, lean_object* v___y_1777_, lean_object* v___y_1778_){
_start:
{
if (lean_obj_tag(v_n_1775_) == 0)
{
lean_object* v_cs_1780_; lean_object* v___x_1781_; lean_object* v___x_1782_; size_t v_sz_1783_; size_t v___x_1784_; lean_object* v___x_1785_; 
v_cs_1780_ = lean_ctor_get(v_n_1775_, 0);
v___x_1781_ = lean_box(0);
v___x_1782_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1782_, 0, v___x_1781_);
lean_ctor_set(v___x_1782_, 1, v_b_1776_);
v_sz_1783_ = lean_array_size(v_cs_1780_);
v___x_1784_ = ((size_t)0ULL);
v___x_1785_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18_spec__26_spec__38(v_init_1773_, v___x_1774_, v_cs_1780_, v_sz_1783_, v___x_1784_, v___x_1782_, v___y_1777_, v___y_1778_);
if (lean_obj_tag(v___x_1785_) == 0)
{
lean_object* v_a_1786_; lean_object* v___x_1788_; uint8_t v_isShared_1789_; uint8_t v_isSharedCheck_1800_; 
v_a_1786_ = lean_ctor_get(v___x_1785_, 0);
v_isSharedCheck_1800_ = !lean_is_exclusive(v___x_1785_);
if (v_isSharedCheck_1800_ == 0)
{
v___x_1788_ = v___x_1785_;
v_isShared_1789_ = v_isSharedCheck_1800_;
goto v_resetjp_1787_;
}
else
{
lean_inc(v_a_1786_);
lean_dec(v___x_1785_);
v___x_1788_ = lean_box(0);
v_isShared_1789_ = v_isSharedCheck_1800_;
goto v_resetjp_1787_;
}
v_resetjp_1787_:
{
lean_object* v_fst_1790_; 
v_fst_1790_ = lean_ctor_get(v_a_1786_, 0);
if (lean_obj_tag(v_fst_1790_) == 0)
{
lean_object* v_snd_1791_; lean_object* v___x_1792_; lean_object* v___x_1794_; 
v_snd_1791_ = lean_ctor_get(v_a_1786_, 1);
lean_inc(v_snd_1791_);
lean_dec(v_a_1786_);
v___x_1792_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1792_, 0, v_snd_1791_);
if (v_isShared_1789_ == 0)
{
lean_ctor_set(v___x_1788_, 0, v___x_1792_);
v___x_1794_ = v___x_1788_;
goto v_reusejp_1793_;
}
else
{
lean_object* v_reuseFailAlloc_1795_; 
v_reuseFailAlloc_1795_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1795_, 0, v___x_1792_);
v___x_1794_ = v_reuseFailAlloc_1795_;
goto v_reusejp_1793_;
}
v_reusejp_1793_:
{
return v___x_1794_;
}
}
else
{
lean_object* v_val_1796_; lean_object* v___x_1798_; 
lean_inc_ref(v_fst_1790_);
lean_dec(v_a_1786_);
v_val_1796_ = lean_ctor_get(v_fst_1790_, 0);
lean_inc(v_val_1796_);
lean_dec_ref_known(v_fst_1790_, 1);
if (v_isShared_1789_ == 0)
{
lean_ctor_set(v___x_1788_, 0, v_val_1796_);
v___x_1798_ = v___x_1788_;
goto v_reusejp_1797_;
}
else
{
lean_object* v_reuseFailAlloc_1799_; 
v_reuseFailAlloc_1799_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1799_, 0, v_val_1796_);
v___x_1798_ = v_reuseFailAlloc_1799_;
goto v_reusejp_1797_;
}
v_reusejp_1797_:
{
return v___x_1798_;
}
}
}
}
else
{
lean_object* v_a_1801_; lean_object* v___x_1803_; uint8_t v_isShared_1804_; uint8_t v_isSharedCheck_1808_; 
v_a_1801_ = lean_ctor_get(v___x_1785_, 0);
v_isSharedCheck_1808_ = !lean_is_exclusive(v___x_1785_);
if (v_isSharedCheck_1808_ == 0)
{
v___x_1803_ = v___x_1785_;
v_isShared_1804_ = v_isSharedCheck_1808_;
goto v_resetjp_1802_;
}
else
{
lean_inc(v_a_1801_);
lean_dec(v___x_1785_);
v___x_1803_ = lean_box(0);
v_isShared_1804_ = v_isSharedCheck_1808_;
goto v_resetjp_1802_;
}
v_resetjp_1802_:
{
lean_object* v___x_1806_; 
if (v_isShared_1804_ == 0)
{
v___x_1806_ = v___x_1803_;
goto v_reusejp_1805_;
}
else
{
lean_object* v_reuseFailAlloc_1807_; 
v_reuseFailAlloc_1807_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1807_, 0, v_a_1801_);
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
lean_object* v_vs_1809_; lean_object* v___x_1810_; lean_object* v___x_1811_; size_t v_sz_1812_; size_t v___x_1813_; lean_object* v___x_1814_; 
v_vs_1809_ = lean_ctor_get(v_n_1775_, 0);
v___x_1810_ = lean_box(0);
v___x_1811_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1811_, 0, v___x_1810_);
lean_ctor_set(v___x_1811_, 1, v_b_1776_);
v_sz_1812_ = lean_array_size(v_vs_1809_);
v___x_1813_ = ((size_t)0ULL);
v___x_1814_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18_spec__26_spec__39(v___x_1774_, v_vs_1809_, v_sz_1812_, v___x_1813_, v___x_1811_, v___y_1777_, v___y_1778_);
if (lean_obj_tag(v___x_1814_) == 0)
{
lean_object* v_a_1815_; lean_object* v___x_1817_; uint8_t v_isShared_1818_; uint8_t v_isSharedCheck_1829_; 
v_a_1815_ = lean_ctor_get(v___x_1814_, 0);
v_isSharedCheck_1829_ = !lean_is_exclusive(v___x_1814_);
if (v_isSharedCheck_1829_ == 0)
{
v___x_1817_ = v___x_1814_;
v_isShared_1818_ = v_isSharedCheck_1829_;
goto v_resetjp_1816_;
}
else
{
lean_inc(v_a_1815_);
lean_dec(v___x_1814_);
v___x_1817_ = lean_box(0);
v_isShared_1818_ = v_isSharedCheck_1829_;
goto v_resetjp_1816_;
}
v_resetjp_1816_:
{
lean_object* v_fst_1819_; 
v_fst_1819_ = lean_ctor_get(v_a_1815_, 0);
if (lean_obj_tag(v_fst_1819_) == 0)
{
lean_object* v_snd_1820_; lean_object* v___x_1821_; lean_object* v___x_1823_; 
v_snd_1820_ = lean_ctor_get(v_a_1815_, 1);
lean_inc(v_snd_1820_);
lean_dec(v_a_1815_);
v___x_1821_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1821_, 0, v_snd_1820_);
if (v_isShared_1818_ == 0)
{
lean_ctor_set(v___x_1817_, 0, v___x_1821_);
v___x_1823_ = v___x_1817_;
goto v_reusejp_1822_;
}
else
{
lean_object* v_reuseFailAlloc_1824_; 
v_reuseFailAlloc_1824_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1824_, 0, v___x_1821_);
v___x_1823_ = v_reuseFailAlloc_1824_;
goto v_reusejp_1822_;
}
v_reusejp_1822_:
{
return v___x_1823_;
}
}
else
{
lean_object* v_val_1825_; lean_object* v___x_1827_; 
lean_inc_ref(v_fst_1819_);
lean_dec(v_a_1815_);
v_val_1825_ = lean_ctor_get(v_fst_1819_, 0);
lean_inc(v_val_1825_);
lean_dec_ref_known(v_fst_1819_, 1);
if (v_isShared_1818_ == 0)
{
lean_ctor_set(v___x_1817_, 0, v_val_1825_);
v___x_1827_ = v___x_1817_;
goto v_reusejp_1826_;
}
else
{
lean_object* v_reuseFailAlloc_1828_; 
v_reuseFailAlloc_1828_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1828_, 0, v_val_1825_);
v___x_1827_ = v_reuseFailAlloc_1828_;
goto v_reusejp_1826_;
}
v_reusejp_1826_:
{
return v___x_1827_;
}
}
}
}
else
{
lean_object* v_a_1830_; lean_object* v___x_1832_; uint8_t v_isShared_1833_; uint8_t v_isSharedCheck_1837_; 
v_a_1830_ = lean_ctor_get(v___x_1814_, 0);
v_isSharedCheck_1837_ = !lean_is_exclusive(v___x_1814_);
if (v_isSharedCheck_1837_ == 0)
{
v___x_1832_ = v___x_1814_;
v_isShared_1833_ = v_isSharedCheck_1837_;
goto v_resetjp_1831_;
}
else
{
lean_inc(v_a_1830_);
lean_dec(v___x_1814_);
v___x_1832_ = lean_box(0);
v_isShared_1833_ = v_isSharedCheck_1837_;
goto v_resetjp_1831_;
}
v_resetjp_1831_:
{
lean_object* v___x_1835_; 
if (v_isShared_1833_ == 0)
{
v___x_1835_ = v___x_1832_;
goto v_reusejp_1834_;
}
else
{
lean_object* v_reuseFailAlloc_1836_; 
v_reuseFailAlloc_1836_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1836_, 0, v_a_1830_);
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
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18_spec__26_spec__38(lean_object* v_init_1838_, uint8_t v___x_1839_, lean_object* v_as_1840_, size_t v_sz_1841_, size_t v_i_1842_, lean_object* v_b_1843_, lean_object* v___y_1844_, lean_object* v___y_1845_){
_start:
{
uint8_t v___x_1847_; 
v___x_1847_ = lean_usize_dec_lt(v_i_1842_, v_sz_1841_);
if (v___x_1847_ == 0)
{
lean_object* v___x_1848_; 
v___x_1848_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1848_, 0, v_b_1843_);
return v___x_1848_;
}
else
{
lean_object* v_snd_1849_; lean_object* v___x_1851_; uint8_t v_isShared_1852_; uint8_t v_isSharedCheck_1883_; 
v_snd_1849_ = lean_ctor_get(v_b_1843_, 1);
v_isSharedCheck_1883_ = !lean_is_exclusive(v_b_1843_);
if (v_isSharedCheck_1883_ == 0)
{
lean_object* v_unused_1884_; 
v_unused_1884_ = lean_ctor_get(v_b_1843_, 0);
lean_dec(v_unused_1884_);
v___x_1851_ = v_b_1843_;
v_isShared_1852_ = v_isSharedCheck_1883_;
goto v_resetjp_1850_;
}
else
{
lean_inc(v_snd_1849_);
lean_dec(v_b_1843_);
v___x_1851_ = lean_box(0);
v_isShared_1852_ = v_isSharedCheck_1883_;
goto v_resetjp_1850_;
}
v_resetjp_1850_:
{
lean_object* v___x_1853_; lean_object* v_a_1854_; lean_object* v___x_1855_; 
v___x_1853_ = lean_box(0);
v_a_1854_ = lean_array_uget_borrowed(v_as_1840_, v_i_1842_);
lean_inc(v_snd_1849_);
v___x_1855_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18_spec__26(v_init_1838_, v___x_1839_, v_a_1854_, v_snd_1849_, v___y_1844_, v___y_1845_);
if (lean_obj_tag(v___x_1855_) == 0)
{
lean_object* v_a_1856_; lean_object* v___x_1858_; uint8_t v_isShared_1859_; uint8_t v_isSharedCheck_1874_; 
v_a_1856_ = lean_ctor_get(v___x_1855_, 0);
v_isSharedCheck_1874_ = !lean_is_exclusive(v___x_1855_);
if (v_isSharedCheck_1874_ == 0)
{
v___x_1858_ = v___x_1855_;
v_isShared_1859_ = v_isSharedCheck_1874_;
goto v_resetjp_1857_;
}
else
{
lean_inc(v_a_1856_);
lean_dec(v___x_1855_);
v___x_1858_ = lean_box(0);
v_isShared_1859_ = v_isSharedCheck_1874_;
goto v_resetjp_1857_;
}
v_resetjp_1857_:
{
if (lean_obj_tag(v_a_1856_) == 0)
{
lean_object* v___x_1860_; lean_object* v___x_1862_; 
v___x_1860_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1860_, 0, v_a_1856_);
if (v_isShared_1852_ == 0)
{
lean_ctor_set(v___x_1851_, 0, v___x_1860_);
v___x_1862_ = v___x_1851_;
goto v_reusejp_1861_;
}
else
{
lean_object* v_reuseFailAlloc_1866_; 
v_reuseFailAlloc_1866_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1866_, 0, v___x_1860_);
lean_ctor_set(v_reuseFailAlloc_1866_, 1, v_snd_1849_);
v___x_1862_ = v_reuseFailAlloc_1866_;
goto v_reusejp_1861_;
}
v_reusejp_1861_:
{
lean_object* v___x_1864_; 
if (v_isShared_1859_ == 0)
{
lean_ctor_set(v___x_1858_, 0, v___x_1862_);
v___x_1864_ = v___x_1858_;
goto v_reusejp_1863_;
}
else
{
lean_object* v_reuseFailAlloc_1865_; 
v_reuseFailAlloc_1865_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1865_, 0, v___x_1862_);
v___x_1864_ = v_reuseFailAlloc_1865_;
goto v_reusejp_1863_;
}
v_reusejp_1863_:
{
return v___x_1864_;
}
}
}
else
{
lean_object* v_a_1867_; lean_object* v___x_1869_; 
lean_del_object(v___x_1858_);
lean_dec(v_snd_1849_);
v_a_1867_ = lean_ctor_get(v_a_1856_, 0);
lean_inc(v_a_1867_);
lean_dec_ref_known(v_a_1856_, 1);
if (v_isShared_1852_ == 0)
{
lean_ctor_set(v___x_1851_, 1, v_a_1867_);
lean_ctor_set(v___x_1851_, 0, v___x_1853_);
v___x_1869_ = v___x_1851_;
goto v_reusejp_1868_;
}
else
{
lean_object* v_reuseFailAlloc_1873_; 
v_reuseFailAlloc_1873_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1873_, 0, v___x_1853_);
lean_ctor_set(v_reuseFailAlloc_1873_, 1, v_a_1867_);
v___x_1869_ = v_reuseFailAlloc_1873_;
goto v_reusejp_1868_;
}
v_reusejp_1868_:
{
size_t v___x_1870_; size_t v___x_1871_; 
v___x_1870_ = ((size_t)1ULL);
v___x_1871_ = lean_usize_add(v_i_1842_, v___x_1870_);
v_i_1842_ = v___x_1871_;
v_b_1843_ = v___x_1869_;
goto _start;
}
}
}
}
else
{
lean_object* v_a_1875_; lean_object* v___x_1877_; uint8_t v_isShared_1878_; uint8_t v_isSharedCheck_1882_; 
lean_del_object(v___x_1851_);
lean_dec(v_snd_1849_);
v_a_1875_ = lean_ctor_get(v___x_1855_, 0);
v_isSharedCheck_1882_ = !lean_is_exclusive(v___x_1855_);
if (v_isSharedCheck_1882_ == 0)
{
v___x_1877_ = v___x_1855_;
v_isShared_1878_ = v_isSharedCheck_1882_;
goto v_resetjp_1876_;
}
else
{
lean_inc(v_a_1875_);
lean_dec(v___x_1855_);
v___x_1877_ = lean_box(0);
v_isShared_1878_ = v_isSharedCheck_1882_;
goto v_resetjp_1876_;
}
v_resetjp_1876_:
{
lean_object* v___x_1880_; 
if (v_isShared_1878_ == 0)
{
v___x_1880_ = v___x_1877_;
goto v_reusejp_1879_;
}
else
{
lean_object* v_reuseFailAlloc_1881_; 
v_reuseFailAlloc_1881_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1881_, 0, v_a_1875_);
v___x_1880_ = v_reuseFailAlloc_1881_;
goto v_reusejp_1879_;
}
v_reusejp_1879_:
{
return v___x_1880_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18_spec__26_spec__38___boxed(lean_object* v_init_1885_, lean_object* v___x_1886_, lean_object* v_as_1887_, lean_object* v_sz_1888_, lean_object* v_i_1889_, lean_object* v_b_1890_, lean_object* v___y_1891_, lean_object* v___y_1892_, lean_object* v___y_1893_){
_start:
{
uint8_t v___x_37356__boxed_1894_; size_t v_sz_boxed_1895_; size_t v_i_boxed_1896_; lean_object* v_res_1897_; 
v___x_37356__boxed_1894_ = lean_unbox(v___x_1886_);
v_sz_boxed_1895_ = lean_unbox_usize(v_sz_1888_);
lean_dec(v_sz_1888_);
v_i_boxed_1896_ = lean_unbox_usize(v_i_1889_);
lean_dec(v_i_1889_);
v_res_1897_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18_spec__26_spec__38(v_init_1885_, v___x_37356__boxed_1894_, v_as_1887_, v_sz_boxed_1895_, v_i_boxed_1896_, v_b_1890_, v___y_1891_, v___y_1892_);
lean_dec(v___y_1892_);
lean_dec_ref(v___y_1891_);
lean_dec_ref(v_as_1887_);
lean_dec_ref(v_init_1885_);
return v_res_1897_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18_spec__26___boxed(lean_object* v_init_1898_, lean_object* v___x_1899_, lean_object* v_n_1900_, lean_object* v_b_1901_, lean_object* v___y_1902_, lean_object* v___y_1903_, lean_object* v___y_1904_){
_start:
{
uint8_t v___x_37376__boxed_1905_; lean_object* v_res_1906_; 
v___x_37376__boxed_1905_ = lean_unbox(v___x_1899_);
v_res_1906_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18_spec__26(v_init_1898_, v___x_37376__boxed_1905_, v_n_1900_, v_b_1901_, v___y_1902_, v___y_1903_);
lean_dec(v___y_1903_);
lean_dec_ref(v___y_1902_);
lean_dec_ref(v_n_1900_);
lean_dec_ref(v_init_1898_);
return v_res_1906_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18(uint8_t v___x_1907_, lean_object* v_t_1908_, lean_object* v_init_1909_, lean_object* v___y_1910_, lean_object* v___y_1911_){
_start:
{
lean_object* v_root_1913_; lean_object* v_tail_1914_; lean_object* v___x_1915_; 
v_root_1913_ = lean_ctor_get(v_t_1908_, 0);
v_tail_1914_ = lean_ctor_get(v_t_1908_, 1);
lean_inc_ref(v_init_1909_);
v___x_1915_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18_spec__26(v_init_1909_, v___x_1907_, v_root_1913_, v_init_1909_, v___y_1910_, v___y_1911_);
lean_dec_ref(v_init_1909_);
if (lean_obj_tag(v___x_1915_) == 0)
{
lean_object* v_a_1916_; lean_object* v___x_1918_; uint8_t v_isShared_1919_; uint8_t v_isSharedCheck_1952_; 
v_a_1916_ = lean_ctor_get(v___x_1915_, 0);
v_isSharedCheck_1952_ = !lean_is_exclusive(v___x_1915_);
if (v_isSharedCheck_1952_ == 0)
{
v___x_1918_ = v___x_1915_;
v_isShared_1919_ = v_isSharedCheck_1952_;
goto v_resetjp_1917_;
}
else
{
lean_inc(v_a_1916_);
lean_dec(v___x_1915_);
v___x_1918_ = lean_box(0);
v_isShared_1919_ = v_isSharedCheck_1952_;
goto v_resetjp_1917_;
}
v_resetjp_1917_:
{
if (lean_obj_tag(v_a_1916_) == 0)
{
lean_object* v_a_1920_; lean_object* v___x_1922_; 
v_a_1920_ = lean_ctor_get(v_a_1916_, 0);
lean_inc(v_a_1920_);
lean_dec_ref_known(v_a_1916_, 1);
if (v_isShared_1919_ == 0)
{
lean_ctor_set(v___x_1918_, 0, v_a_1920_);
v___x_1922_ = v___x_1918_;
goto v_reusejp_1921_;
}
else
{
lean_object* v_reuseFailAlloc_1923_; 
v_reuseFailAlloc_1923_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1923_, 0, v_a_1920_);
v___x_1922_ = v_reuseFailAlloc_1923_;
goto v_reusejp_1921_;
}
v_reusejp_1921_:
{
return v___x_1922_;
}
}
else
{
lean_object* v_a_1924_; lean_object* v___x_1925_; lean_object* v___x_1926_; size_t v_sz_1927_; size_t v___x_1928_; lean_object* v___x_1929_; 
lean_del_object(v___x_1918_);
v_a_1924_ = lean_ctor_get(v_a_1916_, 0);
lean_inc(v_a_1924_);
lean_dec_ref_known(v_a_1916_, 1);
v___x_1925_ = lean_box(0);
v___x_1926_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1926_, 0, v___x_1925_);
lean_ctor_set(v___x_1926_, 1, v_a_1924_);
v_sz_1927_ = lean_array_size(v_tail_1914_);
v___x_1928_ = ((size_t)0ULL);
v___x_1929_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18_spec__27(v___x_1907_, v_tail_1914_, v_sz_1927_, v___x_1928_, v___x_1926_, v___y_1910_, v___y_1911_);
if (lean_obj_tag(v___x_1929_) == 0)
{
lean_object* v_a_1930_; lean_object* v___x_1932_; uint8_t v_isShared_1933_; uint8_t v_isSharedCheck_1943_; 
v_a_1930_ = lean_ctor_get(v___x_1929_, 0);
v_isSharedCheck_1943_ = !lean_is_exclusive(v___x_1929_);
if (v_isSharedCheck_1943_ == 0)
{
v___x_1932_ = v___x_1929_;
v_isShared_1933_ = v_isSharedCheck_1943_;
goto v_resetjp_1931_;
}
else
{
lean_inc(v_a_1930_);
lean_dec(v___x_1929_);
v___x_1932_ = lean_box(0);
v_isShared_1933_ = v_isSharedCheck_1943_;
goto v_resetjp_1931_;
}
v_resetjp_1931_:
{
lean_object* v_fst_1934_; 
v_fst_1934_ = lean_ctor_get(v_a_1930_, 0);
if (lean_obj_tag(v_fst_1934_) == 0)
{
lean_object* v_snd_1935_; lean_object* v___x_1937_; 
v_snd_1935_ = lean_ctor_get(v_a_1930_, 1);
lean_inc(v_snd_1935_);
lean_dec(v_a_1930_);
if (v_isShared_1933_ == 0)
{
lean_ctor_set(v___x_1932_, 0, v_snd_1935_);
v___x_1937_ = v___x_1932_;
goto v_reusejp_1936_;
}
else
{
lean_object* v_reuseFailAlloc_1938_; 
v_reuseFailAlloc_1938_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1938_, 0, v_snd_1935_);
v___x_1937_ = v_reuseFailAlloc_1938_;
goto v_reusejp_1936_;
}
v_reusejp_1936_:
{
return v___x_1937_;
}
}
else
{
lean_object* v_val_1939_; lean_object* v___x_1941_; 
lean_inc_ref(v_fst_1934_);
lean_dec(v_a_1930_);
v_val_1939_ = lean_ctor_get(v_fst_1934_, 0);
lean_inc(v_val_1939_);
lean_dec_ref_known(v_fst_1934_, 1);
if (v_isShared_1933_ == 0)
{
lean_ctor_set(v___x_1932_, 0, v_val_1939_);
v___x_1941_ = v___x_1932_;
goto v_reusejp_1940_;
}
else
{
lean_object* v_reuseFailAlloc_1942_; 
v_reuseFailAlloc_1942_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1942_, 0, v_val_1939_);
v___x_1941_ = v_reuseFailAlloc_1942_;
goto v_reusejp_1940_;
}
v_reusejp_1940_:
{
return v___x_1941_;
}
}
}
}
else
{
lean_object* v_a_1944_; lean_object* v___x_1946_; uint8_t v_isShared_1947_; uint8_t v_isSharedCheck_1951_; 
v_a_1944_ = lean_ctor_get(v___x_1929_, 0);
v_isSharedCheck_1951_ = !lean_is_exclusive(v___x_1929_);
if (v_isSharedCheck_1951_ == 0)
{
v___x_1946_ = v___x_1929_;
v_isShared_1947_ = v_isSharedCheck_1951_;
goto v_resetjp_1945_;
}
else
{
lean_inc(v_a_1944_);
lean_dec(v___x_1929_);
v___x_1946_ = lean_box(0);
v_isShared_1947_ = v_isSharedCheck_1951_;
goto v_resetjp_1945_;
}
v_resetjp_1945_:
{
lean_object* v___x_1949_; 
if (v_isShared_1947_ == 0)
{
v___x_1949_ = v___x_1946_;
goto v_reusejp_1948_;
}
else
{
lean_object* v_reuseFailAlloc_1950_; 
v_reuseFailAlloc_1950_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1950_, 0, v_a_1944_);
v___x_1949_ = v_reuseFailAlloc_1950_;
goto v_reusejp_1948_;
}
v_reusejp_1948_:
{
return v___x_1949_;
}
}
}
}
}
}
else
{
lean_object* v_a_1953_; lean_object* v___x_1955_; uint8_t v_isShared_1956_; uint8_t v_isSharedCheck_1960_; 
v_a_1953_ = lean_ctor_get(v___x_1915_, 0);
v_isSharedCheck_1960_ = !lean_is_exclusive(v___x_1915_);
if (v_isSharedCheck_1960_ == 0)
{
v___x_1955_ = v___x_1915_;
v_isShared_1956_ = v_isSharedCheck_1960_;
goto v_resetjp_1954_;
}
else
{
lean_inc(v_a_1953_);
lean_dec(v___x_1915_);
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
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18___boxed(lean_object* v___x_1961_, lean_object* v_t_1962_, lean_object* v_init_1963_, lean_object* v___y_1964_, lean_object* v___y_1965_, lean_object* v___y_1966_){
_start:
{
uint8_t v___x_37557__boxed_1967_; lean_object* v_res_1968_; 
v___x_37557__boxed_1967_ = lean_unbox(v___x_1961_);
v_res_1968_ = l_Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18(v___x_37557__boxed_1967_, v_t_1962_, v_init_1963_, v___y_1964_, v___y_1965_);
lean_dec(v___y_1965_);
lean_dec_ref(v___y_1964_);
lean_dec_ref(v_t_1962_);
return v_res_1968_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__21(lean_object* v_x_1969_, lean_object* v_x_1970_){
_start:
{
if (lean_obj_tag(v_x_1970_) == 0)
{
return v_x_1969_;
}
else
{
lean_object* v_key_1971_; lean_object* v_value_1972_; lean_object* v_tail_1973_; lean_object* v___x_1974_; lean_object* v___x_1975_; 
v_key_1971_ = lean_ctor_get(v_x_1970_, 0);
v_value_1972_ = lean_ctor_get(v_x_1970_, 1);
v_tail_1973_ = lean_ctor_get(v_x_1970_, 2);
lean_inc(v_value_1972_);
lean_inc(v_key_1971_);
v___x_1974_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1974_, 0, v_key_1971_);
lean_ctor_set(v___x_1974_, 1, v_value_1972_);
v___x_1975_ = lean_array_push(v_x_1969_, v___x_1974_);
v_x_1969_ = v___x_1975_;
v_x_1970_ = v_tail_1973_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__21___boxed(lean_object* v_x_1977_, lean_object* v_x_1978_){
_start:
{
lean_object* v_res_1979_; 
v_res_1979_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__21(v_x_1977_, v_x_1978_);
lean_dec(v_x_1978_);
return v_res_1979_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__22(lean_object* v_as_1980_, size_t v_i_1981_, size_t v_stop_1982_, lean_object* v_b_1983_){
_start:
{
uint8_t v___x_1984_; 
v___x_1984_ = lean_usize_dec_eq(v_i_1981_, v_stop_1982_);
if (v___x_1984_ == 0)
{
lean_object* v___x_1985_; lean_object* v___x_1986_; size_t v___x_1987_; size_t v___x_1988_; 
v___x_1985_ = lean_array_uget_borrowed(v_as_1980_, v_i_1981_);
v___x_1986_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__21(v_b_1983_, v___x_1985_);
v___x_1987_ = ((size_t)1ULL);
v___x_1988_ = lean_usize_add(v_i_1981_, v___x_1987_);
v_i_1981_ = v___x_1988_;
v_b_1983_ = v___x_1986_;
goto _start;
}
else
{
return v_b_1983_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__22___boxed(lean_object* v_as_1990_, lean_object* v_i_1991_, lean_object* v_stop_1992_, lean_object* v_b_1993_){
_start:
{
size_t v_i_boxed_1994_; size_t v_stop_boxed_1995_; lean_object* v_res_1996_; 
v_i_boxed_1994_ = lean_unbox_usize(v_i_1991_);
lean_dec(v_i_1991_);
v_stop_boxed_1995_ = lean_unbox_usize(v_stop_1992_);
lean_dec(v_stop_1992_);
v_res_1996_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__22(v_as_1990_, v_i_boxed_1994_, v_stop_boxed_1995_, v_b_1993_);
lean_dec_ref(v_as_1990_);
return v_res_1996_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__19___lam__0(lean_object* v___x_2004_, uint8_t v_suppressElabErrors_2005_, uint8_t v___x_2006_, lean_object* v_x_2007_){
_start:
{
if (lean_obj_tag(v_x_2007_) == 1)
{
lean_object* v_pre_2008_; 
v_pre_2008_ = lean_ctor_get(v_x_2007_, 0);
switch(lean_obj_tag(v_pre_2008_))
{
case 0:
{
lean_object* v_str_2009_; uint8_t v___x_2010_; 
v_str_2009_ = lean_ctor_get(v_x_2007_, 1);
v___x_2010_ = lean_string_dec_eq(v_str_2009_, v___x_2004_);
if (v___x_2010_ == 0)
{
return v___x_2010_;
}
else
{
return v_suppressElabErrors_2005_;
}
}
case 1:
{
lean_object* v_pre_2011_; 
v_pre_2011_ = lean_ctor_get(v_pre_2008_, 0);
switch(lean_obj_tag(v_pre_2011_))
{
case 0:
{
lean_object* v_str_2012_; lean_object* v_str_2013_; lean_object* v___x_2014_; uint8_t v___x_2015_; 
v_str_2012_ = lean_ctor_get(v_x_2007_, 1);
v_str_2013_ = lean_ctor_get(v_pre_2008_, 1);
v___x_2014_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__19___lam__0___closed__0));
v___x_2015_ = lean_string_dec_eq(v_str_2013_, v___x_2014_);
if (v___x_2015_ == 0)
{
lean_object* v___x_2016_; uint8_t v___x_2017_; 
v___x_2016_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__19___lam__0___closed__1));
v___x_2017_ = lean_string_dec_eq(v_str_2013_, v___x_2016_);
if (v___x_2017_ == 0)
{
return v___x_2017_;
}
else
{
lean_object* v___x_2018_; uint8_t v___x_2019_; 
v___x_2018_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__19___lam__0___closed__2));
v___x_2019_ = lean_string_dec_eq(v_str_2012_, v___x_2018_);
if (v___x_2019_ == 0)
{
return v___x_2019_;
}
else
{
return v_suppressElabErrors_2005_;
}
}
}
else
{
lean_object* v___x_2020_; uint8_t v___x_2021_; 
v___x_2020_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__19___lam__0___closed__3));
v___x_2021_ = lean_string_dec_eq(v_str_2012_, v___x_2020_);
if (v___x_2021_ == 0)
{
return v___x_2021_;
}
else
{
return v_suppressElabErrors_2005_;
}
}
}
case 1:
{
lean_object* v_pre_2022_; 
v_pre_2022_ = lean_ctor_get(v_pre_2011_, 0);
if (lean_obj_tag(v_pre_2022_) == 0)
{
lean_object* v_str_2023_; lean_object* v_str_2024_; lean_object* v_str_2025_; lean_object* v___x_2026_; uint8_t v___x_2027_; 
v_str_2023_ = lean_ctor_get(v_x_2007_, 1);
v_str_2024_ = lean_ctor_get(v_pre_2008_, 1);
v_str_2025_ = lean_ctor_get(v_pre_2011_, 1);
v___x_2026_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__19___lam__0___closed__4));
v___x_2027_ = lean_string_dec_eq(v_str_2025_, v___x_2026_);
if (v___x_2027_ == 0)
{
return v___x_2027_;
}
else
{
lean_object* v___x_2028_; uint8_t v___x_2029_; 
v___x_2028_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__19___lam__0___closed__5));
v___x_2029_ = lean_string_dec_eq(v_str_2024_, v___x_2028_);
if (v___x_2029_ == 0)
{
return v___x_2029_;
}
else
{
lean_object* v___x_2030_; uint8_t v___x_2031_; 
v___x_2030_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__19___lam__0___closed__6));
v___x_2031_ = lean_string_dec_eq(v_str_2023_, v___x_2030_);
if (v___x_2031_ == 0)
{
return v___x_2031_;
}
else
{
return v_suppressElabErrors_2005_;
}
}
}
}
else
{
return v___x_2006_;
}
}
default: 
{
return v___x_2006_;
}
}
}
default: 
{
return v___x_2006_;
}
}
}
else
{
return v___x_2006_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__19___lam__0___boxed(lean_object* v___x_2032_, lean_object* v_suppressElabErrors_2033_, lean_object* v___x_2034_, lean_object* v_x_2035_){
_start:
{
uint8_t v_suppressElabErrors_boxed_2036_; uint8_t v___x_37700__boxed_2037_; uint8_t v_res_2038_; lean_object* v_r_2039_; 
v_suppressElabErrors_boxed_2036_ = lean_unbox(v_suppressElabErrors_2033_);
v___x_37700__boxed_2037_ = lean_unbox(v___x_2034_);
v_res_2038_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__19___lam__0(v___x_2032_, v_suppressElabErrors_boxed_2036_, v___x_37700__boxed_2037_, v_x_2035_);
lean_dec(v_x_2035_);
lean_dec_ref(v___x_2032_);
v_r_2039_ = lean_box(v_res_2038_);
return v_r_2039_;
}
}
static double _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__19___closed__0(void){
_start:
{
lean_object* v___x_2040_; double v___x_2041_; 
v___x_2040_ = lean_unsigned_to_nat(0u);
v___x_2041_ = lean_float_of_nat(v___x_2040_);
return v___x_2041_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__19(uint8_t v___x_2043_, lean_object* v_as_2044_, size_t v_sz_2045_, size_t v_i_2046_, lean_object* v_b_2047_, lean_object* v___y_2048_, lean_object* v___y_2049_){
_start:
{
lean_object* v_a_2052_; uint8_t v___x_2056_; 
v___x_2056_ = lean_usize_dec_lt(v_i_2046_, v_sz_2045_);
if (v___x_2056_ == 0)
{
lean_object* v___x_2057_; 
v___x_2057_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2057_, 0, v_b_2047_);
return v___x_2057_;
}
else
{
lean_object* v_a_2058_; lean_object* v_fst_2059_; lean_object* v_snd_2060_; lean_object* v___x_2062_; uint8_t v_isShared_2063_; uint8_t v_isSharedCheck_2139_; 
v_a_2058_ = lean_array_uget(v_as_2044_, v_i_2046_);
v_fst_2059_ = lean_ctor_get(v_a_2058_, 0);
v_snd_2060_ = lean_ctor_get(v_a_2058_, 1);
v_isSharedCheck_2139_ = !lean_is_exclusive(v_a_2058_);
if (v_isSharedCheck_2139_ == 0)
{
v___x_2062_ = v_a_2058_;
v_isShared_2063_ = v_isSharedCheck_2139_;
goto v_resetjp_2061_;
}
else
{
lean_inc(v_snd_2060_);
lean_inc(v_fst_2059_);
lean_dec(v_a_2058_);
v___x_2062_ = lean_box(0);
v_isShared_2063_ = v_isSharedCheck_2139_;
goto v_resetjp_2061_;
}
v_resetjp_2061_:
{
lean_object* v_fst_2064_; lean_object* v_snd_2065_; lean_object* v___x_2067_; uint8_t v_isShared_2068_; uint8_t v_isSharedCheck_2138_; 
v_fst_2064_ = lean_ctor_get(v_fst_2059_, 0);
v_snd_2065_ = lean_ctor_get(v_fst_2059_, 1);
v_isSharedCheck_2138_ = !lean_is_exclusive(v_fst_2059_);
if (v_isSharedCheck_2138_ == 0)
{
v___x_2067_ = v_fst_2059_;
v_isShared_2068_ = v_isSharedCheck_2138_;
goto v_resetjp_2066_;
}
else
{
lean_inc(v_snd_2065_);
lean_inc(v_fst_2064_);
lean_dec(v_fst_2059_);
v___x_2067_ = lean_box(0);
v_isShared_2068_ = v_isSharedCheck_2138_;
goto v_resetjp_2066_;
}
v_resetjp_2066_:
{
lean_object* v___x_2069_; lean_object* v___x_2070_; double v___x_2071_; lean_object* v___x_2072_; lean_object* v___x_2073_; lean_object* v_toCold_2074_; uint8_t v_suppressElabErrors_2075_; lean_object* v_fileName_2076_; lean_object* v_fileMap_2077_; lean_object* v___x_2078_; lean_object* v___x_2079_; lean_object* v___x_2080_; lean_object* v___x_2081_; lean_object* v___x_2082_; lean_object* v___x_2084_; 
v___x_2069_ = lean_box(0);
v___x_2070_ = lean_box(0);
v___x_2071_ = lean_float_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__19___closed__0, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__19___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__19___closed__0);
v___x_2072_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__19___closed__1));
v___x_2073_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_2073_, 0, v___x_2069_);
lean_ctor_set(v___x_2073_, 1, v___x_2070_);
lean_ctor_set(v___x_2073_, 2, v___x_2072_);
lean_ctor_set_float(v___x_2073_, sizeof(void*)*3, v___x_2071_);
lean_ctor_set_float(v___x_2073_, sizeof(void*)*3 + 8, v___x_2071_);
lean_ctor_set_uint8(v___x_2073_, sizeof(void*)*3 + 16, v___x_2056_);
v_toCold_2074_ = lean_ctor_get(v___y_2048_, 0);
v_suppressElabErrors_2075_ = lean_ctor_get_uint8(v___y_2048_, sizeof(void*)*3 + 2);
v_fileName_2076_ = lean_ctor_get(v_toCold_2074_, 0);
v_fileMap_2077_ = lean_ctor_get(v_toCold_2074_, 1);
v___x_2078_ = lean_box(0);
v___x_2079_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__3_spec__3___closed__0));
v___x_2080_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Option_set___at___00main_spec__3_spec__3___closed__1));
v___x_2081_ = l_Lean_MessageData_nil;
v___x_2082_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_2082_, 0, v___x_2073_);
lean_ctor_set(v___x_2082_, 1, v___x_2081_);
lean_ctor_set(v___x_2082_, 2, v_snd_2060_);
if (v_isShared_2068_ == 0)
{
lean_ctor_set_tag(v___x_2067_, 8);
lean_ctor_set(v___x_2067_, 1, v___x_2082_);
lean_ctor_set(v___x_2067_, 0, v___x_2080_);
v___x_2084_ = v___x_2067_;
goto v_reusejp_2083_;
}
else
{
lean_object* v_reuseFailAlloc_2137_; 
v_reuseFailAlloc_2137_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2137_, 0, v___x_2080_);
lean_ctor_set(v_reuseFailAlloc_2137_, 1, v___x_2082_);
v___x_2084_ = v_reuseFailAlloc_2137_;
goto v_reusejp_2083_;
}
v_reusejp_2083_:
{
uint8_t v___x_2085_; lean_object* v___x_2086_; lean_object* v___y_2088_; lean_object* v___y_2089_; 
v___x_2085_ = 0;
lean_inc_ref(v_fileMap_2077_);
lean_inc_ref(v_fileName_2076_);
v___x_2086_ = l_Lean_Elab_mkMessageCore(v_fileName_2076_, v_fileMap_2077_, v___x_2084_, v___x_2085_, v_fst_2064_, v_snd_2065_);
lean_dec(v_snd_2065_);
lean_dec(v_fst_2064_);
if (v_suppressElabErrors_2075_ == 0)
{
v___y_2088_ = v___y_2048_;
v___y_2089_ = v___y_2049_;
goto v___jp_2087_;
}
else
{
lean_object* v_data_2132_; lean_object* v___x_2133_; lean_object* v___x_2134_; lean_object* v___f_2135_; uint8_t v___x_2136_; 
v_data_2132_ = lean_ctor_get(v___x_2086_, 4);
v___x_2133_ = lean_box(v_suppressElabErrors_2075_);
v___x_2134_ = lean_box(v___x_2043_);
v___f_2135_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__19___lam__0___boxed), 4, 3);
lean_closure_set(v___f_2135_, 0, v___x_2079_);
lean_closure_set(v___f_2135_, 1, v___x_2133_);
lean_closure_set(v___f_2135_, 2, v___x_2134_);
lean_inc(v_data_2132_);
v___x_2136_ = l_Lean_MessageData_hasTag(v___f_2135_, v_data_2132_);
if (v___x_2136_ == 0)
{
lean_dec_ref(v___x_2086_);
lean_del_object(v___x_2062_);
v_a_2052_ = v___x_2078_;
goto v___jp_2051_;
}
else
{
v___y_2088_ = v___y_2048_;
v___y_2089_ = v___y_2049_;
goto v___jp_2087_;
}
}
v___jp_2087_:
{
lean_object* v_toCold_2090_; lean_object* v_fileName_2091_; lean_object* v_pos_2092_; lean_object* v_endPos_2093_; uint8_t v_keepFullRange_2094_; uint8_t v_severity_2095_; uint8_t v_isSilent_2096_; lean_object* v_caption_2097_; lean_object* v_data_2098_; lean_object* v___x_2100_; uint8_t v_isShared_2101_; uint8_t v_isSharedCheck_2131_; 
v_toCold_2090_ = lean_ctor_get(v___y_2088_, 0);
v_fileName_2091_ = lean_ctor_get(v___x_2086_, 0);
v_pos_2092_ = lean_ctor_get(v___x_2086_, 1);
v_endPos_2093_ = lean_ctor_get(v___x_2086_, 2);
v_keepFullRange_2094_ = lean_ctor_get_uint8(v___x_2086_, sizeof(void*)*5);
v_severity_2095_ = lean_ctor_get_uint8(v___x_2086_, sizeof(void*)*5 + 1);
v_isSilent_2096_ = lean_ctor_get_uint8(v___x_2086_, sizeof(void*)*5 + 2);
v_caption_2097_ = lean_ctor_get(v___x_2086_, 3);
v_data_2098_ = lean_ctor_get(v___x_2086_, 4);
v_isSharedCheck_2131_ = !lean_is_exclusive(v___x_2086_);
if (v_isSharedCheck_2131_ == 0)
{
v___x_2100_ = v___x_2086_;
v_isShared_2101_ = v_isSharedCheck_2131_;
goto v_resetjp_2099_;
}
else
{
lean_inc(v_data_2098_);
lean_inc(v_caption_2097_);
lean_inc(v_endPos_2093_);
lean_inc(v_pos_2092_);
lean_inc(v_fileName_2091_);
lean_dec(v___x_2086_);
v___x_2100_ = lean_box(0);
v_isShared_2101_ = v_isSharedCheck_2131_;
goto v_resetjp_2099_;
}
v_resetjp_2099_:
{
lean_object* v_currNamespace_2102_; lean_object* v_openDecls_2103_; lean_object* v___x_2105_; 
v_currNamespace_2102_ = lean_ctor_get(v_toCold_2090_, 4);
v_openDecls_2103_ = lean_ctor_get(v_toCold_2090_, 5);
lean_inc(v_openDecls_2103_);
lean_inc(v_currNamespace_2102_);
if (v_isShared_2063_ == 0)
{
lean_ctor_set(v___x_2062_, 1, v_openDecls_2103_);
lean_ctor_set(v___x_2062_, 0, v_currNamespace_2102_);
v___x_2105_ = v___x_2062_;
goto v_reusejp_2104_;
}
else
{
lean_object* v_reuseFailAlloc_2130_; 
v_reuseFailAlloc_2130_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2130_, 0, v_currNamespace_2102_);
lean_ctor_set(v_reuseFailAlloc_2130_, 1, v_openDecls_2103_);
v___x_2105_ = v_reuseFailAlloc_2130_;
goto v_reusejp_2104_;
}
v_reusejp_2104_:
{
lean_object* v___x_2106_; lean_object* v___x_2108_; 
v___x_2106_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2106_, 0, v___x_2105_);
lean_ctor_set(v___x_2106_, 1, v_data_2098_);
if (v_isShared_2101_ == 0)
{
lean_ctor_set(v___x_2100_, 4, v___x_2106_);
v___x_2108_ = v___x_2100_;
goto v_reusejp_2107_;
}
else
{
lean_object* v_reuseFailAlloc_2129_; 
v_reuseFailAlloc_2129_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v_reuseFailAlloc_2129_, 0, v_fileName_2091_);
lean_ctor_set(v_reuseFailAlloc_2129_, 1, v_pos_2092_);
lean_ctor_set(v_reuseFailAlloc_2129_, 2, v_endPos_2093_);
lean_ctor_set(v_reuseFailAlloc_2129_, 3, v_caption_2097_);
lean_ctor_set(v_reuseFailAlloc_2129_, 4, v___x_2106_);
lean_ctor_set_uint8(v_reuseFailAlloc_2129_, sizeof(void*)*5, v_keepFullRange_2094_);
lean_ctor_set_uint8(v_reuseFailAlloc_2129_, sizeof(void*)*5 + 1, v_severity_2095_);
lean_ctor_set_uint8(v_reuseFailAlloc_2129_, sizeof(void*)*5 + 2, v_isSilent_2096_);
v___x_2108_ = v_reuseFailAlloc_2129_;
goto v_reusejp_2107_;
}
v_reusejp_2107_:
{
lean_object* v___x_2109_; lean_object* v_env_2110_; lean_object* v_nextMacroScope_2111_; lean_object* v_ngen_2112_; lean_object* v_auxDeclNGen_2113_; lean_object* v_traceState_2114_; lean_object* v_cache_2115_; lean_object* v_recordedDeps_2116_; lean_object* v_messages_2117_; lean_object* v_infoState_2118_; lean_object* v_snapshotTasks_2119_; lean_object* v___x_2121_; uint8_t v_isShared_2122_; uint8_t v_isSharedCheck_2128_; 
v___x_2109_ = lean_st_ref_take(v___y_2089_);
v_env_2110_ = lean_ctor_get(v___x_2109_, 0);
v_nextMacroScope_2111_ = lean_ctor_get(v___x_2109_, 1);
v_ngen_2112_ = lean_ctor_get(v___x_2109_, 2);
v_auxDeclNGen_2113_ = lean_ctor_get(v___x_2109_, 3);
v_traceState_2114_ = lean_ctor_get(v___x_2109_, 4);
v_cache_2115_ = lean_ctor_get(v___x_2109_, 5);
v_recordedDeps_2116_ = lean_ctor_get(v___x_2109_, 6);
v_messages_2117_ = lean_ctor_get(v___x_2109_, 7);
v_infoState_2118_ = lean_ctor_get(v___x_2109_, 8);
v_snapshotTasks_2119_ = lean_ctor_get(v___x_2109_, 9);
v_isSharedCheck_2128_ = !lean_is_exclusive(v___x_2109_);
if (v_isSharedCheck_2128_ == 0)
{
v___x_2121_ = v___x_2109_;
v_isShared_2122_ = v_isSharedCheck_2128_;
goto v_resetjp_2120_;
}
else
{
lean_inc(v_snapshotTasks_2119_);
lean_inc(v_infoState_2118_);
lean_inc(v_messages_2117_);
lean_inc(v_recordedDeps_2116_);
lean_inc(v_cache_2115_);
lean_inc(v_traceState_2114_);
lean_inc(v_auxDeclNGen_2113_);
lean_inc(v_ngen_2112_);
lean_inc(v_nextMacroScope_2111_);
lean_inc(v_env_2110_);
lean_dec(v___x_2109_);
v___x_2121_ = lean_box(0);
v_isShared_2122_ = v_isSharedCheck_2128_;
goto v_resetjp_2120_;
}
v_resetjp_2120_:
{
lean_object* v___x_2123_; lean_object* v___x_2125_; 
v___x_2123_ = l_Lean_MessageLog_add(v___x_2108_, v_messages_2117_);
if (v_isShared_2122_ == 0)
{
lean_ctor_set(v___x_2121_, 7, v___x_2123_);
v___x_2125_ = v___x_2121_;
goto v_reusejp_2124_;
}
else
{
lean_object* v_reuseFailAlloc_2127_; 
v_reuseFailAlloc_2127_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2127_, 0, v_env_2110_);
lean_ctor_set(v_reuseFailAlloc_2127_, 1, v_nextMacroScope_2111_);
lean_ctor_set(v_reuseFailAlloc_2127_, 2, v_ngen_2112_);
lean_ctor_set(v_reuseFailAlloc_2127_, 3, v_auxDeclNGen_2113_);
lean_ctor_set(v_reuseFailAlloc_2127_, 4, v_traceState_2114_);
lean_ctor_set(v_reuseFailAlloc_2127_, 5, v_cache_2115_);
lean_ctor_set(v_reuseFailAlloc_2127_, 6, v_recordedDeps_2116_);
lean_ctor_set(v_reuseFailAlloc_2127_, 7, v___x_2123_);
lean_ctor_set(v_reuseFailAlloc_2127_, 8, v_infoState_2118_);
lean_ctor_set(v_reuseFailAlloc_2127_, 9, v_snapshotTasks_2119_);
v___x_2125_ = v_reuseFailAlloc_2127_;
goto v_reusejp_2124_;
}
v_reusejp_2124_:
{
lean_object* v___x_2126_; 
v___x_2126_ = lean_st_ref_put(v___y_2089_, v___x_2125_);
v_a_2052_ = v___x_2078_;
goto v___jp_2051_;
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
v___jp_2051_:
{
size_t v___x_2053_; size_t v___x_2054_; 
v___x_2053_ = ((size_t)1ULL);
v___x_2054_ = lean_usize_add(v_i_2046_, v___x_2053_);
v_i_2046_ = v___x_2054_;
v_b_2047_ = v_a_2052_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__19___boxed(lean_object* v___x_2140_, lean_object* v_as_2141_, lean_object* v_sz_2142_, lean_object* v_i_2143_, lean_object* v_b_2144_, lean_object* v___y_2145_, lean_object* v___y_2146_, lean_object* v___y_2147_){
_start:
{
uint8_t v___x_37780__boxed_2148_; size_t v_sz_boxed_2149_; size_t v_i_boxed_2150_; lean_object* v_res_2151_; 
v___x_37780__boxed_2148_ = lean_unbox(v___x_2140_);
v_sz_boxed_2149_ = lean_unbox_usize(v_sz_2142_);
lean_dec(v_sz_2142_);
v_i_boxed_2150_ = lean_unbox_usize(v_i_2143_);
lean_dec(v_i_2143_);
v_res_2151_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__19(v___x_37780__boxed_2148_, v_as_2141_, v_sz_boxed_2149_, v_i_boxed_2150_, v_b_2144_, v___y_2145_, v___y_2146_);
lean_dec(v___y_2146_);
lean_dec_ref(v___y_2145_);
lean_dec_ref(v_as_2141_);
return v_res_2151_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__15___redArg___closed__0(void){
_start:
{
lean_object* v___x_2152_; lean_object* v___x_2153_; lean_object* v___x_2154_; 
v___x_2152_ = lean_unsigned_to_nat(32u);
v___x_2153_ = lean_mk_empty_array_with_capacity(v___x_2152_);
v___x_2154_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2154_, 0, v___x_2153_);
return v___x_2154_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__15___redArg___closed__1(void){
_start:
{
size_t v___x_2155_; lean_object* v___x_2156_; lean_object* v___x_2157_; lean_object* v___x_2158_; lean_object* v___x_2159_; lean_object* v___x_2160_; 
v___x_2155_ = ((size_t)5ULL);
v___x_2156_ = lean_unsigned_to_nat(0u);
v___x_2157_ = lean_unsigned_to_nat(32u);
v___x_2158_ = lean_mk_empty_array_with_capacity(v___x_2157_);
v___x_2159_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__15___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__15___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__15___redArg___closed__0);
v___x_2160_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2160_, 0, v___x_2159_);
lean_ctor_set(v___x_2160_, 1, v___x_2158_);
lean_ctor_set(v___x_2160_, 2, v___x_2156_);
lean_ctor_set(v___x_2160_, 3, v___x_2156_);
lean_ctor_set_usize(v___x_2160_, 4, v___x_2155_);
return v___x_2160_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__15___redArg(lean_object* v___y_2161_){
_start:
{
lean_object* v___x_2163_; lean_object* v_traceState_2164_; lean_object* v_traces_2165_; lean_object* v___x_2166_; lean_object* v_traceState_2167_; lean_object* v_env_2168_; lean_object* v_nextMacroScope_2169_; lean_object* v_ngen_2170_; lean_object* v_auxDeclNGen_2171_; lean_object* v_cache_2172_; lean_object* v_recordedDeps_2173_; lean_object* v_messages_2174_; lean_object* v_infoState_2175_; lean_object* v_snapshotTasks_2176_; lean_object* v___x_2178_; uint8_t v_isShared_2179_; uint8_t v_isSharedCheck_2195_; 
v___x_2163_ = lean_st_ref_get(v___y_2161_);
v_traceState_2164_ = lean_ctor_get(v___x_2163_, 4);
lean_inc_ref(v_traceState_2164_);
lean_dec(v___x_2163_);
v_traces_2165_ = lean_ctor_get(v_traceState_2164_, 0);
lean_inc_ref(v_traces_2165_);
lean_dec_ref(v_traceState_2164_);
v___x_2166_ = lean_st_ref_take(v___y_2161_);
v_traceState_2167_ = lean_ctor_get(v___x_2166_, 4);
v_env_2168_ = lean_ctor_get(v___x_2166_, 0);
v_nextMacroScope_2169_ = lean_ctor_get(v___x_2166_, 1);
v_ngen_2170_ = lean_ctor_get(v___x_2166_, 2);
v_auxDeclNGen_2171_ = lean_ctor_get(v___x_2166_, 3);
v_cache_2172_ = lean_ctor_get(v___x_2166_, 5);
v_recordedDeps_2173_ = lean_ctor_get(v___x_2166_, 6);
v_messages_2174_ = lean_ctor_get(v___x_2166_, 7);
v_infoState_2175_ = lean_ctor_get(v___x_2166_, 8);
v_snapshotTasks_2176_ = lean_ctor_get(v___x_2166_, 9);
v_isSharedCheck_2195_ = !lean_is_exclusive(v___x_2166_);
if (v_isSharedCheck_2195_ == 0)
{
v___x_2178_ = v___x_2166_;
v_isShared_2179_ = v_isSharedCheck_2195_;
goto v_resetjp_2177_;
}
else
{
lean_inc(v_snapshotTasks_2176_);
lean_inc(v_infoState_2175_);
lean_inc(v_messages_2174_);
lean_inc(v_recordedDeps_2173_);
lean_inc(v_cache_2172_);
lean_inc(v_traceState_2167_);
lean_inc(v_auxDeclNGen_2171_);
lean_inc(v_ngen_2170_);
lean_inc(v_nextMacroScope_2169_);
lean_inc(v_env_2168_);
lean_dec(v___x_2166_);
v___x_2178_ = lean_box(0);
v_isShared_2179_ = v_isSharedCheck_2195_;
goto v_resetjp_2177_;
}
v_resetjp_2177_:
{
uint64_t v_tid_2180_; lean_object* v___x_2182_; uint8_t v_isShared_2183_; uint8_t v_isSharedCheck_2193_; 
v_tid_2180_ = lean_ctor_get_uint64(v_traceState_2167_, sizeof(void*)*1);
v_isSharedCheck_2193_ = !lean_is_exclusive(v_traceState_2167_);
if (v_isSharedCheck_2193_ == 0)
{
lean_object* v_unused_2194_; 
v_unused_2194_ = lean_ctor_get(v_traceState_2167_, 0);
lean_dec(v_unused_2194_);
v___x_2182_ = v_traceState_2167_;
v_isShared_2183_ = v_isSharedCheck_2193_;
goto v_resetjp_2181_;
}
else
{
lean_dec(v_traceState_2167_);
v___x_2182_ = lean_box(0);
v_isShared_2183_ = v_isSharedCheck_2193_;
goto v_resetjp_2181_;
}
v_resetjp_2181_:
{
lean_object* v___x_2184_; lean_object* v___x_2186_; 
v___x_2184_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__15___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__15___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__15___redArg___closed__1);
if (v_isShared_2183_ == 0)
{
lean_ctor_set(v___x_2182_, 0, v___x_2184_);
v___x_2186_ = v___x_2182_;
goto v_reusejp_2185_;
}
else
{
lean_object* v_reuseFailAlloc_2192_; 
v_reuseFailAlloc_2192_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2192_, 0, v___x_2184_);
lean_ctor_set_uint64(v_reuseFailAlloc_2192_, sizeof(void*)*1, v_tid_2180_);
v___x_2186_ = v_reuseFailAlloc_2192_;
goto v_reusejp_2185_;
}
v_reusejp_2185_:
{
lean_object* v___x_2188_; 
if (v_isShared_2179_ == 0)
{
lean_ctor_set(v___x_2178_, 4, v___x_2186_);
v___x_2188_ = v___x_2178_;
goto v_reusejp_2187_;
}
else
{
lean_object* v_reuseFailAlloc_2191_; 
v_reuseFailAlloc_2191_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2191_, 0, v_env_2168_);
lean_ctor_set(v_reuseFailAlloc_2191_, 1, v_nextMacroScope_2169_);
lean_ctor_set(v_reuseFailAlloc_2191_, 2, v_ngen_2170_);
lean_ctor_set(v_reuseFailAlloc_2191_, 3, v_auxDeclNGen_2171_);
lean_ctor_set(v_reuseFailAlloc_2191_, 4, v___x_2186_);
lean_ctor_set(v_reuseFailAlloc_2191_, 5, v_cache_2172_);
lean_ctor_set(v_reuseFailAlloc_2191_, 6, v_recordedDeps_2173_);
lean_ctor_set(v_reuseFailAlloc_2191_, 7, v_messages_2174_);
lean_ctor_set(v_reuseFailAlloc_2191_, 8, v_infoState_2175_);
lean_ctor_set(v_reuseFailAlloc_2191_, 9, v_snapshotTasks_2176_);
v___x_2188_ = v_reuseFailAlloc_2191_;
goto v_reusejp_2187_;
}
v_reusejp_2187_:
{
lean_object* v___x_2189_; lean_object* v___x_2190_; 
v___x_2189_ = lean_st_ref_put(v___y_2161_, v___x_2188_);
v___x_2190_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2190_, 0, v_traces_2165_);
return v___x_2190_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__15___redArg___boxed(lean_object* v___y_2196_, lean_object* v___y_2197_){
_start:
{
lean_object* v_res_2198_; 
v_res_2198_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__15___redArg(v___y_2196_);
lean_dec(v___y_2196_);
return v_res_2198_;
}
}
static lean_object* _init_l_Lean_addTraceAsMessages___at___00main_spec__9___closed__0(void){
_start:
{
lean_object* v___x_2199_; lean_object* v___x_2200_; lean_object* v___x_2201_; 
v___x_2199_ = lean_box(0);
v___x_2200_ = lean_unsigned_to_nat(16u);
v___x_2201_ = lean_mk_array(v___x_2200_, v___x_2199_);
return v___x_2201_;
}
}
static lean_object* _init_l_Lean_addTraceAsMessages___at___00main_spec__9___closed__1(void){
_start:
{
lean_object* v___x_2202_; lean_object* v___x_2203_; lean_object* v_pos2traces_2204_; 
v___x_2202_ = lean_obj_once(&l_Lean_addTraceAsMessages___at___00main_spec__9___closed__0, &l_Lean_addTraceAsMessages___at___00main_spec__9___closed__0_once, _init_l_Lean_addTraceAsMessages___at___00main_spec__9___closed__0);
v___x_2203_ = lean_unsigned_to_nat(0u);
v_pos2traces_2204_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_pos2traces_2204_, 0, v___x_2203_);
lean_ctor_set(v_pos2traces_2204_, 1, v___x_2202_);
return v_pos2traces_2204_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___at___00main_spec__9(lean_object* v___y_2205_, lean_object* v___y_2206_){
_start:
{
lean_object* v_toCold_2211_; lean_object* v_options_2212_; lean_object* v___x_2213_; lean_object* v___x_2214_; 
v_toCold_2211_ = lean_ctor_get(v___y_2205_, 0);
v_options_2212_ = lean_ctor_get(v_toCold_2211_, 2);
v___x_2213_ = l_Lean_trace_profiler_output;
v___x_2214_ = l_Lean_Option_get_x3f___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__14(v_options_2212_, v___x_2213_);
if (lean_obj_tag(v___x_2214_) == 0)
{
lean_object* v___x_2215_; uint8_t v___x_2216_; 
v___x_2215_ = l_Lean_trace_profiler_serve;
v___x_2216_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Compiler_CSimpAttr_0__Lean_Compiler_CSimp_lintComputable_spec__2_spec__3_spec__4_spec__5(v_options_2212_, v___x_2215_);
if (v___x_2216_ == 0)
{
lean_object* v___x_2217_; lean_object* v_a_2218_; lean_object* v___x_2220_; uint8_t v_isShared_2221_; uint8_t v_isSharedCheck_2280_; 
v___x_2217_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__15___redArg(v___y_2206_);
v_a_2218_ = lean_ctor_get(v___x_2217_, 0);
v_isSharedCheck_2280_ = !lean_is_exclusive(v___x_2217_);
if (v_isSharedCheck_2280_ == 0)
{
v___x_2220_ = v___x_2217_;
v_isShared_2221_ = v_isSharedCheck_2280_;
goto v_resetjp_2219_;
}
else
{
lean_inc(v_a_2218_);
lean_dec(v___x_2217_);
v___x_2220_ = lean_box(0);
v_isShared_2221_ = v_isSharedCheck_2280_;
goto v_resetjp_2219_;
}
v_resetjp_2219_:
{
uint8_t v___x_2222_; 
v___x_2222_ = l_Lean_PersistentArray_isEmpty___redArg(v_a_2218_);
if (v___x_2222_ == 0)
{
lean_object* v___x_2223_; lean_object* v_pos2traces_2224_; lean_object* v___x_2225_; 
lean_del_object(v___x_2220_);
v___x_2223_ = lean_unsigned_to_nat(0u);
v_pos2traces_2224_ = lean_obj_once(&l_Lean_addTraceAsMessages___at___00main_spec__9___closed__1, &l_Lean_addTraceAsMessages___at___00main_spec__9___closed__1_once, _init_l_Lean_addTraceAsMessages___at___00main_spec__9___closed__1);
v___x_2225_ = l_Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18(v___x_2222_, v_a_2218_, v_pos2traces_2224_, v___y_2205_, v___y_2206_);
lean_dec(v_a_2218_);
if (lean_obj_tag(v___x_2225_) == 0)
{
lean_object* v_a_2226_; lean_object* v___y_2228_; lean_object* v___y_2242_; lean_object* v___y_2243_; lean_object* v___y_2244_; lean_object* v___y_2245_; lean_object* v___y_2248_; lean_object* v___y_2249_; lean_object* v___y_2250_; lean_object* v___y_2251_; lean_object* v___y_2254_; lean_object* v_size_2260_; lean_object* v_buckets_2261_; lean_object* v___x_2262_; lean_object* v___x_2263_; uint8_t v___x_2264_; 
v_a_2226_ = lean_ctor_get(v___x_2225_, 0);
lean_inc(v_a_2226_);
lean_dec_ref_known(v___x_2225_, 1);
v_size_2260_ = lean_ctor_get(v_a_2226_, 0);
lean_inc(v_size_2260_);
v_buckets_2261_ = lean_ctor_get(v_a_2226_, 1);
lean_inc_ref(v_buckets_2261_);
lean_dec(v_a_2226_);
v___x_2262_ = lean_mk_empty_array_with_capacity(v_size_2260_);
lean_dec(v_size_2260_);
v___x_2263_ = lean_array_get_size(v_buckets_2261_);
v___x_2264_ = lean_nat_dec_lt(v___x_2223_, v___x_2263_);
if (v___x_2264_ == 0)
{
lean_dec_ref(v_buckets_2261_);
v___y_2254_ = v___x_2262_;
goto v___jp_2253_;
}
else
{
size_t v___x_2265_; size_t v___x_2266_; lean_object* v___x_2267_; 
v___x_2265_ = ((size_t)0ULL);
v___x_2266_ = lean_usize_of_nat(v___x_2263_);
v___x_2267_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__22(v_buckets_2261_, v___x_2265_, v___x_2266_, v___x_2262_);
lean_dec_ref(v_buckets_2261_);
v___y_2254_ = v___x_2267_;
goto v___jp_2253_;
}
v___jp_2227_:
{
lean_object* v___x_2229_; size_t v_sz_2230_; size_t v___x_2231_; lean_object* v___x_2232_; 
v___x_2229_ = lean_box(0);
v_sz_2230_ = lean_array_size(v___y_2228_);
v___x_2231_ = ((size_t)0ULL);
v___x_2232_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__19(v___x_2216_, v___y_2228_, v_sz_2230_, v___x_2231_, v___x_2229_, v___y_2205_, v___y_2206_);
lean_dec_ref(v___y_2228_);
if (lean_obj_tag(v___x_2232_) == 0)
{
lean_object* v___x_2234_; uint8_t v_isShared_2235_; uint8_t v_isSharedCheck_2239_; 
v_isSharedCheck_2239_ = !lean_is_exclusive(v___x_2232_);
if (v_isSharedCheck_2239_ == 0)
{
lean_object* v_unused_2240_; 
v_unused_2240_ = lean_ctor_get(v___x_2232_, 0);
lean_dec(v_unused_2240_);
v___x_2234_ = v___x_2232_;
v_isShared_2235_ = v_isSharedCheck_2239_;
goto v_resetjp_2233_;
}
else
{
lean_dec(v___x_2232_);
v___x_2234_ = lean_box(0);
v_isShared_2235_ = v_isSharedCheck_2239_;
goto v_resetjp_2233_;
}
v_resetjp_2233_:
{
lean_object* v___x_2237_; 
if (v_isShared_2235_ == 0)
{
lean_ctor_set(v___x_2234_, 0, v___x_2229_);
v___x_2237_ = v___x_2234_;
goto v_reusejp_2236_;
}
else
{
lean_object* v_reuseFailAlloc_2238_; 
v_reuseFailAlloc_2238_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2238_, 0, v___x_2229_);
v___x_2237_ = v_reuseFailAlloc_2238_;
goto v_reusejp_2236_;
}
v_reusejp_2236_:
{
return v___x_2237_;
}
}
}
else
{
return v___x_2232_;
}
}
v___jp_2241_:
{
lean_object* v___x_2246_; 
v___x_2246_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__20___redArg(v___y_2244_, v___y_2242_, v___y_2243_, v___y_2245_);
lean_dec(v___y_2245_);
lean_dec(v___y_2244_);
v___y_2228_ = v___x_2246_;
goto v___jp_2227_;
}
v___jp_2247_:
{
uint8_t v___x_2252_; 
v___x_2252_ = lean_nat_dec_le(v___y_2251_, v___y_2249_);
if (v___x_2252_ == 0)
{
lean_dec(v___y_2249_);
lean_inc(v___y_2251_);
v___y_2242_ = v___y_2248_;
v___y_2243_ = v___y_2251_;
v___y_2244_ = v___y_2250_;
v___y_2245_ = v___y_2251_;
goto v___jp_2241_;
}
else
{
v___y_2242_ = v___y_2248_;
v___y_2243_ = v___y_2251_;
v___y_2244_ = v___y_2250_;
v___y_2245_ = v___y_2249_;
goto v___jp_2241_;
}
}
v___jp_2253_:
{
lean_object* v___x_2255_; uint8_t v___x_2256_; 
v___x_2255_ = lean_array_get_size(v___y_2254_);
v___x_2256_ = lean_nat_dec_eq(v___x_2255_, v___x_2223_);
if (v___x_2256_ == 0)
{
lean_object* v___x_2257_; lean_object* v___x_2258_; uint8_t v___x_2259_; 
v___x_2257_ = lean_unsigned_to_nat(1u);
v___x_2258_ = lean_nat_sub(v___x_2255_, v___x_2257_);
v___x_2259_ = lean_nat_dec_le(v___x_2223_, v___x_2258_);
if (v___x_2259_ == 0)
{
lean_inc(v___x_2258_);
v___y_2248_ = v___y_2254_;
v___y_2249_ = v___x_2258_;
v___y_2250_ = v___x_2255_;
v___y_2251_ = v___x_2258_;
goto v___jp_2247_;
}
else
{
v___y_2248_ = v___y_2254_;
v___y_2249_ = v___x_2258_;
v___y_2250_ = v___x_2255_;
v___y_2251_ = v___x_2223_;
goto v___jp_2247_;
}
}
else
{
v___y_2228_ = v___y_2254_;
goto v___jp_2227_;
}
}
}
else
{
lean_object* v_a_2268_; lean_object* v___x_2270_; uint8_t v_isShared_2271_; uint8_t v_isSharedCheck_2275_; 
v_a_2268_ = lean_ctor_get(v___x_2225_, 0);
v_isSharedCheck_2275_ = !lean_is_exclusive(v___x_2225_);
if (v_isSharedCheck_2275_ == 0)
{
v___x_2270_ = v___x_2225_;
v_isShared_2271_ = v_isSharedCheck_2275_;
goto v_resetjp_2269_;
}
else
{
lean_inc(v_a_2268_);
lean_dec(v___x_2225_);
v___x_2270_ = lean_box(0);
v_isShared_2271_ = v_isSharedCheck_2275_;
goto v_resetjp_2269_;
}
v_resetjp_2269_:
{
lean_object* v___x_2273_; 
if (v_isShared_2271_ == 0)
{
v___x_2273_ = v___x_2270_;
goto v_reusejp_2272_;
}
else
{
lean_object* v_reuseFailAlloc_2274_; 
v_reuseFailAlloc_2274_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2274_, 0, v_a_2268_);
v___x_2273_ = v_reuseFailAlloc_2274_;
goto v_reusejp_2272_;
}
v_reusejp_2272_:
{
return v___x_2273_;
}
}
}
}
else
{
lean_object* v___x_2276_; lean_object* v___x_2278_; 
lean_dec(v_a_2218_);
v___x_2276_ = lean_box(0);
if (v_isShared_2221_ == 0)
{
lean_ctor_set(v___x_2220_, 0, v___x_2276_);
v___x_2278_ = v___x_2220_;
goto v_reusejp_2277_;
}
else
{
lean_object* v_reuseFailAlloc_2279_; 
v_reuseFailAlloc_2279_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2279_, 0, v___x_2276_);
v___x_2278_ = v_reuseFailAlloc_2279_;
goto v_reusejp_2277_;
}
v_reusejp_2277_:
{
return v___x_2278_;
}
}
}
}
else
{
goto v___jp_2208_;
}
}
else
{
lean_dec_ref_known(v___x_2214_, 1);
goto v___jp_2208_;
}
v___jp_2208_:
{
lean_object* v___x_2209_; lean_object* v___x_2210_; 
v___x_2209_ = lean_box(0);
v___x_2210_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2210_, 0, v___x_2209_);
return v___x_2210_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTraceAsMessages___at___00main_spec__9___boxed(lean_object* v___y_2281_, lean_object* v___y_2282_, lean_object* v___y_2283_){
_start:
{
lean_object* v_res_2284_; 
v_res_2284_ = l_Lean_addTraceAsMessages___at___00main_spec__9(v___y_2281_, v___y_2282_);
lean_dec(v___y_2282_);
lean_dec_ref(v___y_2281_);
return v_res_2284_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__10(lean_object* v_as_2285_, size_t v_sz_2286_, size_t v_i_2287_, lean_object* v_b_2288_, lean_object* v___y_2289_, lean_object* v___y_2290_){
_start:
{
uint8_t v___x_2292_; 
v___x_2292_ = lean_usize_dec_lt(v_i_2287_, v_sz_2286_);
if (v___x_2292_ == 0)
{
lean_object* v___x_2293_; 
v___x_2293_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2293_, 0, v_b_2288_);
return v___x_2293_;
}
else
{
lean_object* v___x_2294_; lean_object* v_a_2295_; lean_object* v___x_2296_; lean_object* v___x_2297_; 
v___x_2294_ = lean_box(0);
v_a_2295_ = lean_array_uget_borrowed(v_as_2285_, v_i_2287_);
v___x_2296_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_2289_);
lean_inc(v_a_2295_);
v___x_2297_ = l_Lean_Compiler_LCNF_resumeCompilation(v_a_2295_, v___x_2296_, v___y_2289_, v___y_2290_);
if (lean_obj_tag(v___x_2297_) == 0)
{
lean_object* v___x_2298_; 
lean_dec_ref_known(v___x_2297_, 1);
v___x_2298_ = l_Lean_addTraceAsMessages___at___00main_spec__9(v___y_2289_, v___y_2290_);
if (lean_obj_tag(v___x_2298_) == 0)
{
size_t v___x_2299_; size_t v___x_2300_; 
lean_dec_ref_known(v___x_2298_, 1);
v___x_2299_ = ((size_t)1ULL);
v___x_2300_ = lean_usize_add(v_i_2287_, v___x_2299_);
v_i_2287_ = v___x_2300_;
v_b_2288_ = v___x_2294_;
goto _start;
}
else
{
return v___x_2298_;
}
}
else
{
lean_object* v_a_2302_; lean_object* v___x_2303_; 
v_a_2302_ = lean_ctor_get(v___x_2297_, 0);
lean_inc(v_a_2302_);
lean_dec_ref_known(v___x_2297_, 1);
v___x_2303_ = l_Lean_addTraceAsMessages___at___00main_spec__9(v___y_2289_, v___y_2290_);
if (lean_obj_tag(v___x_2303_) == 0)
{
lean_object* v___x_2305_; uint8_t v_isShared_2306_; uint8_t v_isSharedCheck_2310_; 
v_isSharedCheck_2310_ = !lean_is_exclusive(v___x_2303_);
if (v_isSharedCheck_2310_ == 0)
{
lean_object* v_unused_2311_; 
v_unused_2311_ = lean_ctor_get(v___x_2303_, 0);
lean_dec(v_unused_2311_);
v___x_2305_ = v___x_2303_;
v_isShared_2306_ = v_isSharedCheck_2310_;
goto v_resetjp_2304_;
}
else
{
lean_dec(v___x_2303_);
v___x_2305_ = lean_box(0);
v_isShared_2306_ = v_isSharedCheck_2310_;
goto v_resetjp_2304_;
}
v_resetjp_2304_:
{
lean_object* v___x_2308_; 
if (v_isShared_2306_ == 0)
{
lean_ctor_set_tag(v___x_2305_, 1);
lean_ctor_set(v___x_2305_, 0, v_a_2302_);
v___x_2308_ = v___x_2305_;
goto v_reusejp_2307_;
}
else
{
lean_object* v_reuseFailAlloc_2309_; 
v_reuseFailAlloc_2309_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2309_, 0, v_a_2302_);
v___x_2308_ = v_reuseFailAlloc_2309_;
goto v_reusejp_2307_;
}
v_reusejp_2307_:
{
return v___x_2308_;
}
}
}
else
{
lean_dec(v_a_2302_);
return v___x_2303_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__10___boxed(lean_object* v_as_2312_, lean_object* v_sz_2313_, lean_object* v_i_2314_, lean_object* v_b_2315_, lean_object* v___y_2316_, lean_object* v___y_2317_, lean_object* v___y_2318_){
_start:
{
size_t v_sz_boxed_2319_; size_t v_i_boxed_2320_; lean_object* v_res_2321_; 
v_sz_boxed_2319_ = lean_unbox_usize(v_sz_2313_);
lean_dec(v_sz_2313_);
v_i_boxed_2320_ = lean_unbox_usize(v_i_2314_);
lean_dec(v_i_2314_);
v_res_2321_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__10(v_as_2312_, v_sz_boxed_2319_, v_i_boxed_2320_, v_b_2315_, v___y_2316_, v___y_2317_);
lean_dec(v___y_2317_);
lean_dec_ref(v___y_2316_);
lean_dec_ref(v_as_2312_);
return v_res_2321_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__11_spec__25_spec__37_spec__50___redArg(lean_object* v_as_2322_, size_t v_sz_2323_, size_t v_i_2324_, lean_object* v_b_2325_, lean_object* v___y_2326_){
_start:
{
uint8_t v___x_2328_; 
v___x_2328_ = lean_usize_dec_lt(v_i_2324_, v_sz_2323_);
if (v___x_2328_ == 0)
{
lean_object* v___x_2329_; 
v___x_2329_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2329_, 0, v_b_2325_);
return v___x_2329_;
}
else
{
uint8_t v___x_2330_; lean_object* v_a_2331_; lean_object* v___x_2332_; lean_object* v_ref_2333_; lean_object* v___x_2334_; 
lean_dec_ref(v_b_2325_);
v___x_2330_ = 0;
v_a_2331_ = lean_array_uget_borrowed(v_as_2322_, v_i_2324_);
lean_inc(v_a_2331_);
v___x_2332_ = l_Lean_Message_toString(v_a_2331_, v___x_2330_);
v_ref_2333_ = lean_ctor_get(v___y_2326_, 2);
v___x_2334_ = l_IO_eprintln___at___00main_spec__6(v___x_2332_);
if (lean_obj_tag(v___x_2334_) == 0)
{
lean_object* v___x_2335_; size_t v___x_2336_; size_t v___x_2337_; 
lean_dec_ref_known(v___x_2334_, 1);
v___x_2335_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__7_spec__10_spec__13_spec__26___closed__0));
v___x_2336_ = ((size_t)1ULL);
v___x_2337_ = lean_usize_add(v_i_2324_, v___x_2336_);
v_i_2324_ = v___x_2337_;
v_b_2325_ = v___x_2335_;
goto _start;
}
else
{
lean_object* v_a_2339_; lean_object* v___x_2341_; uint8_t v_isShared_2342_; uint8_t v_isSharedCheck_2350_; 
v_a_2339_ = lean_ctor_get(v___x_2334_, 0);
v_isSharedCheck_2350_ = !lean_is_exclusive(v___x_2334_);
if (v_isSharedCheck_2350_ == 0)
{
v___x_2341_ = v___x_2334_;
v_isShared_2342_ = v_isSharedCheck_2350_;
goto v_resetjp_2340_;
}
else
{
lean_inc(v_a_2339_);
lean_dec(v___x_2334_);
v___x_2341_ = lean_box(0);
v_isShared_2342_ = v_isSharedCheck_2350_;
goto v_resetjp_2340_;
}
v_resetjp_2340_:
{
lean_object* v___x_2343_; lean_object* v___x_2344_; lean_object* v___x_2345_; lean_object* v___x_2346_; lean_object* v___x_2348_; 
v___x_2343_ = lean_io_error_to_string(v_a_2339_);
v___x_2344_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2344_, 0, v___x_2343_);
v___x_2345_ = l_Lean_MessageData_ofFormat(v___x_2344_);
lean_inc(v_ref_2333_);
v___x_2346_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2346_, 0, v_ref_2333_);
lean_ctor_set(v___x_2346_, 1, v___x_2345_);
if (v_isShared_2342_ == 0)
{
lean_ctor_set(v___x_2341_, 0, v___x_2346_);
v___x_2348_ = v___x_2341_;
goto v_reusejp_2347_;
}
else
{
lean_object* v_reuseFailAlloc_2349_; 
v_reuseFailAlloc_2349_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2349_, 0, v___x_2346_);
v___x_2348_ = v_reuseFailAlloc_2349_;
goto v_reusejp_2347_;
}
v_reusejp_2347_:
{
return v___x_2348_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__11_spec__25_spec__37_spec__50___redArg___boxed(lean_object* v_as_2351_, lean_object* v_sz_2352_, lean_object* v_i_2353_, lean_object* v_b_2354_, lean_object* v___y_2355_, lean_object* v___y_2356_){
_start:
{
size_t v_sz_boxed_2357_; size_t v_i_boxed_2358_; lean_object* v_res_2359_; 
v_sz_boxed_2357_ = lean_unbox_usize(v_sz_2352_);
lean_dec(v_sz_2352_);
v_i_boxed_2358_ = lean_unbox_usize(v_i_2353_);
lean_dec(v_i_2353_);
v_res_2359_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__11_spec__25_spec__37_spec__50___redArg(v_as_2351_, v_sz_boxed_2357_, v_i_boxed_2358_, v_b_2354_, v___y_2355_);
lean_dec_ref(v___y_2355_);
lean_dec_ref(v_as_2351_);
return v_res_2359_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__11_spec__25_spec__37(lean_object* v_as_2360_, size_t v_sz_2361_, size_t v_i_2362_, lean_object* v_b_2363_, lean_object* v___y_2364_, lean_object* v___y_2365_){
_start:
{
uint8_t v___x_2367_; 
v___x_2367_ = lean_usize_dec_lt(v_i_2362_, v_sz_2361_);
if (v___x_2367_ == 0)
{
lean_object* v___x_2368_; 
v___x_2368_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2368_, 0, v_b_2363_);
return v___x_2368_;
}
else
{
uint8_t v___x_2369_; lean_object* v_a_2370_; lean_object* v___x_2371_; lean_object* v_ref_2372_; lean_object* v___x_2373_; 
lean_dec_ref(v_b_2363_);
v___x_2369_ = 0;
v_a_2370_ = lean_array_uget_borrowed(v_as_2360_, v_i_2362_);
lean_inc(v_a_2370_);
v___x_2371_ = l_Lean_Message_toString(v_a_2370_, v___x_2369_);
v_ref_2372_ = lean_ctor_get(v___y_2364_, 2);
v___x_2373_ = l_IO_eprintln___at___00main_spec__6(v___x_2371_);
if (lean_obj_tag(v___x_2373_) == 0)
{
lean_object* v___x_2374_; size_t v___x_2375_; size_t v___x_2376_; lean_object* v___x_2377_; 
lean_dec_ref_known(v___x_2373_, 1);
v___x_2374_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__7_spec__10_spec__13_spec__26___closed__0));
v___x_2375_ = ((size_t)1ULL);
v___x_2376_ = lean_usize_add(v_i_2362_, v___x_2375_);
v___x_2377_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__11_spec__25_spec__37_spec__50___redArg(v_as_2360_, v_sz_2361_, v___x_2376_, v___x_2374_, v___y_2364_);
return v___x_2377_;
}
else
{
lean_object* v_a_2378_; lean_object* v___x_2380_; uint8_t v_isShared_2381_; uint8_t v_isSharedCheck_2389_; 
v_a_2378_ = lean_ctor_get(v___x_2373_, 0);
v_isSharedCheck_2389_ = !lean_is_exclusive(v___x_2373_);
if (v_isSharedCheck_2389_ == 0)
{
v___x_2380_ = v___x_2373_;
v_isShared_2381_ = v_isSharedCheck_2389_;
goto v_resetjp_2379_;
}
else
{
lean_inc(v_a_2378_);
lean_dec(v___x_2373_);
v___x_2380_ = lean_box(0);
v_isShared_2381_ = v_isSharedCheck_2389_;
goto v_resetjp_2379_;
}
v_resetjp_2379_:
{
lean_object* v___x_2382_; lean_object* v___x_2383_; lean_object* v___x_2384_; lean_object* v___x_2385_; lean_object* v___x_2387_; 
v___x_2382_ = lean_io_error_to_string(v_a_2378_);
v___x_2383_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2383_, 0, v___x_2382_);
v___x_2384_ = l_Lean_MessageData_ofFormat(v___x_2383_);
lean_inc(v_ref_2372_);
v___x_2385_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2385_, 0, v_ref_2372_);
lean_ctor_set(v___x_2385_, 1, v___x_2384_);
if (v_isShared_2381_ == 0)
{
lean_ctor_set(v___x_2380_, 0, v___x_2385_);
v___x_2387_ = v___x_2380_;
goto v_reusejp_2386_;
}
else
{
lean_object* v_reuseFailAlloc_2388_; 
v_reuseFailAlloc_2388_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2388_, 0, v___x_2385_);
v___x_2387_ = v_reuseFailAlloc_2388_;
goto v_reusejp_2386_;
}
v_reusejp_2386_:
{
return v___x_2387_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__11_spec__25_spec__37___boxed(lean_object* v_as_2390_, lean_object* v_sz_2391_, lean_object* v_i_2392_, lean_object* v_b_2393_, lean_object* v___y_2394_, lean_object* v___y_2395_, lean_object* v___y_2396_){
_start:
{
size_t v_sz_boxed_2397_; size_t v_i_boxed_2398_; lean_object* v_res_2399_; 
v_sz_boxed_2397_ = lean_unbox_usize(v_sz_2391_);
lean_dec(v_sz_2391_);
v_i_boxed_2398_ = lean_unbox_usize(v_i_2392_);
lean_dec(v_i_2392_);
v_res_2399_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__11_spec__25_spec__37(v_as_2390_, v_sz_boxed_2397_, v_i_boxed_2398_, v_b_2393_, v___y_2394_, v___y_2395_);
lean_dec(v___y_2395_);
lean_dec_ref(v___y_2394_);
lean_dec_ref(v_as_2390_);
return v_res_2399_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__11_spec__25(lean_object* v_init_2400_, lean_object* v_n_2401_, lean_object* v_b_2402_, lean_object* v___y_2403_, lean_object* v___y_2404_){
_start:
{
if (lean_obj_tag(v_n_2401_) == 0)
{
lean_object* v_cs_2406_; lean_object* v___x_2407_; lean_object* v___x_2408_; size_t v_sz_2409_; size_t v___x_2410_; lean_object* v___x_2411_; 
v_cs_2406_ = lean_ctor_get(v_n_2401_, 0);
v___x_2407_ = lean_box(0);
v___x_2408_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2408_, 0, v___x_2407_);
lean_ctor_set(v___x_2408_, 1, v_b_2402_);
v_sz_2409_ = lean_array_size(v_cs_2406_);
v___x_2410_ = ((size_t)0ULL);
v___x_2411_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__11_spec__25_spec__36(v_init_2400_, v_cs_2406_, v_sz_2409_, v___x_2410_, v___x_2408_, v___y_2403_, v___y_2404_);
if (lean_obj_tag(v___x_2411_) == 0)
{
lean_object* v_a_2412_; lean_object* v___x_2414_; uint8_t v_isShared_2415_; uint8_t v_isSharedCheck_2426_; 
v_a_2412_ = lean_ctor_get(v___x_2411_, 0);
v_isSharedCheck_2426_ = !lean_is_exclusive(v___x_2411_);
if (v_isSharedCheck_2426_ == 0)
{
v___x_2414_ = v___x_2411_;
v_isShared_2415_ = v_isSharedCheck_2426_;
goto v_resetjp_2413_;
}
else
{
lean_inc(v_a_2412_);
lean_dec(v___x_2411_);
v___x_2414_ = lean_box(0);
v_isShared_2415_ = v_isSharedCheck_2426_;
goto v_resetjp_2413_;
}
v_resetjp_2413_:
{
lean_object* v_fst_2416_; 
v_fst_2416_ = lean_ctor_get(v_a_2412_, 0);
if (lean_obj_tag(v_fst_2416_) == 0)
{
lean_object* v_snd_2417_; lean_object* v___x_2418_; lean_object* v___x_2420_; 
v_snd_2417_ = lean_ctor_get(v_a_2412_, 1);
lean_inc(v_snd_2417_);
lean_dec(v_a_2412_);
v___x_2418_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2418_, 0, v_snd_2417_);
if (v_isShared_2415_ == 0)
{
lean_ctor_set(v___x_2414_, 0, v___x_2418_);
v___x_2420_ = v___x_2414_;
goto v_reusejp_2419_;
}
else
{
lean_object* v_reuseFailAlloc_2421_; 
v_reuseFailAlloc_2421_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2421_, 0, v___x_2418_);
v___x_2420_ = v_reuseFailAlloc_2421_;
goto v_reusejp_2419_;
}
v_reusejp_2419_:
{
return v___x_2420_;
}
}
else
{
lean_object* v_val_2422_; lean_object* v___x_2424_; 
lean_inc_ref(v_fst_2416_);
lean_dec(v_a_2412_);
v_val_2422_ = lean_ctor_get(v_fst_2416_, 0);
lean_inc(v_val_2422_);
lean_dec_ref_known(v_fst_2416_, 1);
if (v_isShared_2415_ == 0)
{
lean_ctor_set(v___x_2414_, 0, v_val_2422_);
v___x_2424_ = v___x_2414_;
goto v_reusejp_2423_;
}
else
{
lean_object* v_reuseFailAlloc_2425_; 
v_reuseFailAlloc_2425_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2425_, 0, v_val_2422_);
v___x_2424_ = v_reuseFailAlloc_2425_;
goto v_reusejp_2423_;
}
v_reusejp_2423_:
{
return v___x_2424_;
}
}
}
}
else
{
lean_object* v_a_2427_; lean_object* v___x_2429_; uint8_t v_isShared_2430_; uint8_t v_isSharedCheck_2434_; 
v_a_2427_ = lean_ctor_get(v___x_2411_, 0);
v_isSharedCheck_2434_ = !lean_is_exclusive(v___x_2411_);
if (v_isSharedCheck_2434_ == 0)
{
v___x_2429_ = v___x_2411_;
v_isShared_2430_ = v_isSharedCheck_2434_;
goto v_resetjp_2428_;
}
else
{
lean_inc(v_a_2427_);
lean_dec(v___x_2411_);
v___x_2429_ = lean_box(0);
v_isShared_2430_ = v_isSharedCheck_2434_;
goto v_resetjp_2428_;
}
v_resetjp_2428_:
{
lean_object* v___x_2432_; 
if (v_isShared_2430_ == 0)
{
v___x_2432_ = v___x_2429_;
goto v_reusejp_2431_;
}
else
{
lean_object* v_reuseFailAlloc_2433_; 
v_reuseFailAlloc_2433_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2433_, 0, v_a_2427_);
v___x_2432_ = v_reuseFailAlloc_2433_;
goto v_reusejp_2431_;
}
v_reusejp_2431_:
{
return v___x_2432_;
}
}
}
}
else
{
lean_object* v_vs_2435_; lean_object* v___x_2436_; lean_object* v___x_2437_; size_t v_sz_2438_; size_t v___x_2439_; lean_object* v___x_2440_; 
v_vs_2435_ = lean_ctor_get(v_n_2401_, 0);
v___x_2436_ = lean_box(0);
v___x_2437_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2437_, 0, v___x_2436_);
lean_ctor_set(v___x_2437_, 1, v_b_2402_);
v_sz_2438_ = lean_array_size(v_vs_2435_);
v___x_2439_ = ((size_t)0ULL);
v___x_2440_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__11_spec__25_spec__37(v_vs_2435_, v_sz_2438_, v___x_2439_, v___x_2437_, v___y_2403_, v___y_2404_);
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
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__11_spec__25_spec__36(lean_object* v_init_2464_, lean_object* v_as_2465_, size_t v_sz_2466_, size_t v_i_2467_, lean_object* v_b_2468_, lean_object* v___y_2469_, lean_object* v___y_2470_){
_start:
{
uint8_t v___x_2472_; 
v___x_2472_ = lean_usize_dec_lt(v_i_2467_, v_sz_2466_);
if (v___x_2472_ == 0)
{
lean_object* v___x_2473_; 
v___x_2473_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2473_, 0, v_b_2468_);
return v___x_2473_;
}
else
{
lean_object* v_snd_2474_; lean_object* v___x_2476_; uint8_t v_isShared_2477_; uint8_t v_isSharedCheck_2508_; 
v_snd_2474_ = lean_ctor_get(v_b_2468_, 1);
v_isSharedCheck_2508_ = !lean_is_exclusive(v_b_2468_);
if (v_isSharedCheck_2508_ == 0)
{
lean_object* v_unused_2509_; 
v_unused_2509_ = lean_ctor_get(v_b_2468_, 0);
lean_dec(v_unused_2509_);
v___x_2476_ = v_b_2468_;
v_isShared_2477_ = v_isSharedCheck_2508_;
goto v_resetjp_2475_;
}
else
{
lean_inc(v_snd_2474_);
lean_dec(v_b_2468_);
v___x_2476_ = lean_box(0);
v_isShared_2477_ = v_isSharedCheck_2508_;
goto v_resetjp_2475_;
}
v_resetjp_2475_:
{
lean_object* v___x_2478_; lean_object* v_a_2479_; lean_object* v___x_2480_; 
v___x_2478_ = lean_box(0);
v_a_2479_ = lean_array_uget_borrowed(v_as_2465_, v_i_2467_);
lean_inc(v_snd_2474_);
v___x_2480_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__11_spec__25(v_init_2464_, v_a_2479_, v_snd_2474_, v___y_2469_, v___y_2470_);
if (lean_obj_tag(v___x_2480_) == 0)
{
lean_object* v_a_2481_; lean_object* v___x_2483_; uint8_t v_isShared_2484_; uint8_t v_isSharedCheck_2499_; 
v_a_2481_ = lean_ctor_get(v___x_2480_, 0);
v_isSharedCheck_2499_ = !lean_is_exclusive(v___x_2480_);
if (v_isSharedCheck_2499_ == 0)
{
v___x_2483_ = v___x_2480_;
v_isShared_2484_ = v_isSharedCheck_2499_;
goto v_resetjp_2482_;
}
else
{
lean_inc(v_a_2481_);
lean_dec(v___x_2480_);
v___x_2483_ = lean_box(0);
v_isShared_2484_ = v_isSharedCheck_2499_;
goto v_resetjp_2482_;
}
v_resetjp_2482_:
{
if (lean_obj_tag(v_a_2481_) == 0)
{
lean_object* v___x_2485_; lean_object* v___x_2487_; 
v___x_2485_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2485_, 0, v_a_2481_);
if (v_isShared_2477_ == 0)
{
lean_ctor_set(v___x_2476_, 0, v___x_2485_);
v___x_2487_ = v___x_2476_;
goto v_reusejp_2486_;
}
else
{
lean_object* v_reuseFailAlloc_2491_; 
v_reuseFailAlloc_2491_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2491_, 0, v___x_2485_);
lean_ctor_set(v_reuseFailAlloc_2491_, 1, v_snd_2474_);
v___x_2487_ = v_reuseFailAlloc_2491_;
goto v_reusejp_2486_;
}
v_reusejp_2486_:
{
lean_object* v___x_2489_; 
if (v_isShared_2484_ == 0)
{
lean_ctor_set(v___x_2483_, 0, v___x_2487_);
v___x_2489_ = v___x_2483_;
goto v_reusejp_2488_;
}
else
{
lean_object* v_reuseFailAlloc_2490_; 
v_reuseFailAlloc_2490_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2490_, 0, v___x_2487_);
v___x_2489_ = v_reuseFailAlloc_2490_;
goto v_reusejp_2488_;
}
v_reusejp_2488_:
{
return v___x_2489_;
}
}
}
else
{
lean_object* v_a_2492_; lean_object* v___x_2494_; 
lean_del_object(v___x_2483_);
lean_dec(v_snd_2474_);
v_a_2492_ = lean_ctor_get(v_a_2481_, 0);
lean_inc(v_a_2492_);
lean_dec_ref_known(v_a_2481_, 1);
if (v_isShared_2477_ == 0)
{
lean_ctor_set(v___x_2476_, 1, v_a_2492_);
lean_ctor_set(v___x_2476_, 0, v___x_2478_);
v___x_2494_ = v___x_2476_;
goto v_reusejp_2493_;
}
else
{
lean_object* v_reuseFailAlloc_2498_; 
v_reuseFailAlloc_2498_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2498_, 0, v___x_2478_);
lean_ctor_set(v_reuseFailAlloc_2498_, 1, v_a_2492_);
v___x_2494_ = v_reuseFailAlloc_2498_;
goto v_reusejp_2493_;
}
v_reusejp_2493_:
{
size_t v___x_2495_; size_t v___x_2496_; 
v___x_2495_ = ((size_t)1ULL);
v___x_2496_ = lean_usize_add(v_i_2467_, v___x_2495_);
v_i_2467_ = v___x_2496_;
v_b_2468_ = v___x_2494_;
goto _start;
}
}
}
}
else
{
lean_object* v_a_2500_; lean_object* v___x_2502_; uint8_t v_isShared_2503_; uint8_t v_isSharedCheck_2507_; 
lean_del_object(v___x_2476_);
lean_dec(v_snd_2474_);
v_a_2500_ = lean_ctor_get(v___x_2480_, 0);
v_isSharedCheck_2507_ = !lean_is_exclusive(v___x_2480_);
if (v_isSharedCheck_2507_ == 0)
{
v___x_2502_ = v___x_2480_;
v_isShared_2503_ = v_isSharedCheck_2507_;
goto v_resetjp_2501_;
}
else
{
lean_inc(v_a_2500_);
lean_dec(v___x_2480_);
v___x_2502_ = lean_box(0);
v_isShared_2503_ = v_isSharedCheck_2507_;
goto v_resetjp_2501_;
}
v_resetjp_2501_:
{
lean_object* v___x_2505_; 
if (v_isShared_2503_ == 0)
{
v___x_2505_ = v___x_2502_;
goto v_reusejp_2504_;
}
else
{
lean_object* v_reuseFailAlloc_2506_; 
v_reuseFailAlloc_2506_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2506_, 0, v_a_2500_);
v___x_2505_ = v_reuseFailAlloc_2506_;
goto v_reusejp_2504_;
}
v_reusejp_2504_:
{
return v___x_2505_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__11_spec__25_spec__36___boxed(lean_object* v_init_2510_, lean_object* v_as_2511_, lean_object* v_sz_2512_, lean_object* v_i_2513_, lean_object* v_b_2514_, lean_object* v___y_2515_, lean_object* v___y_2516_, lean_object* v___y_2517_){
_start:
{
size_t v_sz_boxed_2518_; size_t v_i_boxed_2519_; lean_object* v_res_2520_; 
v_sz_boxed_2518_ = lean_unbox_usize(v_sz_2512_);
lean_dec(v_sz_2512_);
v_i_boxed_2519_ = lean_unbox_usize(v_i_2513_);
lean_dec(v_i_2513_);
v_res_2520_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__11_spec__25_spec__36(v_init_2510_, v_as_2511_, v_sz_boxed_2518_, v_i_boxed_2519_, v_b_2514_, v___y_2515_, v___y_2516_);
lean_dec(v___y_2516_);
lean_dec_ref(v___y_2515_);
lean_dec_ref(v_as_2511_);
return v_res_2520_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__11_spec__25___boxed(lean_object* v_init_2521_, lean_object* v_n_2522_, lean_object* v_b_2523_, lean_object* v___y_2524_, lean_object* v___y_2525_, lean_object* v___y_2526_){
_start:
{
lean_object* v_res_2527_; 
v_res_2527_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__11_spec__25(v_init_2521_, v_n_2522_, v_b_2523_, v___y_2524_, v___y_2525_);
lean_dec(v___y_2525_);
lean_dec_ref(v___y_2524_);
lean_dec_ref(v_n_2522_);
return v_res_2527_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__11_spec__26_spec__39___redArg(lean_object* v_as_2528_, size_t v_sz_2529_, size_t v_i_2530_, lean_object* v_b_2531_, lean_object* v___y_2532_){
_start:
{
uint8_t v___x_2534_; 
v___x_2534_ = lean_usize_dec_lt(v_i_2530_, v_sz_2529_);
if (v___x_2534_ == 0)
{
lean_object* v___x_2535_; 
v___x_2535_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2535_, 0, v_b_2531_);
return v___x_2535_;
}
else
{
uint8_t v___x_2536_; lean_object* v_a_2537_; lean_object* v___x_2538_; lean_object* v_ref_2539_; lean_object* v___x_2540_; 
lean_dec_ref(v_b_2531_);
v___x_2536_ = 0;
v_a_2537_ = lean_array_uget_borrowed(v_as_2528_, v_i_2530_);
lean_inc(v_a_2537_);
v___x_2538_ = l_Lean_Message_toString(v_a_2537_, v___x_2536_);
v_ref_2539_ = lean_ctor_get(v___y_2532_, 2);
v___x_2540_ = l_IO_eprintln___at___00main_spec__6(v___x_2538_);
if (lean_obj_tag(v___x_2540_) == 0)
{
lean_object* v___x_2541_; size_t v___x_2542_; size_t v___x_2543_; 
lean_dec_ref_known(v___x_2540_, 1);
v___x_2541_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__7_spec__11_spec__15___closed__0));
v___x_2542_ = ((size_t)1ULL);
v___x_2543_ = lean_usize_add(v_i_2530_, v___x_2542_);
v_i_2530_ = v___x_2543_;
v_b_2531_ = v___x_2541_;
goto _start;
}
else
{
lean_object* v_a_2545_; lean_object* v___x_2547_; uint8_t v_isShared_2548_; uint8_t v_isSharedCheck_2556_; 
v_a_2545_ = lean_ctor_get(v___x_2540_, 0);
v_isSharedCheck_2556_ = !lean_is_exclusive(v___x_2540_);
if (v_isSharedCheck_2556_ == 0)
{
v___x_2547_ = v___x_2540_;
v_isShared_2548_ = v_isSharedCheck_2556_;
goto v_resetjp_2546_;
}
else
{
lean_inc(v_a_2545_);
lean_dec(v___x_2540_);
v___x_2547_ = lean_box(0);
v_isShared_2548_ = v_isSharedCheck_2556_;
goto v_resetjp_2546_;
}
v_resetjp_2546_:
{
lean_object* v___x_2549_; lean_object* v___x_2550_; lean_object* v___x_2551_; lean_object* v___x_2552_; lean_object* v___x_2554_; 
v___x_2549_ = lean_io_error_to_string(v_a_2545_);
v___x_2550_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2550_, 0, v___x_2549_);
v___x_2551_ = l_Lean_MessageData_ofFormat(v___x_2550_);
lean_inc(v_ref_2539_);
v___x_2552_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2552_, 0, v_ref_2539_);
lean_ctor_set(v___x_2552_, 1, v___x_2551_);
if (v_isShared_2548_ == 0)
{
lean_ctor_set(v___x_2547_, 0, v___x_2552_);
v___x_2554_ = v___x_2547_;
goto v_reusejp_2553_;
}
else
{
lean_object* v_reuseFailAlloc_2555_; 
v_reuseFailAlloc_2555_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2555_, 0, v___x_2552_);
v___x_2554_ = v_reuseFailAlloc_2555_;
goto v_reusejp_2553_;
}
v_reusejp_2553_:
{
return v___x_2554_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__11_spec__26_spec__39___redArg___boxed(lean_object* v_as_2557_, lean_object* v_sz_2558_, lean_object* v_i_2559_, lean_object* v_b_2560_, lean_object* v___y_2561_, lean_object* v___y_2562_){
_start:
{
size_t v_sz_boxed_2563_; size_t v_i_boxed_2564_; lean_object* v_res_2565_; 
v_sz_boxed_2563_ = lean_unbox_usize(v_sz_2558_);
lean_dec(v_sz_2558_);
v_i_boxed_2564_ = lean_unbox_usize(v_i_2559_);
lean_dec(v_i_2559_);
v_res_2565_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__11_spec__26_spec__39___redArg(v_as_2557_, v_sz_boxed_2563_, v_i_boxed_2564_, v_b_2560_, v___y_2561_);
lean_dec_ref(v___y_2561_);
lean_dec_ref(v_as_2557_);
return v_res_2565_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__11_spec__26(lean_object* v_as_2566_, size_t v_sz_2567_, size_t v_i_2568_, lean_object* v_b_2569_, lean_object* v___y_2570_, lean_object* v___y_2571_){
_start:
{
uint8_t v___x_2573_; 
v___x_2573_ = lean_usize_dec_lt(v_i_2568_, v_sz_2567_);
if (v___x_2573_ == 0)
{
lean_object* v___x_2574_; 
v___x_2574_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2574_, 0, v_b_2569_);
return v___x_2574_;
}
else
{
uint8_t v___x_2575_; lean_object* v_a_2576_; lean_object* v___x_2577_; lean_object* v_ref_2578_; lean_object* v___x_2579_; 
lean_dec_ref(v_b_2569_);
v___x_2575_ = 0;
v_a_2576_ = lean_array_uget_borrowed(v_as_2566_, v_i_2568_);
lean_inc(v_a_2576_);
v___x_2577_ = l_Lean_Message_toString(v_a_2576_, v___x_2575_);
v_ref_2578_ = lean_ctor_get(v___y_2570_, 2);
v___x_2579_ = l_IO_eprintln___at___00main_spec__6(v___x_2577_);
if (lean_obj_tag(v___x_2579_) == 0)
{
lean_object* v___x_2580_; size_t v___x_2581_; size_t v___x_2582_; lean_object* v___x_2583_; 
lean_dec_ref_known(v___x_2579_, 1);
v___x_2580_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__7_spec__11_spec__15___closed__0));
v___x_2581_ = ((size_t)1ULL);
v___x_2582_ = lean_usize_add(v_i_2568_, v___x_2581_);
v___x_2583_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__11_spec__26_spec__39___redArg(v_as_2566_, v_sz_2567_, v___x_2582_, v___x_2580_, v___y_2570_);
return v___x_2583_;
}
else
{
lean_object* v_a_2584_; lean_object* v___x_2586_; uint8_t v_isShared_2587_; uint8_t v_isSharedCheck_2595_; 
v_a_2584_ = lean_ctor_get(v___x_2579_, 0);
v_isSharedCheck_2595_ = !lean_is_exclusive(v___x_2579_);
if (v_isSharedCheck_2595_ == 0)
{
v___x_2586_ = v___x_2579_;
v_isShared_2587_ = v_isSharedCheck_2595_;
goto v_resetjp_2585_;
}
else
{
lean_inc(v_a_2584_);
lean_dec(v___x_2579_);
v___x_2586_ = lean_box(0);
v_isShared_2587_ = v_isSharedCheck_2595_;
goto v_resetjp_2585_;
}
v_resetjp_2585_:
{
lean_object* v___x_2588_; lean_object* v___x_2589_; lean_object* v___x_2590_; lean_object* v___x_2591_; lean_object* v___x_2593_; 
v___x_2588_ = lean_io_error_to_string(v_a_2584_);
v___x_2589_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2589_, 0, v___x_2588_);
v___x_2590_ = l_Lean_MessageData_ofFormat(v___x_2589_);
lean_inc(v_ref_2578_);
v___x_2591_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2591_, 0, v_ref_2578_);
lean_ctor_set(v___x_2591_, 1, v___x_2590_);
if (v_isShared_2587_ == 0)
{
lean_ctor_set(v___x_2586_, 0, v___x_2591_);
v___x_2593_ = v___x_2586_;
goto v_reusejp_2592_;
}
else
{
lean_object* v_reuseFailAlloc_2594_; 
v_reuseFailAlloc_2594_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2594_, 0, v___x_2591_);
v___x_2593_ = v_reuseFailAlloc_2594_;
goto v_reusejp_2592_;
}
v_reusejp_2592_:
{
return v___x_2593_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__11_spec__26___boxed(lean_object* v_as_2596_, lean_object* v_sz_2597_, lean_object* v_i_2598_, lean_object* v_b_2599_, lean_object* v___y_2600_, lean_object* v___y_2601_, lean_object* v___y_2602_){
_start:
{
size_t v_sz_boxed_2603_; size_t v_i_boxed_2604_; lean_object* v_res_2605_; 
v_sz_boxed_2603_ = lean_unbox_usize(v_sz_2597_);
lean_dec(v_sz_2597_);
v_i_boxed_2604_ = lean_unbox_usize(v_i_2598_);
lean_dec(v_i_2598_);
v_res_2605_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__11_spec__26(v_as_2596_, v_sz_boxed_2603_, v_i_boxed_2604_, v_b_2599_, v___y_2600_, v___y_2601_);
lean_dec(v___y_2601_);
lean_dec_ref(v___y_2600_);
lean_dec_ref(v_as_2596_);
return v_res_2605_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00main_spec__11(lean_object* v_t_2606_, lean_object* v_init_2607_, lean_object* v___y_2608_, lean_object* v___y_2609_){
_start:
{
lean_object* v_root_2611_; lean_object* v_tail_2612_; lean_object* v___x_2613_; 
v_root_2611_ = lean_ctor_get(v_t_2606_, 0);
v_tail_2612_ = lean_ctor_get(v_t_2606_, 1);
v___x_2613_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__11_spec__25(v_init_2607_, v_root_2611_, v_init_2607_, v___y_2608_, v___y_2609_);
if (lean_obj_tag(v___x_2613_) == 0)
{
lean_object* v_a_2614_; lean_object* v___x_2616_; uint8_t v_isShared_2617_; uint8_t v_isSharedCheck_2650_; 
v_a_2614_ = lean_ctor_get(v___x_2613_, 0);
v_isSharedCheck_2650_ = !lean_is_exclusive(v___x_2613_);
if (v_isSharedCheck_2650_ == 0)
{
v___x_2616_ = v___x_2613_;
v_isShared_2617_ = v_isSharedCheck_2650_;
goto v_resetjp_2615_;
}
else
{
lean_inc(v_a_2614_);
lean_dec(v___x_2613_);
v___x_2616_ = lean_box(0);
v_isShared_2617_ = v_isSharedCheck_2650_;
goto v_resetjp_2615_;
}
v_resetjp_2615_:
{
if (lean_obj_tag(v_a_2614_) == 0)
{
lean_object* v_a_2618_; lean_object* v___x_2620_; 
v_a_2618_ = lean_ctor_get(v_a_2614_, 0);
lean_inc(v_a_2618_);
lean_dec_ref_known(v_a_2614_, 1);
if (v_isShared_2617_ == 0)
{
lean_ctor_set(v___x_2616_, 0, v_a_2618_);
v___x_2620_ = v___x_2616_;
goto v_reusejp_2619_;
}
else
{
lean_object* v_reuseFailAlloc_2621_; 
v_reuseFailAlloc_2621_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2621_, 0, v_a_2618_);
v___x_2620_ = v_reuseFailAlloc_2621_;
goto v_reusejp_2619_;
}
v_reusejp_2619_:
{
return v___x_2620_;
}
}
else
{
lean_object* v_a_2622_; lean_object* v___x_2623_; lean_object* v___x_2624_; size_t v_sz_2625_; size_t v___x_2626_; lean_object* v___x_2627_; 
lean_del_object(v___x_2616_);
v_a_2622_ = lean_ctor_get(v_a_2614_, 0);
lean_inc(v_a_2622_);
lean_dec_ref_known(v_a_2614_, 1);
v___x_2623_ = lean_box(0);
v___x_2624_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2624_, 0, v___x_2623_);
lean_ctor_set(v___x_2624_, 1, v_a_2622_);
v_sz_2625_ = lean_array_size(v_tail_2612_);
v___x_2626_ = ((size_t)0ULL);
v___x_2627_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__11_spec__26(v_tail_2612_, v_sz_2625_, v___x_2626_, v___x_2624_, v___y_2608_, v___y_2609_);
if (lean_obj_tag(v___x_2627_) == 0)
{
lean_object* v_a_2628_; lean_object* v___x_2630_; uint8_t v_isShared_2631_; uint8_t v_isSharedCheck_2641_; 
v_a_2628_ = lean_ctor_get(v___x_2627_, 0);
v_isSharedCheck_2641_ = !lean_is_exclusive(v___x_2627_);
if (v_isSharedCheck_2641_ == 0)
{
v___x_2630_ = v___x_2627_;
v_isShared_2631_ = v_isSharedCheck_2641_;
goto v_resetjp_2629_;
}
else
{
lean_inc(v_a_2628_);
lean_dec(v___x_2627_);
v___x_2630_ = lean_box(0);
v_isShared_2631_ = v_isSharedCheck_2641_;
goto v_resetjp_2629_;
}
v_resetjp_2629_:
{
lean_object* v_fst_2632_; 
v_fst_2632_ = lean_ctor_get(v_a_2628_, 0);
if (lean_obj_tag(v_fst_2632_) == 0)
{
lean_object* v_snd_2633_; lean_object* v___x_2635_; 
v_snd_2633_ = lean_ctor_get(v_a_2628_, 1);
lean_inc(v_snd_2633_);
lean_dec(v_a_2628_);
if (v_isShared_2631_ == 0)
{
lean_ctor_set(v___x_2630_, 0, v_snd_2633_);
v___x_2635_ = v___x_2630_;
goto v_reusejp_2634_;
}
else
{
lean_object* v_reuseFailAlloc_2636_; 
v_reuseFailAlloc_2636_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2636_, 0, v_snd_2633_);
v___x_2635_ = v_reuseFailAlloc_2636_;
goto v_reusejp_2634_;
}
v_reusejp_2634_:
{
return v___x_2635_;
}
}
else
{
lean_object* v_val_2637_; lean_object* v___x_2639_; 
lean_inc_ref(v_fst_2632_);
lean_dec(v_a_2628_);
v_val_2637_ = lean_ctor_get(v_fst_2632_, 0);
lean_inc(v_val_2637_);
lean_dec_ref_known(v_fst_2632_, 1);
if (v_isShared_2631_ == 0)
{
lean_ctor_set(v___x_2630_, 0, v_val_2637_);
v___x_2639_ = v___x_2630_;
goto v_reusejp_2638_;
}
else
{
lean_object* v_reuseFailAlloc_2640_; 
v_reuseFailAlloc_2640_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2640_, 0, v_val_2637_);
v___x_2639_ = v_reuseFailAlloc_2640_;
goto v_reusejp_2638_;
}
v_reusejp_2638_:
{
return v___x_2639_;
}
}
}
}
else
{
lean_object* v_a_2642_; lean_object* v___x_2644_; uint8_t v_isShared_2645_; uint8_t v_isSharedCheck_2649_; 
v_a_2642_ = lean_ctor_get(v___x_2627_, 0);
v_isSharedCheck_2649_ = !lean_is_exclusive(v___x_2627_);
if (v_isSharedCheck_2649_ == 0)
{
v___x_2644_ = v___x_2627_;
v_isShared_2645_ = v_isSharedCheck_2649_;
goto v_resetjp_2643_;
}
else
{
lean_inc(v_a_2642_);
lean_dec(v___x_2627_);
v___x_2644_ = lean_box(0);
v_isShared_2645_ = v_isSharedCheck_2649_;
goto v_resetjp_2643_;
}
v_resetjp_2643_:
{
lean_object* v___x_2647_; 
if (v_isShared_2645_ == 0)
{
v___x_2647_ = v___x_2644_;
goto v_reusejp_2646_;
}
else
{
lean_object* v_reuseFailAlloc_2648_; 
v_reuseFailAlloc_2648_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2648_, 0, v_a_2642_);
v___x_2647_ = v_reuseFailAlloc_2648_;
goto v_reusejp_2646_;
}
v_reusejp_2646_:
{
return v___x_2647_;
}
}
}
}
}
}
else
{
lean_object* v_a_2651_; lean_object* v___x_2653_; uint8_t v_isShared_2654_; uint8_t v_isSharedCheck_2658_; 
v_a_2651_ = lean_ctor_get(v___x_2613_, 0);
v_isSharedCheck_2658_ = !lean_is_exclusive(v___x_2613_);
if (v_isSharedCheck_2658_ == 0)
{
v___x_2653_ = v___x_2613_;
v_isShared_2654_ = v_isSharedCheck_2658_;
goto v_resetjp_2652_;
}
else
{
lean_inc(v_a_2651_);
lean_dec(v___x_2613_);
v___x_2653_ = lean_box(0);
v_isShared_2654_ = v_isSharedCheck_2658_;
goto v_resetjp_2652_;
}
v_resetjp_2652_:
{
lean_object* v___x_2656_; 
if (v_isShared_2654_ == 0)
{
v___x_2656_ = v___x_2653_;
goto v_reusejp_2655_;
}
else
{
lean_object* v_reuseFailAlloc_2657_; 
v_reuseFailAlloc_2657_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2657_, 0, v_a_2651_);
v___x_2656_ = v_reuseFailAlloc_2657_;
goto v_reusejp_2655_;
}
v_reusejp_2655_:
{
return v___x_2656_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00main_spec__11___boxed(lean_object* v_t_2659_, lean_object* v_init_2660_, lean_object* v___y_2661_, lean_object* v___y_2662_, lean_object* v___y_2663_){
_start:
{
lean_object* v_res_2664_; 
v_res_2664_ = l_Lean_PersistentArray_forIn___at___00main_spec__11(v_t_2659_, v_init_2660_, v___y_2661_, v___y_2662_);
lean_dec(v___y_2662_);
lean_dec_ref(v___y_2661_);
lean_dec_ref(v_t_2659_);
return v_res_2664_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__12(lean_object* v_as_2665_, size_t v_sz_2666_, size_t v_i_2667_, lean_object* v_b_2668_, lean_object* v___y_2669_, lean_object* v___y_2670_){
_start:
{
uint8_t v___x_2672_; 
v___x_2672_ = lean_usize_dec_lt(v_i_2667_, v_sz_2666_);
if (v___x_2672_ == 0)
{
lean_object* v___x_2673_; 
v___x_2673_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2673_, 0, v_b_2668_);
return v___x_2673_;
}
else
{
lean_object* v_a_2674_; lean_object* v_declNames_2675_; lean_object* v___x_2676_; size_t v_sz_2677_; size_t v___x_2678_; lean_object* v___x_2679_; 
v_a_2674_ = lean_array_uget_borrowed(v_as_2665_, v_i_2667_);
v_declNames_2675_ = lean_ctor_get(v_a_2674_, 0);
v___x_2676_ = lean_box(0);
v_sz_2677_ = lean_array_size(v_declNames_2675_);
v___x_2678_ = ((size_t)0ULL);
v___x_2679_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__10(v_declNames_2675_, v_sz_2677_, v___x_2678_, v___x_2676_, v___y_2669_, v___y_2670_);
if (lean_obj_tag(v___x_2679_) == 0)
{
lean_object* v___x_2680_; 
lean_dec_ref_known(v___x_2679_, 1);
v___x_2680_ = l_Lean_Core_getAndEmptyMessageLog___redArg(v___y_2670_);
if (lean_obj_tag(v___x_2680_) == 0)
{
lean_object* v_a_2681_; lean_object* v_unreported_2682_; lean_object* v___x_2683_; 
v_a_2681_ = lean_ctor_get(v___x_2680_, 0);
lean_inc(v_a_2681_);
lean_dec_ref_known(v___x_2680_, 1);
v_unreported_2682_ = lean_ctor_get(v_a_2681_, 1);
lean_inc_ref(v_unreported_2682_);
lean_dec(v_a_2681_);
v___x_2683_ = l_Lean_PersistentArray_forIn___at___00main_spec__11(v_unreported_2682_, v___x_2676_, v___y_2669_, v___y_2670_);
lean_dec_ref(v_unreported_2682_);
if (lean_obj_tag(v___x_2683_) == 0)
{
size_t v___x_2684_; size_t v___x_2685_; 
lean_dec_ref_known(v___x_2683_, 1);
v___x_2684_ = ((size_t)1ULL);
v___x_2685_ = lean_usize_add(v_i_2667_, v___x_2684_);
v_i_2667_ = v___x_2685_;
v_b_2668_ = v___x_2676_;
goto _start;
}
else
{
return v___x_2683_;
}
}
else
{
lean_object* v_a_2687_; lean_object* v___x_2689_; uint8_t v_isShared_2690_; uint8_t v_isSharedCheck_2694_; 
v_a_2687_ = lean_ctor_get(v___x_2680_, 0);
v_isSharedCheck_2694_ = !lean_is_exclusive(v___x_2680_);
if (v_isSharedCheck_2694_ == 0)
{
v___x_2689_ = v___x_2680_;
v_isShared_2690_ = v_isSharedCheck_2694_;
goto v_resetjp_2688_;
}
else
{
lean_inc(v_a_2687_);
lean_dec(v___x_2680_);
v___x_2689_ = lean_box(0);
v_isShared_2690_ = v_isSharedCheck_2694_;
goto v_resetjp_2688_;
}
v_resetjp_2688_:
{
lean_object* v___x_2692_; 
if (v_isShared_2690_ == 0)
{
v___x_2692_ = v___x_2689_;
goto v_reusejp_2691_;
}
else
{
lean_object* v_reuseFailAlloc_2693_; 
v_reuseFailAlloc_2693_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2693_, 0, v_a_2687_);
v___x_2692_ = v_reuseFailAlloc_2693_;
goto v_reusejp_2691_;
}
v_reusejp_2691_:
{
return v___x_2692_;
}
}
}
}
else
{
return v___x_2679_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__12___boxed(lean_object* v_as_2695_, lean_object* v_sz_2696_, lean_object* v_i_2697_, lean_object* v_b_2698_, lean_object* v___y_2699_, lean_object* v___y_2700_, lean_object* v___y_2701_){
_start:
{
size_t v_sz_boxed_2702_; size_t v_i_boxed_2703_; lean_object* v_res_2704_; 
v_sz_boxed_2702_ = lean_unbox_usize(v_sz_2696_);
lean_dec(v_sz_2696_);
v_i_boxed_2703_ = lean_unbox_usize(v_i_2697_);
lean_dec(v_i_2697_);
v_res_2704_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__12(v_as_2695_, v_sz_boxed_2702_, v_i_boxed_2703_, v_b_2698_, v___y_2699_, v___y_2700_);
lean_dec(v___y_2700_);
lean_dec_ref(v___y_2699_);
lean_dec_ref(v_as_2695_);
return v_res_2704_;
}
}
static lean_object* _init_l_main___closed__1(void){
_start:
{
lean_object* v___x_2706_; 
v___x_2706_ = l_Lean_ScopedEnvExtension_instInhabitedStateStack_default___redArg();
return v___x_2706_;
}
}
static lean_object* _init_l_main___closed__2(void){
_start:
{
lean_object* v___x_2707_; lean_object* v___x_2708_; lean_object* v___x_2709_; 
v___x_2707_ = l_Lean_instInhabitedClassState_default;
v___x_2708_ = lean_box(0);
v___x_2709_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2709_, 0, v___x_2708_);
lean_ctor_set(v___x_2709_, 1, v___x_2707_);
return v___x_2709_;
}
}
static lean_object* _init_l_main___closed__3(void){
_start:
{
lean_object* v___x_2710_; lean_object* v___x_2711_; lean_object* v___x_2712_; 
v___x_2710_ = l_Lean_Meta_Match_Extension_instInhabitedState;
v___x_2711_ = lean_box(0);
v___x_2712_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2712_, 0, v___x_2711_);
lean_ctor_set(v___x_2712_, 1, v___x_2710_);
return v___x_2712_;
}
}
static lean_object* _init_l_main___closed__4(void){
_start:
{
lean_object* v___x_2713_; 
v___x_2713_ = l_Lean_PersistentHashMap_instInhabited___redArg();
return v___x_2713_;
}
}
static lean_object* _init_l_main___closed__5(void){
_start:
{
lean_object* v___x_2714_; lean_object* v___x_2715_; lean_object* v___x_2716_; 
v___x_2714_ = lean_obj_once(&l_main___closed__4, &l_main___closed__4_once, _init_l_main___closed__4);
v___x_2715_ = lean_box(0);
v___x_2716_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2716_, 0, v___x_2715_);
lean_ctor_set(v___x_2716_, 1, v___x_2714_);
return v___x_2716_;
}
}
static lean_object* _init_l_main___closed__6(void){
_start:
{
lean_object* v___x_2717_; lean_object* v___x_2718_; 
v___x_2717_ = lean_obj_once(&l_main___closed__5, &l_main___closed__5_once, _init_l_main___closed__5);
v___x_2718_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_2717_);
return v___x_2718_;
}
}
static lean_object* _init_l_main___closed__7(void){
_start:
{
lean_object* v___x_2719_; 
v___x_2719_ = l_Array_instInhabited___redArg();
return v___x_2719_;
}
}
static lean_object* _init_l_main___closed__17(void){
_start:
{
lean_object* v___x_2732_; lean_object* v___x_2733_; lean_object* v___x_2734_; lean_object* v___x_2735_; lean_object* v___x_2736_; lean_object* v___x_2737_; 
v___x_2732_ = ((lean_object*)(l_main___closed__16));
v___x_2733_ = lean_unsigned_to_nat(27u);
v___x_2734_ = lean_unsigned_to_nat(160u);
v___x_2735_ = ((lean_object*)(l_main___closed__15));
v___x_2736_ = ((lean_object*)(l_main___closed__14));
v___x_2737_ = l_mkPanicMessageWithDecl(v___x_2736_, v___x_2735_, v___x_2734_, v___x_2733_, v___x_2732_);
return v___x_2737_;
}
}
static lean_object* _init_l_main___closed__19(void){
_start:
{
lean_object* v___x_2739_; lean_object* v___x_2740_; lean_object* v___x_2741_; lean_object* v___x_2742_; lean_object* v___x_2743_; lean_object* v___x_2744_; 
v___x_2739_ = ((lean_object*)(l_main___closed__16));
v___x_2740_ = lean_unsigned_to_nat(51u);
v___x_2741_ = lean_unsigned_to_nat(133u);
v___x_2742_ = ((lean_object*)(l_main___closed__15));
v___x_2743_ = ((lean_object*)(l_main___closed__14));
v___x_2744_ = l_mkPanicMessageWithDecl(v___x_2743_, v___x_2742_, v___x_2741_, v___x_2740_, v___x_2739_);
return v___x_2744_;
}
}
static lean_object* _init_l_main___closed__20(void){
_start:
{
lean_object* v___x_2745_; lean_object* v___x_2746_; lean_object* v___x_2747_; 
v___x_2745_ = lean_unsigned_to_nat(1u);
v___x_2746_ = l_Lean_firstFrontendMacroScope;
v___x_2747_ = lean_nat_add(v___x_2746_, v___x_2745_);
return v___x_2747_;
}
}
static lean_object* _init_l_main___closed__24(void){
_start:
{
lean_object* v___x_2754_; uint64_t v___x_2755_; lean_object* v___x_2756_; 
v___x_2754_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__15___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__15___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__15___redArg___closed__1);
v___x_2755_ = 0ULL;
v___x_2756_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_2756_, 0, v___x_2754_);
lean_ctor_set_uint64(v___x_2756_, sizeof(void*)*1, v___x_2755_);
return v___x_2756_;
}
}
static lean_object* _init_l_main___closed__25(void){
_start:
{
lean_object* v___x_2757_; 
v___x_2757_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_2757_;
}
}
static lean_object* _init_l_main___closed__26(void){
_start:
{
lean_object* v___x_2758_; lean_object* v___x_2759_; 
v___x_2758_ = lean_obj_once(&l_main___closed__25, &l_main___closed__25_once, _init_l_main___closed__25);
v___x_2759_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2759_, 0, v___x_2758_);
return v___x_2759_;
}
}
static lean_object* _init_l_main___closed__27(void){
_start:
{
lean_object* v___x_2760_; lean_object* v___x_2761_; 
v___x_2760_ = lean_obj_once(&l_main___closed__26, &l_main___closed__26_once, _init_l_main___closed__26);
v___x_2761_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2761_, 0, v___x_2760_);
lean_ctor_set(v___x_2761_, 1, v___x_2760_);
return v___x_2761_;
}
}
static lean_object* _init_l_main___closed__29(void){
_start:
{
lean_object* v___x_2764_; lean_object* v___x_2765_; lean_object* v___x_2766_; lean_object* v___x_2767_; 
v___x_2764_ = lean_unsigned_to_nat(0u);
v___x_2765_ = l_Lean_Options_empty;
v___x_2766_ = ((lean_object*)(l_main___closed__28));
v___x_2767_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_2767_, 0, v___x_2766_);
lean_ctor_set(v___x_2767_, 1, v___x_2765_);
lean_ctor_set(v___x_2767_, 2, v___x_2766_);
lean_ctor_set(v___x_2767_, 3, v___x_2764_);
lean_ctor_set(v___x_2767_, 4, v___x_2764_);
lean_ctor_set(v___x_2767_, 5, v___x_2764_);
lean_ctor_set(v___x_2767_, 6, v___x_2766_);
lean_ctor_set(v___x_2767_, 7, v___x_2766_);
return v___x_2767_;
}
}
static lean_object* _init_l_main___closed__30(void){
_start:
{
lean_object* v___x_2768_; lean_object* v___x_2769_; lean_object* v___x_2770_; 
v___x_2768_ = l_Lean_NameSet_empty;
v___x_2769_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__15___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__15___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__15___redArg___closed__1);
v___x_2770_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2770_, 0, v___x_2769_);
lean_ctor_set(v___x_2770_, 1, v___x_2769_);
lean_ctor_set(v___x_2770_, 2, v___x_2768_);
return v___x_2770_;
}
}
static lean_object* _init_l_main___closed__31(void){
_start:
{
lean_object* v___x_2771_; lean_object* v___x_2772_; uint8_t v___x_2773_; lean_object* v___x_2774_; 
v___x_2771_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__15___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__15___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__15___redArg___closed__1);
v___x_2772_ = lean_obj_once(&l_main___closed__26, &l_main___closed__26_once, _init_l_main___closed__26);
v___x_2773_ = 1;
v___x_2774_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_2774_, 0, v___x_2772_);
lean_ctor_set(v___x_2774_, 1, v___x_2772_);
lean_ctor_set(v___x_2774_, 2, v___x_2771_);
lean_ctor_set_uint8(v___x_2774_, sizeof(void*)*3, v___x_2773_);
return v___x_2774_;
}
}
static uint8_t _init_l_main___closed__35(void){
_start:
{
uint8_t v___x_2779_; uint8_t v___x_2780_; uint8_t v___x_2781_; 
v___x_2779_ = 2;
v___x_2780_ = 0;
v___x_2781_ = l_Lean_instOrdOLeanLevel_ord(v___x_2780_, v___x_2779_);
return v___x_2781_;
}
}
static lean_object* _init_l_main___boxed__const__1(void){
_start:
{
uint32_t v___x_2782_; lean_object* v___x_2783_; 
v___x_2782_ = 1;
v___x_2783_ = lean_box_uint32(v___x_2782_);
return v___x_2783_;
}
}
static lean_object* _init_l_main___boxed__const__2(void){
_start:
{
uint32_t v___x_2784_; lean_object* v___x_2785_; 
v___x_2784_ = 0;
v___x_2785_ = lean_box_uint32(v___x_2784_);
return v___x_2785_;
}
}
LEAN_EXPORT lean_object* _lean_main(lean_object* v_args_2786_){
_start:
{
if (lean_obj_tag(v_args_2786_) == 0)
{
goto v___jp_2788_;
}
else
{
lean_object* v_tail_2811_; 
v_tail_2811_ = lean_ctor_get(v_args_2786_, 1);
lean_inc(v_tail_2811_);
if (lean_obj_tag(v_tail_2811_) == 0)
{
lean_dec_ref_known(v_args_2786_, 2);
goto v___jp_2788_;
}
else
{
lean_object* v_tail_2812_; 
v_tail_2812_ = lean_ctor_get(v_tail_2811_, 1);
lean_inc(v_tail_2812_);
if (lean_obj_tag(v_tail_2812_) == 0)
{
lean_dec_ref_known(v_tail_2811_, 2);
lean_dec_ref_known(v_args_2786_, 2);
goto v___jp_2788_;
}
else
{
lean_object* v_head_2813_; lean_object* v___x_2815_; uint8_t v_isShared_2816_; uint8_t v_isSharedCheck_3501_; 
v_head_2813_ = lean_ctor_get(v_args_2786_, 0);
v_isSharedCheck_3501_ = !lean_is_exclusive(v_args_2786_);
if (v_isSharedCheck_3501_ == 0)
{
lean_object* v_unused_3502_; 
v_unused_3502_ = lean_ctor_get(v_args_2786_, 1);
lean_dec(v_unused_3502_);
v___x_2815_ = v_args_2786_;
v_isShared_2816_ = v_isSharedCheck_3501_;
goto v_resetjp_2814_;
}
else
{
lean_inc(v_head_2813_);
lean_dec(v_args_2786_);
v___x_2815_ = lean_box(0);
v_isShared_2816_ = v_isSharedCheck_3501_;
goto v_resetjp_2814_;
}
v_resetjp_2814_:
{
lean_object* v_head_2817_; lean_object* v___x_2819_; uint8_t v_isShared_2820_; uint8_t v_isSharedCheck_3499_; 
v_head_2817_ = lean_ctor_get(v_tail_2811_, 0);
v_isSharedCheck_3499_ = !lean_is_exclusive(v_tail_2811_);
if (v_isSharedCheck_3499_ == 0)
{
lean_object* v_unused_3500_; 
v_unused_3500_ = lean_ctor_get(v_tail_2811_, 1);
lean_dec(v_unused_3500_);
v___x_2819_ = v_tail_2811_;
v_isShared_2820_ = v_isSharedCheck_3499_;
goto v_resetjp_2818_;
}
else
{
lean_inc(v_head_2817_);
lean_dec(v_tail_2811_);
v___x_2819_ = lean_box(0);
v_isShared_2820_ = v_isSharedCheck_3499_;
goto v_resetjp_2818_;
}
v_resetjp_2818_:
{
lean_object* v_head_2821_; lean_object* v_tail_2822_; lean_object* v___x_2824_; uint8_t v_isShared_2825_; uint8_t v_isSharedCheck_3498_; 
v_head_2821_ = lean_ctor_get(v_tail_2812_, 0);
v_tail_2822_ = lean_ctor_get(v_tail_2812_, 1);
v_isSharedCheck_3498_ = !lean_is_exclusive(v_tail_2812_);
if (v_isSharedCheck_3498_ == 0)
{
v___x_2824_ = v_tail_2812_;
v_isShared_2825_ = v_isSharedCheck_3498_;
goto v_resetjp_2823_;
}
else
{
lean_inc(v_tail_2822_);
lean_inc(v_head_2821_);
lean_dec(v_tail_2812_);
v___x_2824_ = lean_box(0);
v_isShared_2825_ = v_isSharedCheck_3498_;
goto v_resetjp_2823_;
}
v_resetjp_2823_:
{
lean_object* v___x_2826_; lean_object* v___x_2827_; lean_object* v___x_2828_; lean_object* v___x_2829_; lean_object* v___x_2830_; lean_object* v___x_2831_; lean_object* v___x_2832_; lean_object* v___x_2833_; lean_object* v___x_2834_; lean_object* v___x_2835_; 
v___x_2826_ = lean_obj_once(&l_main___closed__1, &l_main___closed__1_once, _init_l_main___closed__1);
v___x_2827_ = lean_box(0);
v___x_2828_ = lean_obj_once(&l_main___closed__2, &l_main___closed__2_once, _init_l_main___closed__2);
v___x_2829_ = lean_obj_once(&l_main___closed__3, &l_main___closed__3_once, _init_l_main___closed__3);
v___x_2830_ = lean_obj_once(&l_main___closed__4, &l_main___closed__4_once, _init_l_main___closed__4);
v___x_2831_ = lean_obj_once(&l_main___closed__6, &l_main___closed__6_once, _init_l_main___closed__6);
v___x_2832_ = lean_obj_once(&l_main___closed__7, &l_main___closed__7_once, _init_l_main___closed__7);
v___x_2833_ = lean_box(1);
v___x_2834_ = ((lean_object*)(l_main___closed__8));
v___x_2835_ = l_Lean_ModuleSetup_load(v_head_2813_);
lean_dec(v_head_2813_);
if (lean_obj_tag(v___x_2835_) == 0)
{
lean_object* v_a_2836_; lean_object* v_name_2837_; lean_object* v_package_x3f_2838_; lean_object* v_importArts_2839_; lean_object* v_options_2840_; lean_object* v___f_2841_; uint8_t v___x_2842_; lean_object* v___x_2843_; lean_object* v___x_2844_; lean_object* v___x_2846_; 
v_a_2836_ = lean_ctor_get(v___x_2835_, 0);
lean_inc(v_a_2836_);
lean_dec_ref_known(v___x_2835_, 1);
v_name_2837_ = lean_ctor_get(v_a_2836_, 0);
lean_inc(v_name_2837_);
v_package_x3f_2838_ = lean_ctor_get(v_a_2836_, 1);
lean_inc(v_package_x3f_2838_);
v_importArts_2839_ = lean_ctor_get(v_a_2836_, 3);
lean_inc(v_importArts_2839_);
v_options_2840_ = lean_ctor_get(v_a_2836_, 6);
lean_inc(v_options_2840_);
lean_dec(v_a_2836_);
v___f_2841_ = lean_alloc_closure((void*)(l_main___lam__0), 2, 1);
lean_closure_set(v___f_2841_, 0, v_package_x3f_2838_);
v___x_2842_ = 0;
v___x_2843_ = l_Lean_LeanOptions_toOptions(v_options_2840_);
v___x_2844_ = lean_box(v___x_2842_);
if (v_isShared_2825_ == 0)
{
lean_ctor_set_tag(v___x_2824_, 0);
lean_ctor_set(v___x_2824_, 1, v___x_2843_);
lean_ctor_set(v___x_2824_, 0, v___x_2844_);
v___x_2846_ = v___x_2824_;
goto v_reusejp_2845_;
}
else
{
lean_object* v_reuseFailAlloc_3489_; 
v_reuseFailAlloc_3489_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3489_, 0, v___x_2844_);
lean_ctor_set(v_reuseFailAlloc_3489_, 1, v___x_2843_);
v___x_2846_ = v_reuseFailAlloc_3489_;
goto v_reusejp_2845_;
}
v_reusejp_2845_:
{
lean_object* v___x_2847_; 
v___x_2847_ = l_List_forIn_x27_loop___at___00main_spec__1___redArg(v_tail_2822_, v___x_2846_);
lean_dec(v_tail_2822_);
if (lean_obj_tag(v___x_2847_) == 0)
{
lean_object* v_a_2848_; lean_object* v_fst_2849_; lean_object* v_snd_2850_; lean_object* v___x_2852_; uint8_t v_isShared_2853_; uint8_t v_isSharedCheck_3480_; 
v_a_2848_ = lean_ctor_get(v___x_2847_, 0);
lean_inc(v_a_2848_);
lean_dec_ref_known(v___x_2847_, 1);
v_fst_2849_ = lean_ctor_get(v_a_2848_, 0);
v_snd_2850_ = lean_ctor_get(v_a_2848_, 1);
v_isSharedCheck_3480_ = !lean_is_exclusive(v_a_2848_);
if (v_isSharedCheck_3480_ == 0)
{
v___x_2852_ = v_a_2848_;
v_isShared_2853_ = v_isSharedCheck_3480_;
goto v_resetjp_2851_;
}
else
{
lean_inc(v_snd_2850_);
lean_inc(v_fst_2849_);
lean_dec(v_a_2848_);
v___x_2852_ = lean_box(0);
v_isShared_2853_ = v_isSharedCheck_3480_;
goto v_resetjp_2851_;
}
v_resetjp_2851_:
{
lean_object* v___x_2854_; uint8_t v___x_2855_; lean_object* v___x_2856_; lean_object* v___x_2857_; lean_object* v___x_2858_; lean_object* v___x_2859_; lean_object* v___y_2861_; uint8_t v___y_2862_; uint8_t v___y_2863_; lean_object* v___y_2864_; lean_object* v___y_2865_; lean_object* v___y_2866_; lean_object* v___y_2867_; lean_object* v___y_2868_; lean_object* v___y_2869_; lean_object* v___y_2870_; lean_object* v___y_2871_; lean_object* v___y_2872_; lean_object* v___y_2873_; lean_object* v___y_2874_; lean_object* v___y_2875_; lean_object* v___y_2876_; lean_object* v___y_2877_; lean_object* v___y_2878_; lean_object* v___y_2879_; lean_object* v___y_2880_; lean_object* v___y_2881_; lean_object* v___y_2882_; lean_object* v___y_3021_; uint8_t v___y_3022_; uint8_t v___y_3023_; lean_object* v___y_3024_; lean_object* v___y_3025_; lean_object* v___y_3026_; lean_object* v___y_3027_; lean_object* v___y_3028_; lean_object* v___y_3029_; lean_object* v___y_3030_; lean_object* v___y_3031_; lean_object* v___y_3032_; lean_object* v___y_3033_; lean_object* v___y_3034_; lean_object* v___y_3035_; lean_object* v___y_3036_; lean_object* v___y_3037_; lean_object* v___y_3038_; lean_object* v___y_3039_; lean_object* v___y_3040_; lean_object* v_nextMacroScope_3041_; lean_object* v_ngen_3042_; lean_object* v_auxDeclNGen_3043_; lean_object* v_traceState_3044_; lean_object* v_recordedDeps_3045_; lean_object* v_messages_3046_; lean_object* v_infoState_3047_; lean_object* v_snapshotTasks_3048_; lean_object* v___y_3049_; lean_object* v___y_3050_; lean_object* v___y_3051_; lean_object* v___y_3052_; lean_object* v___y_3053_; lean_object* v___y_3054_; lean_object* v___y_3068_; uint8_t v___y_3069_; uint8_t v___y_3070_; lean_object* v___y_3071_; lean_object* v___y_3072_; lean_object* v___y_3073_; lean_object* v___y_3074_; lean_object* v___y_3075_; lean_object* v___y_3076_; lean_object* v___y_3077_; lean_object* v___y_3078_; lean_object* v___y_3079_; lean_object* v___y_3080_; lean_object* v___y_3081_; lean_object* v___y_3082_; lean_object* v___y_3083_; lean_object* v___y_3084_; lean_object* v___y_3085_; uint16_t v___y_3086_; lean_object* v___y_3087_; lean_object* v___y_3088_; lean_object* v___y_3089_; lean_object* v___y_3090_; lean_object* v___y_3091_; lean_object* v___y_3092_; lean_object* v_fileName_3093_; lean_object* v_fileMap_3094_; lean_object* v_currNamespace_3095_; lean_object* v_openDecls_3096_; lean_object* v_initHeartbeats_3097_; lean_object* v_maxHeartbeats_3098_; lean_object* v_quotContext_3099_; lean_object* v_currMacroScope_3100_; lean_object* v_cancelTk_x3f_3101_; lean_object* v_inheritedTraceOptions_3102_; lean_object* v_currRecDepth_3103_; lean_object* v_ref_3104_; uint8_t v_suppressElabErrors_3105_; uint8_t v_checkDeprecated_3106_; uint8_t v_isRecordingDeps_3107_; lean_object* v___y_3108_; lean_object* v___y_3131_; uint8_t v___y_3132_; uint8_t v___y_3133_; lean_object* v___y_3134_; lean_object* v___y_3135_; lean_object* v___y_3136_; lean_object* v___y_3137_; lean_object* v___y_3138_; lean_object* v___y_3139_; lean_object* v___y_3140_; lean_object* v___y_3141_; lean_object* v___y_3142_; lean_object* v___y_3143_; lean_object* v___y_3144_; lean_object* v___y_3145_; lean_object* v___y_3146_; lean_object* v___y_3147_; lean_object* v___y_3148_; lean_object* v___y_3149_; uint16_t v___y_3150_; lean_object* v___y_3151_; uint8_t v___y_3152_; lean_object* v___y_3153_; lean_object* v___y_3154_; lean_object* v___y_3155_; lean_object* v___y_3156_; lean_object* v___y_3157_; lean_object* v___x_3194_; 
v___x_2854_ = l_Lean_Compiler_compiler_inLeanIR;
v___x_2855_ = 1;
v___x_2856_ = l_Lean_Option_set___at___00Lean_Environment_realizeConst_spec__0(v_snd_2850_, v___x_2854_, v___x_2855_);
v___x_2857_ = l_Lean_maxHeartbeats;
v___x_2858_ = lean_unsigned_to_nat(0u);
v___x_2859_ = l_Lean_Option_set___at___00main_spec__3(v___x_2856_, v___x_2857_, v___x_2858_);
v___x_3194_ = lean_init_search_path();
if (lean_obj_tag(v___x_3194_) == 0)
{
lean_object* v___x_3195_; lean_object* v___x_3196_; lean_object* v___x_3197_; lean_object* v___x_3198_; lean_object* v___x_3199_; uint8_t v___x_3200_; lean_object* v___y_3202_; lean_object* v___y_3203_; lean_object* v___y_3204_; lean_object* v___y_3205_; lean_object* v___y_3315_; uint8_t v___y_3316_; lean_object* v___y_3317_; lean_object* v___y_3318_; lean_object* v___y_3319_; lean_object* v___y_3320_; lean_object* v___y_3321_; lean_object* v___y_3322_; lean_object* v___y_3332_; lean_object* v___y_3333_; lean_object* v___y_3334_; lean_object* v___y_3335_; lean_object* v___y_3350_; lean_object* v___y_3351_; lean_object* v___y_3352_; lean_object* v___y_3353_; lean_object* v___y_3354_; lean_object* v___y_3355_; lean_object* v___y_3361_; lean_object* v___y_3362_; lean_object* v___y_3363_; lean_object* v___y_3364_; lean_object* v___y_3365_; lean_object* v___y_3372_; lean_object* v___y_3373_; uint8_t v___y_3444_; uint8_t v___x_3471_; 
lean_dec_ref_known(v___x_3194_, 1);
v___x_3195_ = ((lean_object*)(l_main___closed__18));
lean_inc(v_name_2837_);
v___x_3196_ = lean_alloc_ctor(0, 1, 3);
lean_ctor_set(v___x_3196_, 0, v_name_2837_);
lean_ctor_set_uint8(v___x_3196_, sizeof(void*)*1, v___x_2855_);
lean_ctor_set_uint8(v___x_3196_, sizeof(void*)*1 + 1, v___x_2855_);
lean_ctor_set_uint8(v___x_3196_, sizeof(void*)*1 + 2, v___x_2842_);
v___x_3197_ = lean_unsigned_to_nat(1u);
v___x_3198_ = lean_mk_empty_array_with_capacity(v___x_3197_);
v___x_3199_ = lean_array_push(v___x_3198_, v___x_3196_);
v___x_3200_ = 0;
v___x_3471_ = lean_uint8_once(&l_main___closed__35, &l_main___closed__35_once, _init_l_main___closed__35);
if (v___x_3471_ == 0)
{
v___y_3444_ = v___x_2855_;
goto v___jp_3443_;
}
else
{
v___y_3444_ = v___x_2842_;
goto v___jp_3443_;
}
v___jp_3201_:
{
lean_object* v___x_3206_; lean_object* v_moduleData_3207_; lean_object* v___x_3208_; uint8_t v___x_3209_; 
v___x_3206_ = l_Lean_Environment_header(v___y_3205_);
v_moduleData_3207_ = lean_ctor_get(v___x_3206_, 7);
lean_inc_ref(v_moduleData_3207_);
lean_dec_ref(v___x_3206_);
v___x_3208_ = lean_array_get_size(v_moduleData_3207_);
v___x_3209_ = lean_nat_dec_lt(v___y_3204_, v___x_3208_);
if (v___x_3209_ == 0)
{
lean_object* v___x_3210_; lean_object* v___x_3211_; 
lean_dec_ref(v_moduleData_3207_);
lean_dec_ref(v___y_3205_);
lean_dec(v___y_3204_);
lean_dec(v___y_3203_);
lean_dec(v___y_3202_);
lean_dec_ref(v___x_2859_);
lean_del_object(v___x_2852_);
lean_dec(v_fst_2849_);
lean_dec(v_name_2837_);
lean_dec(v_head_2821_);
lean_del_object(v___x_2819_);
lean_dec(v_head_2817_);
v___x_3210_ = lean_obj_once(&l_main___closed__19, &l_main___closed__19_once, _init_l_main___closed__19);
v___x_3211_ = l_panic___at___00main_spec__5(v___x_3210_);
return v___x_3211_;
}
else
{
lean_object* v_base_3212_; lean_object* v_private_3213_; lean_object* v_header_3214_; lean_object* v_serverBaseExts_3215_; lean_object* v_checked_3216_; lean_object* v_asyncConstsMap_3217_; lean_object* v_asyncCtx_x3f_3218_; lean_object* v_importRealizationCtx_x3f_3219_; lean_object* v_localRealizationCtxMap_3220_; lean_object* v_allRealizations_3221_; uint8_t v_isExporting_3222_; uint8_t v_isRecordingDeps_3223_; lean_object* v_synthCacheRaw_x3f_3224_; lean_object* v_declChangeLog_3225_; lean_object* v_recordingConstGen_3226_; lean_object* v_constAddedGens_3227_; lean_object* v_constGen_3228_; lean_object* v___x_3230_; uint8_t v_isShared_3231_; uint8_t v_isSharedCheck_3312_; 
v_base_3212_ = lean_ctor_get(v___y_3205_, 0);
lean_inc_ref(v_base_3212_);
v_private_3213_ = lean_ctor_get(v_base_3212_, 0);
lean_inc(v_private_3213_);
v_header_3214_ = lean_ctor_get(v_private_3213_, 7);
lean_inc_ref(v_header_3214_);
v_serverBaseExts_3215_ = lean_ctor_get(v___y_3205_, 1);
v_checked_3216_ = lean_ctor_get(v___y_3205_, 2);
v_asyncConstsMap_3217_ = lean_ctor_get(v___y_3205_, 3);
v_asyncCtx_x3f_3218_ = lean_ctor_get(v___y_3205_, 4);
v_importRealizationCtx_x3f_3219_ = lean_ctor_get(v___y_3205_, 5);
v_localRealizationCtxMap_3220_ = lean_ctor_get(v___y_3205_, 6);
v_allRealizations_3221_ = lean_ctor_get(v___y_3205_, 7);
v_isExporting_3222_ = lean_ctor_get_uint8(v___y_3205_, sizeof(void*)*13);
v_isRecordingDeps_3223_ = lean_ctor_get_uint8(v___y_3205_, sizeof(void*)*13 + 1);
v_synthCacheRaw_x3f_3224_ = lean_ctor_get(v___y_3205_, 8);
v_declChangeLog_3225_ = lean_ctor_get(v___y_3205_, 9);
v_recordingConstGen_3226_ = lean_ctor_get(v___y_3205_, 10);
v_constAddedGens_3227_ = lean_ctor_get(v___y_3205_, 11);
v_constGen_3228_ = lean_ctor_get(v___y_3205_, 12);
v_isSharedCheck_3312_ = !lean_is_exclusive(v___y_3205_);
if (v_isSharedCheck_3312_ == 0)
{
lean_object* v_unused_3313_; 
v_unused_3313_ = lean_ctor_get(v___y_3205_, 0);
lean_dec(v_unused_3313_);
v___x_3230_ = v___y_3205_;
v_isShared_3231_ = v_isSharedCheck_3312_;
goto v_resetjp_3229_;
}
else
{
lean_inc(v_constGen_3228_);
lean_inc(v_constAddedGens_3227_);
lean_inc(v_recordingConstGen_3226_);
lean_inc(v_declChangeLog_3225_);
lean_inc(v_synthCacheRaw_x3f_3224_);
lean_inc(v_allRealizations_3221_);
lean_inc(v_localRealizationCtxMap_3220_);
lean_inc(v_importRealizationCtx_x3f_3219_);
lean_inc(v_asyncCtx_x3f_3218_);
lean_inc(v_asyncConstsMap_3217_);
lean_inc(v_checked_3216_);
lean_inc(v_serverBaseExts_3215_);
lean_dec(v___y_3205_);
v___x_3230_ = lean_box(0);
v_isShared_3231_ = v_isSharedCheck_3312_;
goto v_resetjp_3229_;
}
v_resetjp_3229_:
{
lean_object* v_public_3232_; lean_object* v___x_3234_; uint8_t v_isShared_3235_; uint8_t v_isSharedCheck_3310_; 
v_public_3232_ = lean_ctor_get(v_base_3212_, 1);
v_isSharedCheck_3310_ = !lean_is_exclusive(v_base_3212_);
if (v_isSharedCheck_3310_ == 0)
{
lean_object* v_unused_3311_; 
v_unused_3311_ = lean_ctor_get(v_base_3212_, 0);
lean_dec(v_unused_3311_);
v___x_3234_ = v_base_3212_;
v_isShared_3235_ = v_isSharedCheck_3310_;
goto v_resetjp_3233_;
}
else
{
lean_inc(v_public_3232_);
lean_dec(v_base_3212_);
v___x_3234_ = lean_box(0);
v_isShared_3235_ = v_isSharedCheck_3310_;
goto v_resetjp_3233_;
}
v_resetjp_3233_:
{
lean_object* v_constants_3236_; uint8_t v_quotInit_3237_; lean_object* v_diagnostics_3238_; lean_object* v_importedExtraConsts_3239_; lean_object* v_extensions_3240_; lean_object* v_irBaseExts_3241_; lean_object* v_extGens_3242_; lean_object* v_trackedGen_3243_; lean_object* v___x_3245_; uint8_t v_isShared_3246_; uint8_t v_isSharedCheck_3308_; 
v_constants_3236_ = lean_ctor_get(v_private_3213_, 0);
v_quotInit_3237_ = lean_ctor_get_uint8(v_private_3213_, sizeof(void*)*8);
v_diagnostics_3238_ = lean_ctor_get(v_private_3213_, 1);
v_importedExtraConsts_3239_ = lean_ctor_get(v_private_3213_, 2);
v_extensions_3240_ = lean_ctor_get(v_private_3213_, 3);
v_irBaseExts_3241_ = lean_ctor_get(v_private_3213_, 4);
v_extGens_3242_ = lean_ctor_get(v_private_3213_, 5);
v_trackedGen_3243_ = lean_ctor_get(v_private_3213_, 6);
v_isSharedCheck_3308_ = !lean_is_exclusive(v_private_3213_);
if (v_isSharedCheck_3308_ == 0)
{
lean_object* v_unused_3309_; 
v_unused_3309_ = lean_ctor_get(v_private_3213_, 7);
lean_dec(v_unused_3309_);
v___x_3245_ = v_private_3213_;
v_isShared_3246_ = v_isSharedCheck_3308_;
goto v_resetjp_3244_;
}
else
{
lean_inc(v_trackedGen_3243_);
lean_inc(v_extGens_3242_);
lean_inc(v_irBaseExts_3241_);
lean_inc(v_extensions_3240_);
lean_inc(v_importedExtraConsts_3239_);
lean_inc(v_diagnostics_3238_);
lean_inc(v_constants_3236_);
lean_dec(v_private_3213_);
v___x_3245_ = lean_box(0);
v_isShared_3246_ = v_isSharedCheck_3308_;
goto v_resetjp_3244_;
}
v_resetjp_3244_:
{
uint32_t v_trustLevel_3247_; lean_object* v_mainModule_3248_; uint8_t v_isModule_3249_; lean_object* v_regions_3250_; lean_object* v_modules_3251_; lean_object* v_moduleNames_3252_; lean_object* v_moduleName2Idx_3253_; lean_object* v_importAllModules_3254_; lean_object* v_moduleData_3255_; lean_object* v___x_3257_; uint8_t v_isShared_3258_; uint8_t v_isSharedCheck_3306_; 
v_trustLevel_3247_ = lean_ctor_get_uint32(v_header_3214_, sizeof(void*)*8);
v_mainModule_3248_ = lean_ctor_get(v_header_3214_, 0);
v_isModule_3249_ = lean_ctor_get_uint8(v_header_3214_, sizeof(void*)*8 + 4);
v_regions_3250_ = lean_ctor_get(v_header_3214_, 2);
v_modules_3251_ = lean_ctor_get(v_header_3214_, 3);
v_moduleNames_3252_ = lean_ctor_get(v_header_3214_, 4);
v_moduleName2Idx_3253_ = lean_ctor_get(v_header_3214_, 5);
v_importAllModules_3254_ = lean_ctor_get(v_header_3214_, 6);
v_moduleData_3255_ = lean_ctor_get(v_header_3214_, 7);
v_isSharedCheck_3306_ = !lean_is_exclusive(v_header_3214_);
if (v_isSharedCheck_3306_ == 0)
{
lean_object* v_unused_3307_; 
v_unused_3307_ = lean_ctor_get(v_header_3214_, 1);
lean_dec(v_unused_3307_);
v___x_3257_ = v_header_3214_;
v_isShared_3258_ = v_isSharedCheck_3306_;
goto v_resetjp_3256_;
}
else
{
lean_inc(v_moduleData_3255_);
lean_inc(v_importAllModules_3254_);
lean_inc(v_moduleName2Idx_3253_);
lean_inc(v_moduleNames_3252_);
lean_inc(v_modules_3251_);
lean_inc(v_regions_3250_);
lean_inc(v_mainModule_3248_);
lean_dec(v_header_3214_);
v___x_3257_ = lean_box(0);
v_isShared_3258_ = v_isSharedCheck_3306_;
goto v_resetjp_3256_;
}
v_resetjp_3256_:
{
lean_object* v___x_3259_; lean_object* v_imports_3260_; lean_object* v___x_3262_; 
v___x_3259_ = lean_array_fget(v_moduleData_3207_, v___y_3204_);
lean_dec_ref(v_moduleData_3207_);
v_imports_3260_ = lean_ctor_get(v___x_3259_, 0);
lean_inc_ref(v_imports_3260_);
lean_dec(v___x_3259_);
if (v_isShared_3258_ == 0)
{
lean_ctor_set(v___x_3257_, 1, v_imports_3260_);
v___x_3262_ = v___x_3257_;
goto v_reusejp_3261_;
}
else
{
lean_object* v_reuseFailAlloc_3305_; 
v_reuseFailAlloc_3305_ = lean_alloc_ctor(0, 8, 5);
lean_ctor_set(v_reuseFailAlloc_3305_, 0, v_mainModule_3248_);
lean_ctor_set(v_reuseFailAlloc_3305_, 1, v_imports_3260_);
lean_ctor_set(v_reuseFailAlloc_3305_, 2, v_regions_3250_);
lean_ctor_set(v_reuseFailAlloc_3305_, 3, v_modules_3251_);
lean_ctor_set(v_reuseFailAlloc_3305_, 4, v_moduleNames_3252_);
lean_ctor_set(v_reuseFailAlloc_3305_, 5, v_moduleName2Idx_3253_);
lean_ctor_set(v_reuseFailAlloc_3305_, 6, v_importAllModules_3254_);
lean_ctor_set(v_reuseFailAlloc_3305_, 7, v_moduleData_3255_);
lean_ctor_set_uint32(v_reuseFailAlloc_3305_, sizeof(void*)*8, v_trustLevel_3247_);
lean_ctor_set_uint8(v_reuseFailAlloc_3305_, sizeof(void*)*8 + 4, v_isModule_3249_);
v___x_3262_ = v_reuseFailAlloc_3305_;
goto v_reusejp_3261_;
}
v_reusejp_3261_:
{
lean_object* v___x_3264_; 
if (v_isShared_3246_ == 0)
{
lean_ctor_set(v___x_3245_, 7, v___x_3262_);
v___x_3264_ = v___x_3245_;
goto v_reusejp_3263_;
}
else
{
lean_object* v_reuseFailAlloc_3304_; 
v_reuseFailAlloc_3304_ = lean_alloc_ctor(0, 8, 1);
lean_ctor_set(v_reuseFailAlloc_3304_, 0, v_constants_3236_);
lean_ctor_set(v_reuseFailAlloc_3304_, 1, v_diagnostics_3238_);
lean_ctor_set(v_reuseFailAlloc_3304_, 2, v_importedExtraConsts_3239_);
lean_ctor_set(v_reuseFailAlloc_3304_, 3, v_extensions_3240_);
lean_ctor_set(v_reuseFailAlloc_3304_, 4, v_irBaseExts_3241_);
lean_ctor_set(v_reuseFailAlloc_3304_, 5, v_extGens_3242_);
lean_ctor_set(v_reuseFailAlloc_3304_, 6, v_trackedGen_3243_);
lean_ctor_set(v_reuseFailAlloc_3304_, 7, v___x_3262_);
lean_ctor_set_uint8(v_reuseFailAlloc_3304_, sizeof(void*)*8, v_quotInit_3237_);
v___x_3264_ = v_reuseFailAlloc_3304_;
goto v_reusejp_3263_;
}
v_reusejp_3263_:
{
lean_object* v___x_3266_; 
if (v_isShared_3235_ == 0)
{
lean_ctor_set(v___x_3234_, 0, v___x_3264_);
v___x_3266_ = v___x_3234_;
goto v_reusejp_3265_;
}
else
{
lean_object* v_reuseFailAlloc_3303_; 
v_reuseFailAlloc_3303_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3303_, 0, v___x_3264_);
lean_ctor_set(v_reuseFailAlloc_3303_, 1, v_public_3232_);
v___x_3266_ = v_reuseFailAlloc_3303_;
goto v_reusejp_3265_;
}
v_reusejp_3265_:
{
lean_object* v___x_3268_; 
if (v_isShared_3231_ == 0)
{
lean_ctor_set(v___x_3230_, 0, v___x_3266_);
v___x_3268_ = v___x_3230_;
goto v_reusejp_3267_;
}
else
{
lean_object* v_reuseFailAlloc_3302_; 
v_reuseFailAlloc_3302_ = lean_alloc_ctor(0, 13, 2);
lean_ctor_set(v_reuseFailAlloc_3302_, 0, v___x_3266_);
lean_ctor_set(v_reuseFailAlloc_3302_, 1, v_serverBaseExts_3215_);
lean_ctor_set(v_reuseFailAlloc_3302_, 2, v_checked_3216_);
lean_ctor_set(v_reuseFailAlloc_3302_, 3, v_asyncConstsMap_3217_);
lean_ctor_set(v_reuseFailAlloc_3302_, 4, v_asyncCtx_x3f_3218_);
lean_ctor_set(v_reuseFailAlloc_3302_, 5, v_importRealizationCtx_x3f_3219_);
lean_ctor_set(v_reuseFailAlloc_3302_, 6, v_localRealizationCtxMap_3220_);
lean_ctor_set(v_reuseFailAlloc_3302_, 7, v_allRealizations_3221_);
lean_ctor_set(v_reuseFailAlloc_3302_, 8, v_synthCacheRaw_x3f_3224_);
lean_ctor_set(v_reuseFailAlloc_3302_, 9, v_declChangeLog_3225_);
lean_ctor_set(v_reuseFailAlloc_3302_, 10, v_recordingConstGen_3226_);
lean_ctor_set(v_reuseFailAlloc_3302_, 11, v_constAddedGens_3227_);
lean_ctor_set(v_reuseFailAlloc_3302_, 12, v_constGen_3228_);
lean_ctor_set_uint8(v_reuseFailAlloc_3302_, sizeof(void*)*13, v_isExporting_3222_);
lean_ctor_set_uint8(v_reuseFailAlloc_3302_, sizeof(void*)*13 + 1, v_isRecordingDeps_3223_);
v___x_3268_ = v_reuseFailAlloc_3302_;
goto v_reusejp_3267_;
}
v_reusejp_3267_:
{
lean_object* v___x_3269_; lean_object* v___x_3270_; lean_object* v___x_3271_; lean_object* v___x_3272_; lean_object* v___x_3273_; lean_object* v___x_3274_; lean_object* v___x_3275_; lean_object* v___x_3276_; uint16_t v___x_3277_; uint8_t v___x_3278_; lean_object* v___x_3279_; lean_object* v___x_3280_; lean_object* v___x_3281_; lean_object* v___x_3282_; lean_object* v___x_3283_; lean_object* v___x_3284_; lean_object* v___x_3285_; lean_object* v___x_3286_; lean_object* v___x_3287_; lean_object* v___x_3288_; lean_object* v___x_3289_; lean_object* v___x_3290_; lean_object* v___x_3291_; lean_object* v___x_3292_; lean_object* v___x_3293_; lean_object* v___x_3294_; lean_object* v___x_3295_; lean_object* v_env_3296_; uint8_t v___x_3297_; uint16_t v___x_3298_; uint16_t v___x_3299_; uint16_t v___x_3300_; uint8_t v___x_3301_; 
v___x_3269_ = l_Lean_Compiler_LCNF_postponedCompileDeclsExt;
v___x_3270_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_2834_, v___x_3269_, v___x_3268_, v___y_3204_, v___x_3200_);
lean_dec(v___y_3204_);
v___x_3271_ = l_Lean_instInhabitedFileMap_default;
v___x_3272_ = lean_unsigned_to_nat(1000u);
v___x_3273_ = l_Lean_Core_getMaxHeartbeats(v___x_2859_);
v___x_3274_ = l_Lean_firstFrontendMacroScope;
v___x_3275_ = lean_box(0);
v___x_3276_ = lean_box(0);
v___x_3277_ = l_Lean_OptionFlags_ofOptions(v___x_2859_);
v___x_3278_ = 0;
v___x_3279_ = lean_obj_once(&l_main___closed__20, &l_main___closed__20_once, _init_l_main___closed__20);
v___x_3280_ = ((lean_object*)(l_main___closed__23));
lean_inc_n(v___y_3203_, 3);
v___x_3281_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3281_, 0, v___y_3203_);
lean_ctor_set(v___x_3281_, 1, v___x_3197_);
lean_ctor_set(v___x_3281_, 2, v___x_2827_);
v___x_3282_ = lean_obj_once(&l_main___closed__24, &l_main___closed__24_once, _init_l_main___closed__24);
v___x_3283_ = lean_obj_once(&l_main___closed__27, &l_main___closed__27_once, _init_l_main___closed__27);
v___x_3284_ = ((lean_object*)(l_main___closed__28));
v___x_3285_ = l_Lean_Options_empty;
v___x_3286_ = lean_obj_once(&l_main___closed__29, &l_main___closed__29_once, _init_l_main___closed__29);
v___x_3287_ = lean_obj_once(&l_main___closed__30, &l_main___closed__30_once, _init_l_main___closed__30);
v___x_3288_ = lean_obj_once(&l_main___closed__31, &l_main___closed__31_once, _init_l_main___closed__31);
lean_inc_ref(v___x_3281_);
v___x_3289_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_3289_, 0, v___x_3268_);
lean_ctor_set(v___x_3289_, 1, v___x_3279_);
lean_ctor_set(v___x_3289_, 2, v___x_3280_);
lean_ctor_set(v___x_3289_, 3, v___x_3281_);
lean_ctor_set(v___x_3289_, 4, v___x_3282_);
lean_ctor_set(v___x_3289_, 5, v___x_3283_);
lean_ctor_set(v___x_3289_, 6, v___x_3286_);
lean_ctor_set(v___x_3289_, 7, v___x_3287_);
lean_ctor_set(v___x_3289_, 8, v___x_3288_);
lean_ctor_set(v___x_3289_, 9, v___x_3284_);
v___x_3290_ = lean_st_mk_ref(v___x_3289_);
v___x_3291_ = l_Lean_inheritedTraceOptions;
v___x_3292_ = lean_st_ref_get(v___x_3291_);
lean_inc(v___x_3292_);
lean_inc(v___x_3273_);
lean_inc_ref(v___x_2859_);
lean_inc(v_head_2817_);
v___x_3293_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_3293_, 0, v_head_2817_);
lean_ctor_set(v___x_3293_, 1, v___x_3271_);
lean_ctor_set(v___x_3293_, 2, v___x_2859_);
lean_ctor_set(v___x_3293_, 3, v___x_3272_);
lean_ctor_set(v___x_3293_, 4, v___y_3203_);
lean_ctor_set(v___x_3293_, 5, v___x_2827_);
lean_ctor_set(v___x_3293_, 6, v___x_2858_);
lean_ctor_set(v___x_3293_, 7, v___x_3273_);
lean_ctor_set(v___x_3293_, 8, v___y_3203_);
lean_ctor_set(v___x_3293_, 9, v___x_3274_);
lean_ctor_set(v___x_3293_, 10, v___x_3275_);
lean_ctor_set(v___x_3293_, 11, v___x_3292_);
v___x_3294_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_3294_, 0, v___x_3293_);
lean_ctor_set(v___x_3294_, 1, v___x_2858_);
lean_ctor_set(v___x_3294_, 2, v___x_3276_);
lean_ctor_set_uint16(v___x_3294_, sizeof(void*)*3, v___x_3277_);
lean_ctor_set_uint8(v___x_3294_, sizeof(void*)*3 + 2, v___x_2842_);
lean_ctor_set_uint8(v___x_3294_, sizeof(void*)*3 + 3, v___x_3278_);
lean_ctor_set_uint8(v___x_3294_, sizeof(void*)*3 + 4, v___x_2842_);
v___x_3295_ = lean_st_ref_get(v___x_3290_);
v_env_3296_ = lean_ctor_get(v___x_3295_, 0);
lean_inc_ref(v_env_3296_);
lean_dec(v___x_3295_);
v___x_3297_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_3296_);
lean_dec_ref(v_env_3296_);
v___x_3298_ = 512;
v___x_3299_ = lean_uint16_land(v___x_3277_, v___x_3298_);
v___x_3300_ = 0;
v___x_3301_ = lean_uint16_dec_eq(v___x_3299_, v___x_3300_);
if (v___x_3301_ == 0)
{
if (v___x_3297_ == 0)
{
lean_dec(v___x_3292_);
lean_dec(v___x_3273_);
v___y_3131_ = v___y_3202_;
v___y_3132_ = v___x_3209_;
v___y_3133_ = v___x_3278_;
v___y_3134_ = v___x_3275_;
v___y_3135_ = v___x_3276_;
v___y_3136_ = v___x_3283_;
v___y_3137_ = v___x_3271_;
v___y_3138_ = v___x_3285_;
v___y_3139_ = v___x_2827_;
v___y_3140_ = v___x_3274_;
v___y_3141_ = v___y_3203_;
v___y_3142_ = v___x_3287_;
v___y_3143_ = v___x_3281_;
v___y_3144_ = v___x_3286_;
v___y_3145_ = v___x_3279_;
v___y_3146_ = v___x_3269_;
v___y_3147_ = v___x_3285_;
v___y_3148_ = v___x_3270_;
v___y_3149_ = v___x_3294_;
v___y_3150_ = v___x_3277_;
v___y_3151_ = v___x_3288_;
v___y_3152_ = v___x_3209_;
v___y_3153_ = v___x_3284_;
v___y_3154_ = v___x_3282_;
v___y_3155_ = v___x_3290_;
v___y_3156_ = v___x_3280_;
v___y_3157_ = v___x_3283_;
goto v___jp_3130_;
}
else
{
lean_dec_ref_known(v___x_3294_, 3);
lean_inc(v_head_2817_);
lean_inc(v___x_3290_);
lean_inc_n(v___y_3203_, 2);
v___y_3068_ = v___y_3202_;
v___y_3069_ = v___x_3209_;
v___y_3070_ = v___x_3278_;
v___y_3071_ = v___x_3275_;
v___y_3072_ = v___x_3276_;
v___y_3073_ = v___x_3271_;
v___y_3074_ = v___x_3283_;
v___y_3075_ = v___x_3274_;
v___y_3076_ = v___x_2827_;
v___y_3077_ = v___x_3285_;
v___y_3078_ = v___y_3203_;
v___y_3079_ = v___x_3287_;
v___y_3080_ = v___x_3281_;
v___y_3081_ = v___x_3286_;
v___y_3082_ = v___x_3279_;
v___y_3083_ = v___x_3269_;
v___y_3084_ = v___x_3285_;
v___y_3085_ = v___x_3270_;
v___y_3086_ = v___x_3277_;
v___y_3087_ = v___x_3288_;
v___y_3088_ = v___x_3284_;
v___y_3089_ = v___x_3290_;
v___y_3090_ = v___x_3282_;
v___y_3091_ = v___x_3280_;
v___y_3092_ = v___x_3283_;
v_fileName_3093_ = v_head_2817_;
v_fileMap_3094_ = v___x_3271_;
v_currNamespace_3095_ = v___y_3203_;
v_openDecls_3096_ = v___x_2827_;
v_initHeartbeats_3097_ = v___x_2858_;
v_maxHeartbeats_3098_ = v___x_3273_;
v_quotContext_3099_ = v___y_3203_;
v_currMacroScope_3100_ = v___x_3274_;
v_cancelTk_x3f_3101_ = v___x_3275_;
v_inheritedTraceOptions_3102_ = v___x_3292_;
v_currRecDepth_3103_ = v___x_2858_;
v_ref_3104_ = v___x_3276_;
v_suppressElabErrors_3105_ = v___x_2842_;
v_checkDeprecated_3106_ = v___x_3278_;
v_isRecordingDeps_3107_ = v___x_2842_;
v___y_3108_ = v___x_3290_;
goto v___jp_3067_;
}
}
else
{
if (v___x_3297_ == 0)
{
lean_dec_ref_known(v___x_3294_, 3);
lean_inc(v_head_2817_);
lean_inc(v___x_3290_);
lean_inc_n(v___y_3203_, 2);
v___y_3068_ = v___y_3202_;
v___y_3069_ = v___x_3209_;
v___y_3070_ = v___x_3278_;
v___y_3071_ = v___x_3275_;
v___y_3072_ = v___x_3276_;
v___y_3073_ = v___x_3271_;
v___y_3074_ = v___x_3283_;
v___y_3075_ = v___x_3274_;
v___y_3076_ = v___x_2827_;
v___y_3077_ = v___x_3285_;
v___y_3078_ = v___y_3203_;
v___y_3079_ = v___x_3287_;
v___y_3080_ = v___x_3281_;
v___y_3081_ = v___x_3286_;
v___y_3082_ = v___x_3279_;
v___y_3083_ = v___x_3269_;
v___y_3084_ = v___x_3285_;
v___y_3085_ = v___x_3270_;
v___y_3086_ = v___x_3277_;
v___y_3087_ = v___x_3288_;
v___y_3088_ = v___x_3284_;
v___y_3089_ = v___x_3290_;
v___y_3090_ = v___x_3282_;
v___y_3091_ = v___x_3280_;
v___y_3092_ = v___x_3283_;
v_fileName_3093_ = v_head_2817_;
v_fileMap_3094_ = v___x_3271_;
v_currNamespace_3095_ = v___y_3203_;
v_openDecls_3096_ = v___x_2827_;
v_initHeartbeats_3097_ = v___x_2858_;
v_maxHeartbeats_3098_ = v___x_3273_;
v_quotContext_3099_ = v___y_3203_;
v_currMacroScope_3100_ = v___x_3274_;
v_cancelTk_x3f_3101_ = v___x_3275_;
v_inheritedTraceOptions_3102_ = v___x_3292_;
v_currRecDepth_3103_ = v___x_2858_;
v_ref_3104_ = v___x_3276_;
v_suppressElabErrors_3105_ = v___x_2842_;
v_checkDeprecated_3106_ = v___x_3278_;
v_isRecordingDeps_3107_ = v___x_2842_;
v___y_3108_ = v___x_3290_;
goto v___jp_3067_;
}
else
{
lean_dec(v___x_3292_);
lean_dec(v___x_3273_);
v___y_3131_ = v___y_3202_;
v___y_3132_ = v___x_3209_;
v___y_3133_ = v___x_3278_;
v___y_3134_ = v___x_3275_;
v___y_3135_ = v___x_3276_;
v___y_3136_ = v___x_3283_;
v___y_3137_ = v___x_3271_;
v___y_3138_ = v___x_3285_;
v___y_3139_ = v___x_2827_;
v___y_3140_ = v___x_3274_;
v___y_3141_ = v___y_3203_;
v___y_3142_ = v___x_3287_;
v___y_3143_ = v___x_3281_;
v___y_3144_ = v___x_3286_;
v___y_3145_ = v___x_3279_;
v___y_3146_ = v___x_3269_;
v___y_3147_ = v___x_3285_;
v___y_3148_ = v___x_3270_;
v___y_3149_ = v___x_3294_;
v___y_3150_ = v___x_3277_;
v___y_3151_ = v___x_3288_;
v___y_3152_ = v___x_2842_;
v___y_3153_ = v___x_3284_;
v___y_3154_ = v___x_3282_;
v___y_3155_ = v___x_3290_;
v___y_3156_ = v___x_3280_;
v___y_3157_ = v___x_3283_;
goto v___jp_3130_;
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
v___jp_3314_:
{
lean_object* v___x_3324_; 
if (v_isShared_2816_ == 0)
{
lean_ctor_set_tag(v___x_2815_, 0);
lean_ctor_set(v___x_2815_, 1, v___y_3322_);
lean_ctor_set(v___x_2815_, 0, v___y_3321_);
v___x_3324_ = v___x_2815_;
goto v_reusejp_3323_;
}
else
{
lean_object* v_reuseFailAlloc_3330_; 
v_reuseFailAlloc_3330_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3330_, 0, v___y_3321_);
lean_ctor_set(v_reuseFailAlloc_3330_, 1, v___y_3322_);
v___x_3324_ = v_reuseFailAlloc_3330_;
goto v_reusejp_3323_;
}
v_reusejp_3323_:
{
lean_object* v___f_3325_; lean_object* v___x_3326_; 
v___f_3325_ = lean_alloc_closure((void*)(l_main___lam__3___boxed), 2, 1);
lean_closure_set(v___f_3325_, 0, v___x_3324_);
v___x_3326_ = lean_box(0);
if (v___y_3316_ == 0)
{
lean_object* v___x_3327_; 
lean_inc(v___y_3317_);
lean_inc_ref(v___y_3319_);
v___x_3327_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore___redArg(v___y_3319_, v___y_3320_, v___f_3325_, v___x_3326_, v___y_3317_, v___x_2855_);
v___y_3202_ = v___y_3315_;
v___y_3203_ = v___y_3317_;
v___y_3204_ = v___y_3318_;
v___y_3205_ = v___x_3327_;
goto v___jp_3201_;
}
else
{
lean_object* v___x_3328_; lean_object* v___x_3329_; 
lean_inc_ref_n(v___y_3319_, 2);
v___x_3328_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite___redArg(v___y_3319_, v___y_3320_);
lean_dec_ref(v___y_3320_);
lean_inc(v___y_3317_);
v___x_3329_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore___redArg(v___y_3319_, v___x_3328_, v___f_3325_, v___x_3326_, v___y_3317_, v___x_2855_);
v___y_3202_ = v___y_3315_;
v___y_3203_ = v___y_3317_;
v___y_3204_ = v___y_3318_;
v___y_3205_ = v___x_3329_;
goto v___jp_3201_;
}
}
}
v___jp_3331_:
{
lean_object* v___x_3336_; lean_object* v_toEnvExtension_3337_; lean_object* v_asyncMode_3338_; uint8_t v_logWrites_3339_; lean_object* v___x_3340_; lean_object* v_importedEntries_3341_; lean_object* v_state_3342_; lean_object* v___x_3343_; lean_object* v___x_3344_; uint8_t v___x_3345_; 
v___x_3336_ = l_Lean_IR_declMapExt;
v_toEnvExtension_3337_ = lean_ctor_get(v___x_3336_, 0);
v_asyncMode_3338_ = lean_ctor_get(v_toEnvExtension_3337_, 2);
v_logWrites_3339_ = lean_ctor_get_uint8(v_toEnvExtension_3337_, sizeof(void*)*6);
lean_inc(v___y_3333_);
lean_inc_ref(v___y_3335_);
v___x_3340_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_2831_, v_toEnvExtension_3337_, v___y_3335_, v_asyncMode_3338_, v___y_3333_, v___x_2842_);
v_importedEntries_3341_ = lean_ctor_get(v___x_3340_, 0);
lean_inc_ref(v_importedEntries_3341_);
v_state_3342_ = lean_ctor_get(v___x_3340_, 1);
lean_inc(v_state_3342_);
lean_dec(v___x_3340_);
v___x_3343_ = lean_array_get_borrowed(v___x_2832_, v_importedEntries_3341_, v___y_3334_);
v___x_3344_ = lean_array_get_size(v___x_3343_);
v___x_3345_ = lean_nat_dec_lt(v___x_2858_, v___x_3344_);
if (v___x_3345_ == 0)
{
v___y_3315_ = v___y_3332_;
v___y_3316_ = v_logWrites_3339_;
v___y_3317_ = v___y_3333_;
v___y_3318_ = v___y_3334_;
v___y_3319_ = v_toEnvExtension_3337_;
v___y_3320_ = v___y_3335_;
v___y_3321_ = v_importedEntries_3341_;
v___y_3322_ = v_state_3342_;
goto v___jp_3314_;
}
else
{
size_t v___x_3346_; size_t v___x_3347_; lean_object* v___x_3348_; 
v___x_3346_ = ((size_t)0ULL);
v___x_3347_ = lean_usize_of_nat(v___x_3344_);
lean_inc_ref(v___y_3335_);
v___x_3348_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__15(v___y_3335_, v___x_3343_, v___x_3346_, v___x_3347_, v_state_3342_);
v___y_3315_ = v___y_3332_;
v___y_3316_ = v_logWrites_3339_;
v___y_3317_ = v___y_3333_;
v___y_3318_ = v___y_3334_;
v___y_3319_ = v_toEnvExtension_3337_;
v___y_3320_ = v___y_3335_;
v___y_3321_ = v_importedEntries_3341_;
v___y_3322_ = v___x_3348_;
goto v___jp_3314_;
}
}
v___jp_3349_:
{
uint8_t v___x_3356_; 
v___x_3356_ = lean_nat_dec_lt(v___x_2858_, v___y_3354_);
if (v___x_3356_ == 0)
{
lean_dec(v___y_3354_);
lean_dec_ref(v___y_3353_);
v___y_3332_ = v___y_3350_;
v___y_3333_ = v___y_3351_;
v___y_3334_ = v___y_3352_;
v___y_3335_ = v___y_3355_;
goto v___jp_3331_;
}
else
{
size_t v___x_3357_; size_t v___x_3358_; lean_object* v___x_3359_; 
v___x_3357_ = ((size_t)0ULL);
v___x_3358_ = lean_usize_of_nat(v___y_3354_);
lean_dec(v___y_3354_);
v___x_3359_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__16(v___y_3353_, v___x_3357_, v___x_3358_, v___y_3355_);
lean_dec_ref(v___y_3353_);
v___y_3332_ = v___y_3350_;
v___y_3333_ = v___y_3351_;
v___y_3334_ = v___y_3352_;
v___y_3335_ = v___x_3359_;
goto v___jp_3331_;
}
}
v___jp_3360_:
{
lean_object* v___x_3366_; uint8_t v___x_3367_; 
v___x_3366_ = lean_array_get_size(v___y_3365_);
v___x_3367_ = lean_nat_dec_lt(v___x_2858_, v___x_3366_);
if (v___x_3367_ == 0)
{
v___y_3350_ = v___y_3361_;
v___y_3351_ = v___y_3362_;
v___y_3352_ = v___y_3363_;
v___y_3353_ = v___y_3365_;
v___y_3354_ = v___x_3366_;
v___y_3355_ = v___y_3364_;
goto v___jp_3349_;
}
else
{
size_t v___x_3368_; size_t v___x_3369_; lean_object* v___x_3370_; 
v___x_3368_ = ((size_t)0ULL);
v___x_3369_ = lean_usize_of_nat(v___x_3366_);
v___x_3370_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__17(v___y_3365_, v___x_3368_, v___x_3369_, v___y_3364_);
v___y_3350_ = v___y_3361_;
v___y_3351_ = v___y_3362_;
v___y_3352_ = v___y_3363_;
v___y_3353_ = v___y_3365_;
v___y_3354_ = v___x_3366_;
v___y_3355_ = v___x_3370_;
goto v___jp_3349_;
}
}
v___jp_3371_:
{
lean_object* v___x_3374_; lean_object* v_ext_3375_; lean_object* v___x_3376_; 
v___x_3374_ = l_Lean_Compiler_CSimp_ext;
v_ext_3375_ = lean_ctor_get(v___x_3374_, 1);
lean_inc_ref(v_ext_3375_);
lean_inc(v___y_3372_);
v___x_3376_ = l_main___elam__0___redArg(v___y_3372_, v___x_2842_, v___x_2826_, v_ext_3375_, v___y_3373_);
if (lean_obj_tag(v___x_3376_) == 0)
{
lean_object* v_a_3377_; lean_object* v___x_3378_; lean_object* v_ext_3379_; lean_object* v___x_3380_; 
v_a_3377_ = lean_ctor_get(v___x_3376_, 0);
lean_inc(v_a_3377_);
lean_dec_ref_known(v___x_3376_, 1);
v___x_3378_ = l_Lean_Meta_instanceExtension;
v_ext_3379_ = lean_ctor_get(v___x_3378_, 1);
lean_inc_ref(v_ext_3379_);
lean_inc(v___y_3372_);
v___x_3380_ = l_main___elam__0___redArg(v___y_3372_, v___x_2842_, v___x_2826_, v_ext_3379_, v_a_3377_);
if (lean_obj_tag(v___x_3380_) == 0)
{
lean_object* v_a_3381_; lean_object* v___x_3382_; lean_object* v___x_3383_; 
v_a_3381_ = lean_ctor_get(v___x_3380_, 0);
lean_inc(v_a_3381_);
lean_dec_ref_known(v___x_3380_, 1);
v___x_3382_ = l_Lean_classExtension;
lean_inc(v___y_3372_);
v___x_3383_ = l_main___elam__0___redArg(v___y_3372_, v___x_2842_, v___x_2828_, v___x_3382_, v_a_3381_);
if (lean_obj_tag(v___x_3383_) == 0)
{
lean_object* v_a_3384_; lean_object* v___x_3385_; lean_object* v___x_3386_; 
v_a_3384_ = lean_ctor_get(v___x_3383_, 0);
lean_inc(v_a_3384_);
lean_dec_ref_known(v___x_3383_, 1);
v___x_3385_ = l_Lean_Meta_Match_Extension_extension;
lean_inc(v___y_3372_);
v___x_3386_ = l_main___elam__0___redArg(v___y_3372_, v___x_2842_, v___x_2829_, v___x_3385_, v_a_3384_);
if (lean_obj_tag(v___x_3386_) == 0)
{
lean_object* v_a_3387_; lean_object* v___x_3389_; uint8_t v_isShared_3390_; uint8_t v_isSharedCheck_3410_; 
v_a_3387_ = lean_ctor_get(v___x_3386_, 0);
v_isSharedCheck_3410_ = !lean_is_exclusive(v___x_3386_);
if (v_isSharedCheck_3410_ == 0)
{
v___x_3389_ = v___x_3386_;
v_isShared_3390_ = v_isSharedCheck_3410_;
goto v_resetjp_3388_;
}
else
{
lean_inc(v_a_3387_);
lean_dec(v___x_3386_);
v___x_3389_ = lean_box(0);
v_isShared_3390_ = v_isSharedCheck_3410_;
goto v_resetjp_3388_;
}
v_resetjp_3388_:
{
lean_object* v___x_3391_; 
v___x_3391_ = l_Lean_Environment_getModuleIdx_x3f(v_a_3387_, v_name_2837_);
if (lean_obj_tag(v___x_3391_) == 0)
{
lean_object* v___x_3392_; lean_object* v___x_3393_; lean_object* v___x_3394_; lean_object* v___x_3395_; lean_object* v___x_3396_; lean_object* v___x_3397_; lean_object* v___x_3399_; 
lean_dec(v_a_3387_);
lean_dec(v___y_3372_);
lean_dec_ref(v___x_2859_);
lean_del_object(v___x_2852_);
lean_dec(v_fst_2849_);
lean_dec(v_head_2821_);
lean_del_object(v___x_2819_);
lean_dec(v_head_2817_);
lean_del_object(v___x_2815_);
v___x_3392_ = ((lean_object*)(l_main___closed__32));
v___x_3393_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_2837_, v___x_2855_);
v___x_3394_ = lean_string_append(v___x_3392_, v___x_3393_);
lean_dec_ref(v___x_3393_);
v___x_3395_ = ((lean_object*)(l_main___closed__33));
v___x_3396_ = lean_string_append(v___x_3394_, v___x_3395_);
v___x_3397_ = lean_mk_io_user_error(v___x_3396_);
if (v_isShared_3390_ == 0)
{
lean_ctor_set_tag(v___x_3389_, 1);
lean_ctor_set(v___x_3389_, 0, v___x_3397_);
v___x_3399_ = v___x_3389_;
goto v_reusejp_3398_;
}
else
{
lean_object* v_reuseFailAlloc_3400_; 
v_reuseFailAlloc_3400_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3400_, 0, v___x_3397_);
v___x_3399_ = v_reuseFailAlloc_3400_;
goto v_reusejp_3398_;
}
v_reusejp_3398_:
{
return v___x_3399_;
}
}
else
{
lean_object* v_val_3401_; lean_object* v___x_3402_; lean_object* v___x_3403_; lean_object* v___x_3404_; lean_object* v___x_3405_; uint8_t v___x_3406_; 
lean_del_object(v___x_3389_);
v_val_3401_ = lean_ctor_get(v___x_3391_, 0);
lean_inc(v_val_3401_);
lean_dec_ref_known(v___x_3391_, 1);
v___x_3402_ = l_Lean_Compiler_LCNF_impureSigExt;
v___x_3403_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_2830_, v___x_3402_, v_a_3387_, v_val_3401_, v___x_3200_);
v___x_3404_ = lean_array_get_size(v___x_3403_);
v___x_3405_ = ((lean_object*)(l_main___closed__34));
v___x_3406_ = lean_nat_dec_lt(v___x_2858_, v___x_3404_);
if (v___x_3406_ == 0)
{
lean_dec_ref(v___x_3403_);
lean_inc(v___y_3372_);
v___y_3361_ = v___y_3372_;
v___y_3362_ = v___y_3372_;
v___y_3363_ = v_val_3401_;
v___y_3364_ = v_a_3387_;
v___y_3365_ = v___x_3405_;
goto v___jp_3360_;
}
else
{
size_t v___x_3407_; size_t v___x_3408_; lean_object* v___x_3409_; 
v___x_3407_ = ((size_t)0ULL);
v___x_3408_ = lean_usize_of_nat(v___x_3404_);
lean_inc(v_a_3387_);
v___x_3409_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__18(v_a_3387_, v___x_3403_, v___x_3407_, v___x_3408_, v___x_3405_);
lean_dec_ref(v___x_3403_);
lean_inc(v___y_3372_);
v___y_3361_ = v___y_3372_;
v___y_3362_ = v___y_3372_;
v___y_3363_ = v_val_3401_;
v___y_3364_ = v_a_3387_;
v___y_3365_ = v___x_3409_;
goto v___jp_3360_;
}
}
}
}
else
{
lean_object* v_a_3411_; lean_object* v___x_3413_; uint8_t v_isShared_3414_; uint8_t v_isSharedCheck_3418_; 
lean_dec(v___y_3372_);
lean_dec_ref(v___x_2859_);
lean_del_object(v___x_2852_);
lean_dec(v_fst_2849_);
lean_dec(v_name_2837_);
lean_dec(v_head_2821_);
lean_del_object(v___x_2819_);
lean_dec(v_head_2817_);
lean_del_object(v___x_2815_);
v_a_3411_ = lean_ctor_get(v___x_3386_, 0);
v_isSharedCheck_3418_ = !lean_is_exclusive(v___x_3386_);
if (v_isSharedCheck_3418_ == 0)
{
v___x_3413_ = v___x_3386_;
v_isShared_3414_ = v_isSharedCheck_3418_;
goto v_resetjp_3412_;
}
else
{
lean_inc(v_a_3411_);
lean_dec(v___x_3386_);
v___x_3413_ = lean_box(0);
v_isShared_3414_ = v_isSharedCheck_3418_;
goto v_resetjp_3412_;
}
v_resetjp_3412_:
{
lean_object* v___x_3416_; 
if (v_isShared_3414_ == 0)
{
v___x_3416_ = v___x_3413_;
goto v_reusejp_3415_;
}
else
{
lean_object* v_reuseFailAlloc_3417_; 
v_reuseFailAlloc_3417_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3417_, 0, v_a_3411_);
v___x_3416_ = v_reuseFailAlloc_3417_;
goto v_reusejp_3415_;
}
v_reusejp_3415_:
{
return v___x_3416_;
}
}
}
}
else
{
lean_object* v_a_3419_; lean_object* v___x_3421_; uint8_t v_isShared_3422_; uint8_t v_isSharedCheck_3426_; 
lean_dec(v___y_3372_);
lean_dec_ref(v___x_2859_);
lean_del_object(v___x_2852_);
lean_dec(v_fst_2849_);
lean_dec(v_name_2837_);
lean_dec(v_head_2821_);
lean_del_object(v___x_2819_);
lean_dec(v_head_2817_);
lean_del_object(v___x_2815_);
v_a_3419_ = lean_ctor_get(v___x_3383_, 0);
v_isSharedCheck_3426_ = !lean_is_exclusive(v___x_3383_);
if (v_isSharedCheck_3426_ == 0)
{
v___x_3421_ = v___x_3383_;
v_isShared_3422_ = v_isSharedCheck_3426_;
goto v_resetjp_3420_;
}
else
{
lean_inc(v_a_3419_);
lean_dec(v___x_3383_);
v___x_3421_ = lean_box(0);
v_isShared_3422_ = v_isSharedCheck_3426_;
goto v_resetjp_3420_;
}
v_resetjp_3420_:
{
lean_object* v___x_3424_; 
if (v_isShared_3422_ == 0)
{
v___x_3424_ = v___x_3421_;
goto v_reusejp_3423_;
}
else
{
lean_object* v_reuseFailAlloc_3425_; 
v_reuseFailAlloc_3425_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3425_, 0, v_a_3419_);
v___x_3424_ = v_reuseFailAlloc_3425_;
goto v_reusejp_3423_;
}
v_reusejp_3423_:
{
return v___x_3424_;
}
}
}
}
else
{
lean_object* v_a_3427_; lean_object* v___x_3429_; uint8_t v_isShared_3430_; uint8_t v_isSharedCheck_3434_; 
lean_dec(v___y_3372_);
lean_dec_ref(v___x_2859_);
lean_del_object(v___x_2852_);
lean_dec(v_fst_2849_);
lean_dec(v_name_2837_);
lean_dec(v_head_2821_);
lean_del_object(v___x_2819_);
lean_dec(v_head_2817_);
lean_del_object(v___x_2815_);
v_a_3427_ = lean_ctor_get(v___x_3380_, 0);
v_isSharedCheck_3434_ = !lean_is_exclusive(v___x_3380_);
if (v_isSharedCheck_3434_ == 0)
{
v___x_3429_ = v___x_3380_;
v_isShared_3430_ = v_isSharedCheck_3434_;
goto v_resetjp_3428_;
}
else
{
lean_inc(v_a_3427_);
lean_dec(v___x_3380_);
v___x_3429_ = lean_box(0);
v_isShared_3430_ = v_isSharedCheck_3434_;
goto v_resetjp_3428_;
}
v_resetjp_3428_:
{
lean_object* v___x_3432_; 
if (v_isShared_3430_ == 0)
{
v___x_3432_ = v___x_3429_;
goto v_reusejp_3431_;
}
else
{
lean_object* v_reuseFailAlloc_3433_; 
v_reuseFailAlloc_3433_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3433_, 0, v_a_3427_);
v___x_3432_ = v_reuseFailAlloc_3433_;
goto v_reusejp_3431_;
}
v_reusejp_3431_:
{
return v___x_3432_;
}
}
}
}
else
{
lean_object* v_a_3435_; lean_object* v___x_3437_; uint8_t v_isShared_3438_; uint8_t v_isSharedCheck_3442_; 
lean_dec(v___y_3372_);
lean_dec_ref(v___x_2859_);
lean_del_object(v___x_2852_);
lean_dec(v_fst_2849_);
lean_dec(v_name_2837_);
lean_dec(v_head_2821_);
lean_del_object(v___x_2819_);
lean_dec(v_head_2817_);
lean_del_object(v___x_2815_);
v_a_3435_ = lean_ctor_get(v___x_3376_, 0);
v_isSharedCheck_3442_ = !lean_is_exclusive(v___x_3376_);
if (v_isSharedCheck_3442_ == 0)
{
v___x_3437_ = v___x_3376_;
v_isShared_3438_ = v_isSharedCheck_3442_;
goto v_resetjp_3436_;
}
else
{
lean_inc(v_a_3435_);
lean_dec(v___x_3376_);
v___x_3437_ = lean_box(0);
v_isShared_3438_ = v_isSharedCheck_3442_;
goto v_resetjp_3436_;
}
v_resetjp_3436_:
{
lean_object* v___x_3440_; 
if (v_isShared_3438_ == 0)
{
v___x_3440_ = v___x_3437_;
goto v_reusejp_3439_;
}
else
{
lean_object* v_reuseFailAlloc_3441_; 
v_reuseFailAlloc_3441_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3441_, 0, v_a_3435_);
v___x_3440_ = v_reuseFailAlloc_3441_;
goto v_reusejp_3439_;
}
v_reusejp_3439_:
{
return v___x_3440_;
}
}
}
}
v___jp_3443_:
{
lean_object* v___x_3445_; lean_object* v___x_3446_; lean_object* v___x_3447_; lean_object* v___x_3448_; lean_object* v___x_3449_; lean_object* v___f_3450_; lean_object* v___x_3451_; lean_object* v___x_3452_; lean_object* v___x_3453_; 
v___x_3445_ = l_Lean_instInhabitedImportState_default;
v___x_3446_ = lean_box(v___x_3200_);
v___x_3447_ = lean_box(v___y_3444_);
v___x_3448_ = lean_box(v___x_2855_);
v___x_3449_ = lean_box(v___x_2842_);
lean_inc_ref(v___x_2859_);
lean_inc(v_name_2837_);
v___f_3450_ = lean_alloc_closure((void*)(l_main___lam__1___boxed), 10, 9);
lean_closure_set(v___f_3450_, 0, v___x_3445_);
lean_closure_set(v___f_3450_, 1, v___x_3199_);
lean_closure_set(v___f_3450_, 2, v___x_3446_);
lean_closure_set(v___f_3450_, 3, v_importArts_2839_);
lean_closure_set(v___f_3450_, 4, v___x_3447_);
lean_closure_set(v___f_3450_, 5, v___x_3448_);
lean_closure_set(v___f_3450_, 6, v_name_2837_);
lean_closure_set(v___f_3450_, 7, v___x_2859_);
lean_closure_set(v___f_3450_, 8, v___x_3449_);
v___x_3451_ = lean_alloc_closure((void*)(l_Lean_withImporting___boxed), 3, 2);
lean_closure_set(v___x_3451_, 0, lean_box(0));
lean_closure_set(v___x_3451_, 1, v___f_3450_);
v___x_3452_ = lean_box(0);
v___x_3453_ = l_Lean_profileitIOUnsafe___redArg(v___x_3195_, v___x_2859_, v___x_3451_, v___x_3452_);
if (lean_obj_tag(v___x_3453_) == 0)
{
lean_object* v_a_3454_; lean_object* v___x_3455_; lean_object* v_toEnvExtension_3456_; lean_object* v_asyncMode_3457_; uint8_t v_logWrites_3458_; lean_object* v___x_3459_; 
v_a_3454_ = lean_ctor_get(v___x_3453_, 0);
lean_inc(v_a_3454_);
lean_dec_ref_known(v___x_3453_, 1);
v___x_3455_ = l___private_Lean_Compiler_ModPkgExt_0__Lean_modPkgExt;
v_toEnvExtension_3456_ = lean_ctor_get(v___x_3455_, 0);
v_asyncMode_3457_ = lean_ctor_get(v_toEnvExtension_3456_, 2);
v_logWrites_3458_ = lean_ctor_get_uint8(v_toEnvExtension_3456_, sizeof(void*)*6);
lean_inc(v_name_2837_);
v___x_3459_ = l_Lean_Environment_setMainModule(v_a_3454_, v_name_2837_);
if (v_logWrites_3458_ == 0)
{
lean_object* v___x_3460_; 
lean_inc_ref(v_toEnvExtension_3456_);
v___x_3460_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore___redArg(v_toEnvExtension_3456_, v___x_3459_, v___f_2841_, v_asyncMode_3457_, v___x_3452_, v___x_2855_);
v___y_3372_ = v___x_3452_;
v___y_3373_ = v___x_3460_;
goto v___jp_3371_;
}
else
{
lean_object* v___x_3461_; lean_object* v___x_3462_; 
lean_inc_ref_n(v_toEnvExtension_3456_, 2);
v___x_3461_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite___redArg(v_toEnvExtension_3456_, v___x_3459_);
lean_dec_ref(v___x_3459_);
v___x_3462_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore___redArg(v_toEnvExtension_3456_, v___x_3461_, v___f_2841_, v_asyncMode_3457_, v___x_3452_, v___x_2855_);
v___y_3372_ = v___x_3452_;
v___y_3373_ = v___x_3462_;
goto v___jp_3371_;
}
}
else
{
lean_object* v_a_3463_; lean_object* v___x_3465_; uint8_t v_isShared_3466_; uint8_t v_isSharedCheck_3470_; 
lean_dec_ref(v___x_2859_);
lean_del_object(v___x_2852_);
lean_dec(v_fst_2849_);
lean_dec_ref(v___f_2841_);
lean_dec(v_name_2837_);
lean_dec(v_head_2821_);
lean_del_object(v___x_2819_);
lean_dec(v_head_2817_);
lean_del_object(v___x_2815_);
v_a_3463_ = lean_ctor_get(v___x_3453_, 0);
v_isSharedCheck_3470_ = !lean_is_exclusive(v___x_3453_);
if (v_isSharedCheck_3470_ == 0)
{
v___x_3465_ = v___x_3453_;
v_isShared_3466_ = v_isSharedCheck_3470_;
goto v_resetjp_3464_;
}
else
{
lean_inc(v_a_3463_);
lean_dec(v___x_3453_);
v___x_3465_ = lean_box(0);
v_isShared_3466_ = v_isSharedCheck_3470_;
goto v_resetjp_3464_;
}
v_resetjp_3464_:
{
lean_object* v___x_3468_; 
if (v_isShared_3466_ == 0)
{
v___x_3468_ = v___x_3465_;
goto v_reusejp_3467_;
}
else
{
lean_object* v_reuseFailAlloc_3469_; 
v_reuseFailAlloc_3469_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3469_, 0, v_a_3463_);
v___x_3468_ = v_reuseFailAlloc_3469_;
goto v_reusejp_3467_;
}
v_reusejp_3467_:
{
return v___x_3468_;
}
}
}
}
}
else
{
lean_object* v_a_3472_; lean_object* v___x_3474_; uint8_t v_isShared_3475_; uint8_t v_isSharedCheck_3479_; 
lean_dec_ref(v___x_2859_);
lean_del_object(v___x_2852_);
lean_dec(v_fst_2849_);
lean_dec_ref(v___f_2841_);
lean_dec(v_importArts_2839_);
lean_dec(v_name_2837_);
lean_dec(v_head_2821_);
lean_del_object(v___x_2819_);
lean_dec(v_head_2817_);
lean_del_object(v___x_2815_);
v_a_3472_ = lean_ctor_get(v___x_3194_, 0);
v_isSharedCheck_3479_ = !lean_is_exclusive(v___x_3194_);
if (v_isSharedCheck_3479_ == 0)
{
v___x_3474_ = v___x_3194_;
v_isShared_3475_ = v_isSharedCheck_3479_;
goto v_resetjp_3473_;
}
else
{
lean_inc(v_a_3472_);
lean_dec(v___x_3194_);
v___x_3474_ = lean_box(0);
v_isShared_3475_ = v_isSharedCheck_3479_;
goto v_resetjp_3473_;
}
v_resetjp_3473_:
{
lean_object* v___x_3477_; 
if (v_isShared_3475_ == 0)
{
v___x_3477_ = v___x_3474_;
goto v_reusejp_3476_;
}
else
{
lean_object* v_reuseFailAlloc_3478_; 
v_reuseFailAlloc_3478_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3478_, 0, v_a_3472_);
v___x_3477_ = v_reuseFailAlloc_3478_;
goto v_reusejp_3476_;
}
v_reusejp_3476_:
{
return v___x_3477_;
}
}
}
v___jp_2860_:
{
lean_object* v___x_2883_; lean_object* v_messages_2884_; lean_object* v_env_2885_; lean_object* v___x_2887_; uint8_t v_isShared_2888_; uint8_t v_isSharedCheck_3011_; 
v___x_2883_ = lean_st_ref_get(v___y_2879_);
lean_dec(v___y_2879_);
v_messages_2884_ = lean_ctor_get(v___x_2883_, 7);
v_env_2885_ = lean_ctor_get(v___x_2883_, 0);
v_isSharedCheck_3011_ = !lean_is_exclusive(v___x_2883_);
if (v_isSharedCheck_3011_ == 0)
{
lean_object* v_unused_3012_; lean_object* v_unused_3013_; lean_object* v_unused_3014_; lean_object* v_unused_3015_; lean_object* v_unused_3016_; lean_object* v_unused_3017_; lean_object* v_unused_3018_; lean_object* v_unused_3019_; 
v_unused_3012_ = lean_ctor_get(v___x_2883_, 9);
lean_dec(v_unused_3012_);
v_unused_3013_ = lean_ctor_get(v___x_2883_, 8);
lean_dec(v_unused_3013_);
v_unused_3014_ = lean_ctor_get(v___x_2883_, 6);
lean_dec(v_unused_3014_);
v_unused_3015_ = lean_ctor_get(v___x_2883_, 5);
lean_dec(v_unused_3015_);
v_unused_3016_ = lean_ctor_get(v___x_2883_, 4);
lean_dec(v_unused_3016_);
v_unused_3017_ = lean_ctor_get(v___x_2883_, 3);
lean_dec(v_unused_3017_);
v_unused_3018_ = lean_ctor_get(v___x_2883_, 2);
lean_dec(v_unused_3018_);
v_unused_3019_ = lean_ctor_get(v___x_2883_, 1);
lean_dec(v_unused_3019_);
v___x_2887_ = v___x_2883_;
v_isShared_2888_ = v_isSharedCheck_3011_;
goto v_resetjp_2886_;
}
else
{
lean_inc(v_messages_2884_);
lean_inc(v_env_2885_);
lean_dec(v___x_2883_);
v___x_2887_ = lean_box(0);
v_isShared_2888_ = v_isSharedCheck_3011_;
goto v_resetjp_2886_;
}
v_resetjp_2886_:
{
lean_object* v_unreported_2889_; lean_object* v___x_2890_; lean_object* v___x_2891_; 
v_unreported_2889_ = lean_ctor_get(v_messages_2884_, 1);
v___x_2890_ = lean_box(0);
v___x_2891_ = l_Lean_PersistentArray_forIn___at___00main_spec__7(v_unreported_2889_, v___x_2890_);
if (lean_obj_tag(v___x_2891_) == 0)
{
lean_object* v___x_2893_; uint8_t v_isShared_2894_; uint8_t v_isSharedCheck_3001_; 
v_isSharedCheck_3001_ = !lean_is_exclusive(v___x_2891_);
if (v_isSharedCheck_3001_ == 0)
{
lean_object* v_unused_3002_; 
v_unused_3002_ = lean_ctor_get(v___x_2891_, 0);
lean_dec(v_unused_3002_);
v___x_2893_ = v___x_2891_;
v_isShared_2894_ = v_isSharedCheck_3001_;
goto v_resetjp_2892_;
}
else
{
lean_dec(v___x_2891_);
v___x_2893_ = lean_box(0);
v_isShared_2894_ = v_isSharedCheck_3001_;
goto v_resetjp_2892_;
}
v_resetjp_2892_:
{
uint8_t v___x_2895_; 
v___x_2895_ = l_Lean_MessageLog_hasErrors(v_messages_2884_);
lean_dec_ref(v_messages_2884_);
if (v___x_2895_ == 0)
{
lean_object* v___x_2896_; lean_object* v___x_2897_; lean_object* v___x_2898_; 
lean_del_object(v___x_2893_);
v___x_2896_ = ((lean_object*)(l_main___closed__9));
lean_inc(v_head_2817_);
v___x_2897_ = l_System_FilePath_addExtension(v_head_2817_, v___x_2896_);
lean_inc_ref(v_env_2885_);
v___x_2898_ = l___private_LeanIR_0__mkIRSigData(v_env_2885_);
if (lean_obj_tag(v___x_2898_) == 0)
{
lean_object* v_a_2899_; lean_object* v___x_2900_; 
v_a_2899_ = lean_ctor_get(v___x_2898_, 0);
lean_inc(v_a_2899_);
lean_dec_ref_known(v___x_2898_, 1);
lean_inc_ref(v_env_2885_);
v___x_2900_ = l___private_LeanIR_0__mkIRData(v_env_2885_);
if (lean_obj_tag(v___x_2900_) == 0)
{
lean_object* v_a_2901_; lean_object* v___x_2902_; lean_object* v___x_2903_; lean_object* v___x_2904_; lean_object* v___x_2906_; 
v_a_2901_ = lean_ctor_get(v___x_2900_, 0);
lean_inc(v_a_2901_);
lean_dec_ref_known(v___x_2900_, 1);
v___x_2902_ = l_Lean_Environment_mainModule(v_env_2885_);
v___x_2903_ = ((lean_object*)(l_main___closed__11));
v___x_2904_ = l_Lean_Name_append(v___x_2902_, v___x_2903_);
if (v_isShared_2853_ == 0)
{
lean_ctor_set(v___x_2852_, 1, v_a_2899_);
lean_ctor_set(v___x_2852_, 0, v___x_2897_);
v___x_2906_ = v___x_2852_;
goto v_reusejp_2905_;
}
else
{
lean_object* v_reuseFailAlloc_2980_; 
v_reuseFailAlloc_2980_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2980_, 0, v___x_2897_);
lean_ctor_set(v_reuseFailAlloc_2980_, 1, v_a_2899_);
v___x_2906_ = v_reuseFailAlloc_2980_;
goto v_reusejp_2905_;
}
v_reusejp_2905_:
{
lean_object* v___x_2908_; 
lean_inc(v_head_2817_);
if (v_isShared_2820_ == 0)
{
lean_ctor_set_tag(v___x_2819_, 0);
lean_ctor_set(v___x_2819_, 1, v_a_2901_);
v___x_2908_ = v___x_2819_;
goto v_reusejp_2907_;
}
else
{
lean_object* v_reuseFailAlloc_2979_; 
v_reuseFailAlloc_2979_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2979_, 0, v_head_2817_);
lean_ctor_set(v_reuseFailAlloc_2979_, 1, v_a_2901_);
v___x_2908_ = v_reuseFailAlloc_2979_;
goto v_reusejp_2907_;
}
v_reusejp_2907_:
{
lean_object* v___x_2909_; lean_object* v___x_2910_; lean_object* v___x_2911_; lean_object* v___x_2912_; lean_object* v___x_2913_; 
v___x_2909_ = lean_unsigned_to_nat(2u);
v___x_2910_ = lean_mk_empty_array_with_capacity(v___x_2909_);
v___x_2911_ = lean_array_push(v___x_2910_, v___x_2906_);
v___x_2912_ = lean_array_push(v___x_2911_, v___x_2908_);
v___x_2913_ = l_Lean_saveModuleDataParts(v___x_2904_, v___x_2912_);
lean_dec(v___x_2904_);
if (lean_obj_tag(v___x_2913_) == 0)
{
uint8_t v___x_2914_; lean_object* v___x_2915_; 
lean_dec_ref_known(v___x_2913_, 1);
v___x_2914_ = 1;
v___x_2915_ = lean_io_prim_handle_mk(v_head_2821_, v___x_2914_);
if (lean_obj_tag(v___x_2915_) == 0)
{
lean_object* v_a_2916_; lean_object* v___x_2917_; lean_object* v___x_2918_; uint16_t v___x_2919_; lean_object* v___x_2921_; 
lean_dec(v_head_2821_);
v_a_2916_ = lean_ctor_get(v___x_2915_, 0);
lean_inc(v_a_2916_);
lean_dec_ref_known(v___x_2915_, 1);
v___x_2917_ = ((lean_object*)(l_main___closed__12));
v___x_2918_ = l_Lean_Core_getMaxHeartbeats(v___y_2882_);
v___x_2919_ = l_Lean_OptionFlags_ofOptions(v___y_2882_);
lean_inc_ref(v___y_2877_);
lean_inc_ref(v___y_2874_);
lean_inc_ref(v___y_2872_);
lean_inc_ref(v___y_2875_);
lean_inc_ref(v___y_2881_);
lean_inc_ref(v___y_2878_);
lean_inc_ref(v___y_2880_);
lean_inc(v___y_2876_);
lean_inc_ref(v_env_2885_);
if (v_isShared_2888_ == 0)
{
lean_ctor_set(v___x_2887_, 9, v___y_2877_);
lean_ctor_set(v___x_2887_, 8, v___y_2874_);
lean_ctor_set(v___x_2887_, 7, v___y_2872_);
lean_ctor_set(v___x_2887_, 6, v___y_2875_);
lean_ctor_set(v___x_2887_, 5, v___y_2881_);
lean_ctor_set(v___x_2887_, 4, v___y_2878_);
lean_ctor_set(v___x_2887_, 3, v___y_2873_);
lean_ctor_set(v___x_2887_, 2, v___y_2880_);
lean_ctor_set(v___x_2887_, 1, v___y_2876_);
v___x_2921_ = v___x_2887_;
goto v_reusejp_2920_;
}
else
{
lean_object* v_reuseFailAlloc_2948_; 
v_reuseFailAlloc_2948_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2948_, 0, v_env_2885_);
lean_ctor_set(v_reuseFailAlloc_2948_, 1, v___y_2876_);
lean_ctor_set(v_reuseFailAlloc_2948_, 2, v___y_2880_);
lean_ctor_set(v_reuseFailAlloc_2948_, 3, v___y_2873_);
lean_ctor_set(v_reuseFailAlloc_2948_, 4, v___y_2878_);
lean_ctor_set(v_reuseFailAlloc_2948_, 5, v___y_2881_);
lean_ctor_set(v_reuseFailAlloc_2948_, 6, v___y_2875_);
lean_ctor_set(v_reuseFailAlloc_2948_, 7, v___y_2872_);
lean_ctor_set(v_reuseFailAlloc_2948_, 8, v___y_2874_);
lean_ctor_set(v_reuseFailAlloc_2948_, 9, v___y_2877_);
v___x_2921_ = v_reuseFailAlloc_2948_;
goto v_reusejp_2920_;
}
v_reusejp_2920_:
{
lean_object* v___x_2922_; lean_object* v___x_2923_; lean_object* v___x_2924_; lean_object* v___x_2925_; lean_object* v___x_2926_; lean_object* v___f_2927_; lean_object* v___x_2928_; 
v___x_2922_ = lean_box(v___x_2919_);
v___x_2923_ = lean_box(v___y_2862_);
v___x_2924_ = lean_box(v___x_2842_);
v___x_2925_ = lean_box(v___y_2863_);
v___x_2926_ = lean_box(v___x_2895_);
lean_inc_ref(v___y_2867_);
lean_inc_ref(v___y_2870_);
v___f_2927_ = lean_alloc_closure((void*)(l_main___lam__2___boxed), 20, 19);
lean_closure_set(v___f_2927_, 0, v___x_2921_);
lean_closure_set(v___f_2927_, 1, v___y_2870_);
lean_closure_set(v___f_2927_, 2, v___x_2922_);
lean_closure_set(v___f_2927_, 3, v_name_2837_);
lean_closure_set(v___f_2927_, 4, v_a_2916_);
lean_closure_set(v___f_2927_, 5, v___x_2923_);
lean_closure_set(v___f_2927_, 6, v___y_2867_);
lean_closure_set(v___f_2927_, 7, v_head_2817_);
lean_closure_set(v___f_2927_, 8, v___y_2866_);
lean_closure_set(v___f_2927_, 9, v___y_2861_);
lean_closure_set(v___f_2927_, 10, v___y_2869_);
lean_closure_set(v___f_2927_, 11, v___x_2918_);
lean_closure_set(v___f_2927_, 12, v___y_2868_);
lean_closure_set(v___f_2927_, 13, v___y_2864_);
lean_closure_set(v___f_2927_, 14, v___x_2858_);
lean_closure_set(v___f_2927_, 15, v___y_2865_);
lean_closure_set(v___f_2927_, 16, v___x_2924_);
lean_closure_set(v___f_2927_, 17, v___x_2925_);
lean_closure_set(v___f_2927_, 18, v___x_2926_);
v___x_2928_ = l_Lean_profileitIOUnsafe___redArg(v___x_2917_, v___x_2859_, v___f_2927_, v___y_2871_);
lean_dec_ref(v___x_2859_);
if (lean_obj_tag(v___x_2928_) == 0)
{
lean_object* v___x_2929_; uint8_t v___x_2930_; 
lean_dec_ref_known(v___x_2928_, 1);
v___x_2929_ = lean_display_cumulative_profiling_times();
v___x_2930_ = lean_unbox(v_fst_2849_);
lean_dec(v_fst_2849_);
if (v___x_2930_ == 0)
{
lean_dec_ref(v_env_2885_);
goto v___jp_2808_;
}
else
{
lean_object* v___x_2931_; 
v___x_2931_ = l_Lean_Environment_displayStats(v_env_2885_);
if (lean_obj_tag(v___x_2931_) == 0)
{
lean_dec_ref_known(v___x_2931_, 1);
goto v___jp_2808_;
}
else
{
lean_object* v_a_2932_; lean_object* v___x_2934_; uint8_t v_isShared_2935_; uint8_t v_isSharedCheck_2939_; 
v_a_2932_ = lean_ctor_get(v___x_2931_, 0);
v_isSharedCheck_2939_ = !lean_is_exclusive(v___x_2931_);
if (v_isSharedCheck_2939_ == 0)
{
v___x_2934_ = v___x_2931_;
v_isShared_2935_ = v_isSharedCheck_2939_;
goto v_resetjp_2933_;
}
else
{
lean_inc(v_a_2932_);
lean_dec(v___x_2931_);
v___x_2934_ = lean_box(0);
v_isShared_2935_ = v_isSharedCheck_2939_;
goto v_resetjp_2933_;
}
v_resetjp_2933_:
{
lean_object* v___x_2937_; 
if (v_isShared_2935_ == 0)
{
v___x_2937_ = v___x_2934_;
goto v_reusejp_2936_;
}
else
{
lean_object* v_reuseFailAlloc_2938_; 
v_reuseFailAlloc_2938_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2938_, 0, v_a_2932_);
v___x_2937_ = v_reuseFailAlloc_2938_;
goto v_reusejp_2936_;
}
v_reusejp_2936_:
{
return v___x_2937_;
}
}
}
}
}
else
{
lean_object* v_a_2940_; lean_object* v___x_2942_; uint8_t v_isShared_2943_; uint8_t v_isSharedCheck_2947_; 
lean_dec_ref(v_env_2885_);
lean_dec(v_fst_2849_);
v_a_2940_ = lean_ctor_get(v___x_2928_, 0);
v_isSharedCheck_2947_ = !lean_is_exclusive(v___x_2928_);
if (v_isSharedCheck_2947_ == 0)
{
v___x_2942_ = v___x_2928_;
v_isShared_2943_ = v_isSharedCheck_2947_;
goto v_resetjp_2941_;
}
else
{
lean_inc(v_a_2940_);
lean_dec(v___x_2928_);
v___x_2942_ = lean_box(0);
v_isShared_2943_ = v_isSharedCheck_2947_;
goto v_resetjp_2941_;
}
v_resetjp_2941_:
{
lean_object* v___x_2945_; 
if (v_isShared_2943_ == 0)
{
v___x_2945_ = v___x_2942_;
goto v_reusejp_2944_;
}
else
{
lean_object* v_reuseFailAlloc_2946_; 
v_reuseFailAlloc_2946_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2946_, 0, v_a_2940_);
v___x_2945_ = v_reuseFailAlloc_2946_;
goto v_reusejp_2944_;
}
v_reusejp_2944_:
{
return v___x_2945_;
}
}
}
}
}
else
{
lean_object* v___x_2949_; lean_object* v___x_2950_; lean_object* v___x_2951_; lean_object* v___x_2952_; lean_object* v___x_2953_; 
lean_dec_ref_known(v___x_2915_, 1);
lean_del_object(v___x_2887_);
lean_dec_ref(v_env_2885_);
lean_dec_ref(v___y_2873_);
lean_dec(v___y_2871_);
lean_dec(v___y_2869_);
lean_dec(v___y_2868_);
lean_dec_ref(v___y_2866_);
lean_dec(v___y_2865_);
lean_dec(v___y_2864_);
lean_dec(v___y_2861_);
lean_dec_ref(v___x_2859_);
lean_dec(v_fst_2849_);
lean_dec(v_name_2837_);
lean_dec(v_head_2817_);
v___x_2949_ = ((lean_object*)(l_main___closed__13));
v___x_2950_ = lean_string_append(v___x_2949_, v_head_2821_);
lean_dec(v_head_2821_);
v___x_2951_ = ((lean_object*)(l___private_LeanIR_0__setConfigOption___closed__3));
v___x_2952_ = lean_string_append(v___x_2950_, v___x_2951_);
v___x_2953_ = l_IO_eprintln___at___00main_spec__6(v___x_2952_);
if (lean_obj_tag(v___x_2953_) == 0)
{
lean_object* v___x_2955_; uint8_t v_isShared_2956_; uint8_t v_isSharedCheck_2961_; 
v_isSharedCheck_2961_ = !lean_is_exclusive(v___x_2953_);
if (v_isSharedCheck_2961_ == 0)
{
lean_object* v_unused_2962_; 
v_unused_2962_ = lean_ctor_get(v___x_2953_, 0);
lean_dec(v_unused_2962_);
v___x_2955_ = v___x_2953_;
v_isShared_2956_ = v_isSharedCheck_2961_;
goto v_resetjp_2954_;
}
else
{
lean_dec(v___x_2953_);
v___x_2955_ = lean_box(0);
v_isShared_2956_ = v_isSharedCheck_2961_;
goto v_resetjp_2954_;
}
v_resetjp_2954_:
{
lean_object* v___x_2957_; lean_object* v___x_2959_; 
v___x_2957_ = l_main___boxed__const__1;
if (v_isShared_2956_ == 0)
{
lean_ctor_set(v___x_2955_, 0, v___x_2957_);
v___x_2959_ = v___x_2955_;
goto v_reusejp_2958_;
}
else
{
lean_object* v_reuseFailAlloc_2960_; 
v_reuseFailAlloc_2960_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2960_, 0, v___x_2957_);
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
lean_object* v_a_2963_; lean_object* v___x_2965_; uint8_t v_isShared_2966_; uint8_t v_isSharedCheck_2970_; 
v_a_2963_ = lean_ctor_get(v___x_2953_, 0);
v_isSharedCheck_2970_ = !lean_is_exclusive(v___x_2953_);
if (v_isSharedCheck_2970_ == 0)
{
v___x_2965_ = v___x_2953_;
v_isShared_2966_ = v_isSharedCheck_2970_;
goto v_resetjp_2964_;
}
else
{
lean_inc(v_a_2963_);
lean_dec(v___x_2953_);
v___x_2965_ = lean_box(0);
v_isShared_2966_ = v_isSharedCheck_2970_;
goto v_resetjp_2964_;
}
v_resetjp_2964_:
{
lean_object* v___x_2968_; 
if (v_isShared_2966_ == 0)
{
v___x_2968_ = v___x_2965_;
goto v_reusejp_2967_;
}
else
{
lean_object* v_reuseFailAlloc_2969_; 
v_reuseFailAlloc_2969_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2969_, 0, v_a_2963_);
v___x_2968_ = v_reuseFailAlloc_2969_;
goto v_reusejp_2967_;
}
v_reusejp_2967_:
{
return v___x_2968_;
}
}
}
}
}
else
{
lean_object* v_a_2971_; lean_object* v___x_2973_; uint8_t v_isShared_2974_; uint8_t v_isSharedCheck_2978_; 
lean_del_object(v___x_2887_);
lean_dec_ref(v_env_2885_);
lean_dec_ref(v___y_2873_);
lean_dec(v___y_2871_);
lean_dec(v___y_2869_);
lean_dec(v___y_2868_);
lean_dec_ref(v___y_2866_);
lean_dec(v___y_2865_);
lean_dec(v___y_2864_);
lean_dec(v___y_2861_);
lean_dec_ref(v___x_2859_);
lean_dec(v_fst_2849_);
lean_dec(v_name_2837_);
lean_dec(v_head_2821_);
lean_dec(v_head_2817_);
v_a_2971_ = lean_ctor_get(v___x_2913_, 0);
v_isSharedCheck_2978_ = !lean_is_exclusive(v___x_2913_);
if (v_isSharedCheck_2978_ == 0)
{
v___x_2973_ = v___x_2913_;
v_isShared_2974_ = v_isSharedCheck_2978_;
goto v_resetjp_2972_;
}
else
{
lean_inc(v_a_2971_);
lean_dec(v___x_2913_);
v___x_2973_ = lean_box(0);
v_isShared_2974_ = v_isSharedCheck_2978_;
goto v_resetjp_2972_;
}
v_resetjp_2972_:
{
lean_object* v___x_2976_; 
if (v_isShared_2974_ == 0)
{
v___x_2976_ = v___x_2973_;
goto v_reusejp_2975_;
}
else
{
lean_object* v_reuseFailAlloc_2977_; 
v_reuseFailAlloc_2977_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2977_, 0, v_a_2971_);
v___x_2976_ = v_reuseFailAlloc_2977_;
goto v_reusejp_2975_;
}
v_reusejp_2975_:
{
return v___x_2976_;
}
}
}
}
}
}
else
{
lean_object* v_a_2981_; lean_object* v___x_2983_; uint8_t v_isShared_2984_; uint8_t v_isSharedCheck_2988_; 
lean_dec(v_a_2899_);
lean_dec_ref(v___x_2897_);
lean_del_object(v___x_2887_);
lean_dec_ref(v_env_2885_);
lean_dec_ref(v___y_2873_);
lean_dec(v___y_2871_);
lean_dec(v___y_2869_);
lean_dec(v___y_2868_);
lean_dec_ref(v___y_2866_);
lean_dec(v___y_2865_);
lean_dec(v___y_2864_);
lean_dec(v___y_2861_);
lean_dec_ref(v___x_2859_);
lean_del_object(v___x_2852_);
lean_dec(v_fst_2849_);
lean_dec(v_name_2837_);
lean_dec(v_head_2821_);
lean_del_object(v___x_2819_);
lean_dec(v_head_2817_);
v_a_2981_ = lean_ctor_get(v___x_2900_, 0);
v_isSharedCheck_2988_ = !lean_is_exclusive(v___x_2900_);
if (v_isSharedCheck_2988_ == 0)
{
v___x_2983_ = v___x_2900_;
v_isShared_2984_ = v_isSharedCheck_2988_;
goto v_resetjp_2982_;
}
else
{
lean_inc(v_a_2981_);
lean_dec(v___x_2900_);
v___x_2983_ = lean_box(0);
v_isShared_2984_ = v_isSharedCheck_2988_;
goto v_resetjp_2982_;
}
v_resetjp_2982_:
{
lean_object* v___x_2986_; 
if (v_isShared_2984_ == 0)
{
v___x_2986_ = v___x_2983_;
goto v_reusejp_2985_;
}
else
{
lean_object* v_reuseFailAlloc_2987_; 
v_reuseFailAlloc_2987_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2987_, 0, v_a_2981_);
v___x_2986_ = v_reuseFailAlloc_2987_;
goto v_reusejp_2985_;
}
v_reusejp_2985_:
{
return v___x_2986_;
}
}
}
}
else
{
lean_object* v_a_2989_; lean_object* v___x_2991_; uint8_t v_isShared_2992_; uint8_t v_isSharedCheck_2996_; 
lean_dec_ref(v___x_2897_);
lean_del_object(v___x_2887_);
lean_dec_ref(v_env_2885_);
lean_dec_ref(v___y_2873_);
lean_dec(v___y_2871_);
lean_dec(v___y_2869_);
lean_dec(v___y_2868_);
lean_dec_ref(v___y_2866_);
lean_dec(v___y_2865_);
lean_dec(v___y_2864_);
lean_dec(v___y_2861_);
lean_dec_ref(v___x_2859_);
lean_del_object(v___x_2852_);
lean_dec(v_fst_2849_);
lean_dec(v_name_2837_);
lean_dec(v_head_2821_);
lean_del_object(v___x_2819_);
lean_dec(v_head_2817_);
v_a_2989_ = lean_ctor_get(v___x_2898_, 0);
v_isSharedCheck_2996_ = !lean_is_exclusive(v___x_2898_);
if (v_isSharedCheck_2996_ == 0)
{
v___x_2991_ = v___x_2898_;
v_isShared_2992_ = v_isSharedCheck_2996_;
goto v_resetjp_2990_;
}
else
{
lean_inc(v_a_2989_);
lean_dec(v___x_2898_);
v___x_2991_ = lean_box(0);
v_isShared_2992_ = v_isSharedCheck_2996_;
goto v_resetjp_2990_;
}
v_resetjp_2990_:
{
lean_object* v___x_2994_; 
if (v_isShared_2992_ == 0)
{
v___x_2994_ = v___x_2991_;
goto v_reusejp_2993_;
}
else
{
lean_object* v_reuseFailAlloc_2995_; 
v_reuseFailAlloc_2995_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2995_, 0, v_a_2989_);
v___x_2994_ = v_reuseFailAlloc_2995_;
goto v_reusejp_2993_;
}
v_reusejp_2993_:
{
return v___x_2994_;
}
}
}
}
else
{
lean_object* v___x_2997_; lean_object* v___x_2999_; 
lean_del_object(v___x_2887_);
lean_dec_ref(v_env_2885_);
lean_dec_ref(v___y_2873_);
lean_dec(v___y_2871_);
lean_dec(v___y_2869_);
lean_dec(v___y_2868_);
lean_dec_ref(v___y_2866_);
lean_dec(v___y_2865_);
lean_dec(v___y_2864_);
lean_dec(v___y_2861_);
lean_dec_ref(v___x_2859_);
lean_del_object(v___x_2852_);
lean_dec(v_fst_2849_);
lean_dec(v_name_2837_);
lean_dec(v_head_2821_);
lean_del_object(v___x_2819_);
lean_dec(v_head_2817_);
v___x_2997_ = l_main___boxed__const__1;
if (v_isShared_2894_ == 0)
{
lean_ctor_set(v___x_2893_, 0, v___x_2997_);
v___x_2999_ = v___x_2893_;
goto v_reusejp_2998_;
}
else
{
lean_object* v_reuseFailAlloc_3000_; 
v_reuseFailAlloc_3000_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3000_, 0, v___x_2997_);
v___x_2999_ = v_reuseFailAlloc_3000_;
goto v_reusejp_2998_;
}
v_reusejp_2998_:
{
return v___x_2999_;
}
}
}
}
else
{
lean_object* v_a_3003_; lean_object* v___x_3005_; uint8_t v_isShared_3006_; uint8_t v_isSharedCheck_3010_; 
lean_del_object(v___x_2887_);
lean_dec_ref(v_env_2885_);
lean_dec_ref(v_messages_2884_);
lean_dec_ref(v___y_2873_);
lean_dec(v___y_2871_);
lean_dec(v___y_2869_);
lean_dec(v___y_2868_);
lean_dec_ref(v___y_2866_);
lean_dec(v___y_2865_);
lean_dec(v___y_2864_);
lean_dec(v___y_2861_);
lean_dec_ref(v___x_2859_);
lean_del_object(v___x_2852_);
lean_dec(v_fst_2849_);
lean_dec(v_name_2837_);
lean_dec(v_head_2821_);
lean_del_object(v___x_2819_);
lean_dec(v_head_2817_);
v_a_3003_ = lean_ctor_get(v___x_2891_, 0);
v_isSharedCheck_3010_ = !lean_is_exclusive(v___x_2891_);
if (v_isSharedCheck_3010_ == 0)
{
v___x_3005_ = v___x_2891_;
v_isShared_3006_ = v_isSharedCheck_3010_;
goto v_resetjp_3004_;
}
else
{
lean_inc(v_a_3003_);
lean_dec(v___x_2891_);
v___x_3005_ = lean_box(0);
v_isShared_3006_ = v_isSharedCheck_3010_;
goto v_resetjp_3004_;
}
v_resetjp_3004_:
{
lean_object* v___x_3008_; 
if (v_isShared_3006_ == 0)
{
v___x_3008_ = v___x_3005_;
goto v_reusejp_3007_;
}
else
{
lean_object* v_reuseFailAlloc_3009_; 
v_reuseFailAlloc_3009_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3009_, 0, v_a_3003_);
v___x_3008_ = v_reuseFailAlloc_3009_;
goto v_reusejp_3007_;
}
v_reusejp_3007_:
{
return v___x_3008_;
}
}
}
}
}
v___jp_3020_:
{
lean_object* v___x_3055_; lean_object* v___x_3056_; lean_object* v___x_3057_; size_t v_sz_3058_; size_t v___x_3059_; lean_object* v___x_3060_; 
lean_inc_ref(v___y_3053_);
v___x_3055_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_3055_, 0, v___y_3054_);
lean_ctor_set(v___x_3055_, 1, v_nextMacroScope_3041_);
lean_ctor_set(v___x_3055_, 2, v_ngen_3042_);
lean_ctor_set(v___x_3055_, 3, v_auxDeclNGen_3043_);
lean_ctor_set(v___x_3055_, 4, v_traceState_3044_);
lean_ctor_set(v___x_3055_, 5, v___y_3053_);
lean_ctor_set(v___x_3055_, 6, v_recordedDeps_3045_);
lean_ctor_set(v___x_3055_, 7, v_messages_3046_);
lean_ctor_set(v___x_3055_, 8, v_infoState_3047_);
lean_ctor_set(v___x_3055_, 9, v_snapshotTasks_3048_);
v___x_3056_ = lean_st_ref_put(v___y_3031_, v___x_3055_);
v___x_3057_ = lean_box(0);
v_sz_3058_ = lean_array_size(v___y_3039_);
v___x_3059_ = ((size_t)0ULL);
v___x_3060_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__12(v___y_3039_, v_sz_3058_, v___x_3059_, v___x_3057_, v___y_3037_, v___y_3031_);
lean_dec_ref(v___y_3039_);
if (lean_obj_tag(v___x_3060_) == 0)
{
lean_dec_ref_known(v___x_3060_, 1);
lean_dec_ref(v___y_3037_);
lean_dec(v___y_3031_);
v___y_2861_ = v___y_3021_;
v___y_2862_ = v___y_3022_;
v___y_2863_ = v___y_3023_;
v___y_2864_ = v___y_3024_;
v___y_2865_ = v___y_3025_;
v___y_2866_ = v___y_3027_;
v___y_2867_ = v___y_3026_;
v___y_2868_ = v___y_3030_;
v___y_2869_ = v___y_3029_;
v___y_2870_ = v___y_3028_;
v___y_2871_ = v___y_3032_;
v___y_2872_ = v___y_3033_;
v___y_2873_ = v___y_3034_;
v___y_2874_ = v___y_3040_;
v___y_2875_ = v___y_3035_;
v___y_2876_ = v___y_3036_;
v___y_2877_ = v___y_3049_;
v___y_2878_ = v___y_3051_;
v___y_2879_ = v___y_3050_;
v___y_2880_ = v___y_3052_;
v___y_2881_ = v___y_3053_;
v___y_2882_ = v___y_3038_;
goto v___jp_2860_;
}
else
{
lean_object* v_a_3061_; uint8_t v___x_3062_; 
v_a_3061_ = lean_ctor_get(v___x_3060_, 0);
lean_inc(v_a_3061_);
lean_dec_ref_known(v___x_3060_, 1);
v___x_3062_ = l_Lean_Exception_isInterrupt(v_a_3061_);
if (v___x_3062_ == 0)
{
lean_object* v___x_3063_; lean_object* v___x_3064_; 
v___x_3063_ = l_Lean_Exception_toMessageData(v_a_3061_);
lean_dec(v_a_3061_);
v___x_3064_ = l_Lean_logError___at___00main_spec__13(v___x_3063_, v___y_3037_, v___y_3031_);
lean_dec(v___y_3031_);
lean_dec_ref(v___y_3037_);
if (lean_obj_tag(v___x_3064_) == 0)
{
lean_dec_ref_known(v___x_3064_, 1);
v___y_2861_ = v___y_3021_;
v___y_2862_ = v___y_3022_;
v___y_2863_ = v___y_3023_;
v___y_2864_ = v___y_3024_;
v___y_2865_ = v___y_3025_;
v___y_2866_ = v___y_3027_;
v___y_2867_ = v___y_3026_;
v___y_2868_ = v___y_3030_;
v___y_2869_ = v___y_3029_;
v___y_2870_ = v___y_3028_;
v___y_2871_ = v___y_3032_;
v___y_2872_ = v___y_3033_;
v___y_2873_ = v___y_3034_;
v___y_2874_ = v___y_3040_;
v___y_2875_ = v___y_3035_;
v___y_2876_ = v___y_3036_;
v___y_2877_ = v___y_3049_;
v___y_2878_ = v___y_3051_;
v___y_2879_ = v___y_3050_;
v___y_2880_ = v___y_3052_;
v___y_2881_ = v___y_3053_;
v___y_2882_ = v___y_3038_;
goto v___jp_2860_;
}
else
{
lean_object* v___x_3065_; lean_object* v___x_3066_; 
lean_dec_ref_known(v___x_3064_, 1);
lean_dec(v___y_3050_);
lean_dec_ref(v___y_3034_);
lean_dec(v___y_3032_);
lean_dec(v___y_3030_);
lean_dec(v___y_3029_);
lean_dec_ref(v___y_3027_);
lean_dec(v___y_3025_);
lean_dec(v___y_3024_);
lean_dec(v___y_3021_);
lean_dec_ref(v___x_2859_);
lean_del_object(v___x_2852_);
lean_dec(v_fst_2849_);
lean_dec(v_name_2837_);
lean_dec(v_head_2821_);
lean_del_object(v___x_2819_);
lean_dec(v_head_2817_);
v___x_3065_ = lean_obj_once(&l_main___closed__17, &l_main___closed__17_once, _init_l_main___closed__17);
v___x_3066_ = l_panic___at___00main_spec__5(v___x_3065_);
return v___x_3066_;
}
}
else
{
lean_dec(v_a_3061_);
lean_dec_ref(v___y_3037_);
lean_dec(v___y_3031_);
v___y_2861_ = v___y_3021_;
v___y_2862_ = v___y_3022_;
v___y_2863_ = v___y_3023_;
v___y_2864_ = v___y_3024_;
v___y_2865_ = v___y_3025_;
v___y_2866_ = v___y_3027_;
v___y_2867_ = v___y_3026_;
v___y_2868_ = v___y_3030_;
v___y_2869_ = v___y_3029_;
v___y_2870_ = v___y_3028_;
v___y_2871_ = v___y_3032_;
v___y_2872_ = v___y_3033_;
v___y_2873_ = v___y_3034_;
v___y_2874_ = v___y_3040_;
v___y_2875_ = v___y_3035_;
v___y_2876_ = v___y_3036_;
v___y_2877_ = v___y_3049_;
v___y_2878_ = v___y_3051_;
v___y_2879_ = v___y_3050_;
v___y_2880_ = v___y_3052_;
v___y_2881_ = v___y_3053_;
v___y_2882_ = v___y_3038_;
goto v___jp_2860_;
}
}
}
v___jp_3067_:
{
lean_object* v___x_3109_; lean_object* v___x_3110_; lean_object* v___x_3111_; lean_object* v___x_3112_; lean_object* v___x_3113_; lean_object* v_env_3114_; lean_object* v_nextMacroScope_3115_; lean_object* v_ngen_3116_; lean_object* v_auxDeclNGen_3117_; lean_object* v_traceState_3118_; lean_object* v_recordedDeps_3119_; lean_object* v_messages_3120_; lean_object* v_infoState_3121_; lean_object* v_snapshotTasks_3122_; lean_object* v___x_3123_; uint8_t v___x_3124_; 
v___x_3109_ = l_Lean_maxRecDepth;
v___x_3110_ = l_Lean_Option_get___at___00main_spec__8(v___x_2859_, v___x_3109_);
lean_inc_ref(v___x_2859_);
v___x_3111_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_3111_, 0, v_fileName_3093_);
lean_ctor_set(v___x_3111_, 1, v_fileMap_3094_);
lean_ctor_set(v___x_3111_, 2, v___x_2859_);
lean_ctor_set(v___x_3111_, 3, v___x_3110_);
lean_ctor_set(v___x_3111_, 4, v_currNamespace_3095_);
lean_ctor_set(v___x_3111_, 5, v_openDecls_3096_);
lean_ctor_set(v___x_3111_, 6, v_initHeartbeats_3097_);
lean_ctor_set(v___x_3111_, 7, v_maxHeartbeats_3098_);
lean_ctor_set(v___x_3111_, 8, v_quotContext_3099_);
lean_ctor_set(v___x_3111_, 9, v_currMacroScope_3100_);
lean_ctor_set(v___x_3111_, 10, v_cancelTk_x3f_3101_);
lean_ctor_set(v___x_3111_, 11, v_inheritedTraceOptions_3102_);
v___x_3112_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_3112_, 0, v___x_3111_);
lean_ctor_set(v___x_3112_, 1, v_currRecDepth_3103_);
lean_ctor_set(v___x_3112_, 2, v_ref_3104_);
lean_ctor_set_uint16(v___x_3112_, sizeof(void*)*3, v___y_3086_);
lean_ctor_set_uint8(v___x_3112_, sizeof(void*)*3 + 2, v_suppressElabErrors_3105_);
lean_ctor_set_uint8(v___x_3112_, sizeof(void*)*3 + 3, v_checkDeprecated_3106_);
lean_ctor_set_uint8(v___x_3112_, sizeof(void*)*3 + 4, v_isRecordingDeps_3107_);
v___x_3113_ = lean_st_ref_take(v___y_3108_);
v_env_3114_ = lean_ctor_get(v___x_3113_, 0);
lean_inc_ref(v_env_3114_);
v_nextMacroScope_3115_ = lean_ctor_get(v___x_3113_, 1);
lean_inc(v_nextMacroScope_3115_);
v_ngen_3116_ = lean_ctor_get(v___x_3113_, 2);
lean_inc_ref(v_ngen_3116_);
v_auxDeclNGen_3117_ = lean_ctor_get(v___x_3113_, 3);
lean_inc_ref(v_auxDeclNGen_3117_);
v_traceState_3118_ = lean_ctor_get(v___x_3113_, 4);
lean_inc_ref(v_traceState_3118_);
v_recordedDeps_3119_ = lean_ctor_get(v___x_3113_, 6);
lean_inc_ref(v_recordedDeps_3119_);
v_messages_3120_ = lean_ctor_get(v___x_3113_, 7);
lean_inc_ref(v_messages_3120_);
v_infoState_3121_ = lean_ctor_get(v___x_3113_, 8);
lean_inc_ref(v_infoState_3121_);
v_snapshotTasks_3122_ = lean_ctor_get(v___x_3113_, 9);
lean_inc_ref(v_snapshotTasks_3122_);
lean_dec(v___x_3113_);
v___x_3123_ = lean_array_get_size(v___y_3085_);
v___x_3124_ = lean_nat_dec_lt(v___x_2858_, v___x_3123_);
if (v___x_3124_ == 0)
{
lean_object* v___x_3125_; 
lean_inc_ref(v___y_3083_);
v___x_3125_ = l_Lean_SimplePersistentEnvExtension_setState___redArg(v___y_3083_, v_env_3114_, v___x_2833_);
v___y_3021_ = v___y_3068_;
v___y_3022_ = v___y_3069_;
v___y_3023_ = v___y_3070_;
v___y_3024_ = v___y_3071_;
v___y_3025_ = v___y_3072_;
v___y_3026_ = v___y_3074_;
v___y_3027_ = v___y_3073_;
v___y_3028_ = v___y_3077_;
v___y_3029_ = v___y_3076_;
v___y_3030_ = v___y_3075_;
v___y_3031_ = v___y_3108_;
v___y_3032_ = v___y_3078_;
v___y_3033_ = v___y_3079_;
v___y_3034_ = v___y_3080_;
v___y_3035_ = v___y_3081_;
v___y_3036_ = v___y_3082_;
v___y_3037_ = v___x_3112_;
v___y_3038_ = v___y_3084_;
v___y_3039_ = v___y_3085_;
v___y_3040_ = v___y_3087_;
v_nextMacroScope_3041_ = v_nextMacroScope_3115_;
v_ngen_3042_ = v_ngen_3116_;
v_auxDeclNGen_3043_ = v_auxDeclNGen_3117_;
v_traceState_3044_ = v_traceState_3118_;
v_recordedDeps_3045_ = v_recordedDeps_3119_;
v_messages_3046_ = v_messages_3120_;
v_infoState_3047_ = v_infoState_3121_;
v_snapshotTasks_3048_ = v_snapshotTasks_3122_;
v___y_3049_ = v___y_3088_;
v___y_3050_ = v___y_3089_;
v___y_3051_ = v___y_3090_;
v___y_3052_ = v___y_3091_;
v___y_3053_ = v___y_3092_;
v___y_3054_ = v___x_3125_;
goto v___jp_3020_;
}
else
{
size_t v___x_3126_; size_t v___x_3127_; lean_object* v___x_3128_; lean_object* v___x_3129_; 
v___x_3126_ = ((size_t)0ULL);
v___x_3127_ = lean_usize_of_nat(v___x_3123_);
v___x_3128_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__14(v___y_3085_, v___x_3126_, v___x_3127_, v___x_2833_);
lean_inc_ref(v___y_3083_);
v___x_3129_ = l_Lean_SimplePersistentEnvExtension_setState___redArg(v___y_3083_, v_env_3114_, v___x_3128_);
v___y_3021_ = v___y_3068_;
v___y_3022_ = v___y_3069_;
v___y_3023_ = v___y_3070_;
v___y_3024_ = v___y_3071_;
v___y_3025_ = v___y_3072_;
v___y_3026_ = v___y_3074_;
v___y_3027_ = v___y_3073_;
v___y_3028_ = v___y_3077_;
v___y_3029_ = v___y_3076_;
v___y_3030_ = v___y_3075_;
v___y_3031_ = v___y_3108_;
v___y_3032_ = v___y_3078_;
v___y_3033_ = v___y_3079_;
v___y_3034_ = v___y_3080_;
v___y_3035_ = v___y_3081_;
v___y_3036_ = v___y_3082_;
v___y_3037_ = v___x_3112_;
v___y_3038_ = v___y_3084_;
v___y_3039_ = v___y_3085_;
v___y_3040_ = v___y_3087_;
v_nextMacroScope_3041_ = v_nextMacroScope_3115_;
v_ngen_3042_ = v_ngen_3116_;
v_auxDeclNGen_3043_ = v_auxDeclNGen_3117_;
v_traceState_3044_ = v_traceState_3118_;
v_recordedDeps_3045_ = v_recordedDeps_3119_;
v_messages_3046_ = v_messages_3120_;
v_infoState_3047_ = v_infoState_3121_;
v_snapshotTasks_3048_ = v_snapshotTasks_3122_;
v___y_3049_ = v___y_3088_;
v___y_3050_ = v___y_3089_;
v___y_3051_ = v___y_3090_;
v___y_3052_ = v___y_3091_;
v___y_3053_ = v___y_3092_;
v___y_3054_ = v___x_3129_;
goto v___jp_3020_;
}
}
v___jp_3130_:
{
lean_object* v___x_3158_; lean_object* v_env_3159_; lean_object* v_nextMacroScope_3160_; lean_object* v_ngen_3161_; lean_object* v_auxDeclNGen_3162_; lean_object* v_traceState_3163_; lean_object* v_recordedDeps_3164_; lean_object* v_messages_3165_; lean_object* v_infoState_3166_; lean_object* v_snapshotTasks_3167_; lean_object* v___x_3169_; uint8_t v_isShared_3170_; uint8_t v_isSharedCheck_3192_; 
v___x_3158_ = lean_st_ref_take(v___y_3155_);
v_env_3159_ = lean_ctor_get(v___x_3158_, 0);
v_nextMacroScope_3160_ = lean_ctor_get(v___x_3158_, 1);
v_ngen_3161_ = lean_ctor_get(v___x_3158_, 2);
v_auxDeclNGen_3162_ = lean_ctor_get(v___x_3158_, 3);
v_traceState_3163_ = lean_ctor_get(v___x_3158_, 4);
v_recordedDeps_3164_ = lean_ctor_get(v___x_3158_, 6);
v_messages_3165_ = lean_ctor_get(v___x_3158_, 7);
v_infoState_3166_ = lean_ctor_get(v___x_3158_, 8);
v_snapshotTasks_3167_ = lean_ctor_get(v___x_3158_, 9);
v_isSharedCheck_3192_ = !lean_is_exclusive(v___x_3158_);
if (v_isSharedCheck_3192_ == 0)
{
lean_object* v_unused_3193_; 
v_unused_3193_ = lean_ctor_get(v___x_3158_, 5);
lean_dec(v_unused_3193_);
v___x_3169_ = v___x_3158_;
v_isShared_3170_ = v_isSharedCheck_3192_;
goto v_resetjp_3168_;
}
else
{
lean_inc(v_snapshotTasks_3167_);
lean_inc(v_infoState_3166_);
lean_inc(v_messages_3165_);
lean_inc(v_recordedDeps_3164_);
lean_inc(v_traceState_3163_);
lean_inc(v_auxDeclNGen_3162_);
lean_inc(v_ngen_3161_);
lean_inc(v_nextMacroScope_3160_);
lean_inc(v_env_3159_);
lean_dec(v___x_3158_);
v___x_3169_ = lean_box(0);
v_isShared_3170_ = v_isSharedCheck_3192_;
goto v_resetjp_3168_;
}
v_resetjp_3168_:
{
lean_object* v___x_3171_; lean_object* v___x_3173_; 
v___x_3171_ = l_Lean_Kernel_enableDiag(v_env_3159_, v___y_3152_);
lean_inc_ref(v___y_3157_);
if (v_isShared_3170_ == 0)
{
lean_ctor_set(v___x_3169_, 5, v___y_3157_);
lean_ctor_set(v___x_3169_, 0, v___x_3171_);
v___x_3173_ = v___x_3169_;
goto v_reusejp_3172_;
}
else
{
lean_object* v_reuseFailAlloc_3191_; 
v_reuseFailAlloc_3191_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3191_, 0, v___x_3171_);
lean_ctor_set(v_reuseFailAlloc_3191_, 1, v_nextMacroScope_3160_);
lean_ctor_set(v_reuseFailAlloc_3191_, 2, v_ngen_3161_);
lean_ctor_set(v_reuseFailAlloc_3191_, 3, v_auxDeclNGen_3162_);
lean_ctor_set(v_reuseFailAlloc_3191_, 4, v_traceState_3163_);
lean_ctor_set(v_reuseFailAlloc_3191_, 5, v___y_3157_);
lean_ctor_set(v_reuseFailAlloc_3191_, 6, v_recordedDeps_3164_);
lean_ctor_set(v_reuseFailAlloc_3191_, 7, v_messages_3165_);
lean_ctor_set(v_reuseFailAlloc_3191_, 8, v_infoState_3166_);
lean_ctor_set(v_reuseFailAlloc_3191_, 9, v_snapshotTasks_3167_);
v___x_3173_ = v_reuseFailAlloc_3191_;
goto v_reusejp_3172_;
}
v_reusejp_3172_:
{
lean_object* v___x_3174_; lean_object* v_toCold_3175_; lean_object* v_currRecDepth_3176_; lean_object* v_ref_3177_; uint8_t v_suppressElabErrors_3178_; uint8_t v_checkDeprecated_3179_; uint8_t v_isRecordingDeps_3180_; lean_object* v_fileName_3181_; lean_object* v_fileMap_3182_; lean_object* v_currNamespace_3183_; lean_object* v_openDecls_3184_; lean_object* v_initHeartbeats_3185_; lean_object* v_maxHeartbeats_3186_; lean_object* v_quotContext_3187_; lean_object* v_currMacroScope_3188_; lean_object* v_cancelTk_x3f_3189_; lean_object* v_inheritedTraceOptions_3190_; 
v___x_3174_ = lean_st_ref_put(v___y_3155_, v___x_3173_);
v_toCold_3175_ = lean_ctor_get(v___y_3149_, 0);
lean_inc_ref(v_toCold_3175_);
v_currRecDepth_3176_ = lean_ctor_get(v___y_3149_, 1);
lean_inc(v_currRecDepth_3176_);
v_ref_3177_ = lean_ctor_get(v___y_3149_, 2);
lean_inc(v_ref_3177_);
v_suppressElabErrors_3178_ = lean_ctor_get_uint8(v___y_3149_, sizeof(void*)*3 + 2);
v_checkDeprecated_3179_ = lean_ctor_get_uint8(v___y_3149_, sizeof(void*)*3 + 3);
v_isRecordingDeps_3180_ = lean_ctor_get_uint8(v___y_3149_, sizeof(void*)*3 + 4);
lean_dec_ref(v___y_3149_);
v_fileName_3181_ = lean_ctor_get(v_toCold_3175_, 0);
lean_inc_ref(v_fileName_3181_);
v_fileMap_3182_ = lean_ctor_get(v_toCold_3175_, 1);
lean_inc_ref(v_fileMap_3182_);
v_currNamespace_3183_ = lean_ctor_get(v_toCold_3175_, 4);
lean_inc(v_currNamespace_3183_);
v_openDecls_3184_ = lean_ctor_get(v_toCold_3175_, 5);
lean_inc(v_openDecls_3184_);
v_initHeartbeats_3185_ = lean_ctor_get(v_toCold_3175_, 6);
lean_inc(v_initHeartbeats_3185_);
v_maxHeartbeats_3186_ = lean_ctor_get(v_toCold_3175_, 7);
lean_inc(v_maxHeartbeats_3186_);
v_quotContext_3187_ = lean_ctor_get(v_toCold_3175_, 8);
lean_inc(v_quotContext_3187_);
v_currMacroScope_3188_ = lean_ctor_get(v_toCold_3175_, 9);
lean_inc(v_currMacroScope_3188_);
v_cancelTk_x3f_3189_ = lean_ctor_get(v_toCold_3175_, 10);
lean_inc(v_cancelTk_x3f_3189_);
v_inheritedTraceOptions_3190_ = lean_ctor_get(v_toCold_3175_, 11);
lean_inc_ref(v_inheritedTraceOptions_3190_);
lean_dec_ref(v_toCold_3175_);
lean_inc(v___y_3155_);
v___y_3068_ = v___y_3131_;
v___y_3069_ = v___y_3132_;
v___y_3070_ = v___y_3133_;
v___y_3071_ = v___y_3134_;
v___y_3072_ = v___y_3135_;
v___y_3073_ = v___y_3137_;
v___y_3074_ = v___y_3136_;
v___y_3075_ = v___y_3140_;
v___y_3076_ = v___y_3139_;
v___y_3077_ = v___y_3138_;
v___y_3078_ = v___y_3141_;
v___y_3079_ = v___y_3142_;
v___y_3080_ = v___y_3143_;
v___y_3081_ = v___y_3144_;
v___y_3082_ = v___y_3145_;
v___y_3083_ = v___y_3146_;
v___y_3084_ = v___y_3147_;
v___y_3085_ = v___y_3148_;
v___y_3086_ = v___y_3150_;
v___y_3087_ = v___y_3151_;
v___y_3088_ = v___y_3153_;
v___y_3089_ = v___y_3155_;
v___y_3090_ = v___y_3154_;
v___y_3091_ = v___y_3156_;
v___y_3092_ = v___y_3157_;
v_fileName_3093_ = v_fileName_3181_;
v_fileMap_3094_ = v_fileMap_3182_;
v_currNamespace_3095_ = v_currNamespace_3183_;
v_openDecls_3096_ = v_openDecls_3184_;
v_initHeartbeats_3097_ = v_initHeartbeats_3185_;
v_maxHeartbeats_3098_ = v_maxHeartbeats_3186_;
v_quotContext_3099_ = v_quotContext_3187_;
v_currMacroScope_3100_ = v_currMacroScope_3188_;
v_cancelTk_x3f_3101_ = v_cancelTk_x3f_3189_;
v_inheritedTraceOptions_3102_ = v_inheritedTraceOptions_3190_;
v_currRecDepth_3103_ = v_currRecDepth_3176_;
v_ref_3104_ = v_ref_3177_;
v_suppressElabErrors_3105_ = v_suppressElabErrors_3178_;
v_checkDeprecated_3106_ = v_checkDeprecated_3179_;
v_isRecordingDeps_3107_ = v_isRecordingDeps_3180_;
v___y_3108_ = v___y_3155_;
goto v___jp_3067_;
}
}
}
}
}
else
{
lean_object* v_a_3481_; lean_object* v___x_3483_; uint8_t v_isShared_3484_; uint8_t v_isSharedCheck_3488_; 
lean_dec_ref(v___f_2841_);
lean_dec(v_importArts_2839_);
lean_dec(v_name_2837_);
lean_dec(v_head_2821_);
lean_del_object(v___x_2819_);
lean_dec(v_head_2817_);
lean_del_object(v___x_2815_);
v_a_3481_ = lean_ctor_get(v___x_2847_, 0);
v_isSharedCheck_3488_ = !lean_is_exclusive(v___x_2847_);
if (v_isSharedCheck_3488_ == 0)
{
v___x_3483_ = v___x_2847_;
v_isShared_3484_ = v_isSharedCheck_3488_;
goto v_resetjp_3482_;
}
else
{
lean_inc(v_a_3481_);
lean_dec(v___x_2847_);
v___x_3483_ = lean_box(0);
v_isShared_3484_ = v_isSharedCheck_3488_;
goto v_resetjp_3482_;
}
v_resetjp_3482_:
{
lean_object* v___x_3486_; 
if (v_isShared_3484_ == 0)
{
v___x_3486_ = v___x_3483_;
goto v_reusejp_3485_;
}
else
{
lean_object* v_reuseFailAlloc_3487_; 
v_reuseFailAlloc_3487_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3487_, 0, v_a_3481_);
v___x_3486_ = v_reuseFailAlloc_3487_;
goto v_reusejp_3485_;
}
v_reusejp_3485_:
{
return v___x_3486_;
}
}
}
}
}
else
{
lean_object* v_a_3490_; lean_object* v___x_3492_; uint8_t v_isShared_3493_; uint8_t v_isSharedCheck_3497_; 
lean_del_object(v___x_2824_);
lean_dec(v_tail_2822_);
lean_dec(v_head_2821_);
lean_del_object(v___x_2819_);
lean_dec(v_head_2817_);
lean_del_object(v___x_2815_);
v_a_3490_ = lean_ctor_get(v___x_2835_, 0);
v_isSharedCheck_3497_ = !lean_is_exclusive(v___x_2835_);
if (v_isSharedCheck_3497_ == 0)
{
v___x_3492_ = v___x_2835_;
v_isShared_3493_ = v_isSharedCheck_3497_;
goto v_resetjp_3491_;
}
else
{
lean_inc(v_a_3490_);
lean_dec(v___x_2835_);
v___x_3492_ = lean_box(0);
v_isShared_3493_ = v_isSharedCheck_3497_;
goto v_resetjp_3491_;
}
v_resetjp_3491_:
{
lean_object* v___x_3495_; 
if (v_isShared_3493_ == 0)
{
v___x_3495_ = v___x_3492_;
goto v_reusejp_3494_;
}
else
{
lean_object* v_reuseFailAlloc_3496_; 
v_reuseFailAlloc_3496_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3496_, 0, v_a_3490_);
v___x_3495_ = v_reuseFailAlloc_3496_;
goto v_reusejp_3494_;
}
v_reusejp_3494_:
{
return v___x_3495_;
}
}
}
}
}
}
}
}
}
v___jp_2788_:
{
lean_object* v___x_2789_; lean_object* v___x_2790_; 
v___x_2789_ = ((lean_object*)(l_main___closed__0));
v___x_2790_ = l_IO_println___at___00Lean_Environment_displayStats_spec__1(v___x_2789_);
if (lean_obj_tag(v___x_2790_) == 0)
{
lean_object* v___x_2792_; uint8_t v_isShared_2793_; uint8_t v_isSharedCheck_2798_; 
v_isSharedCheck_2798_ = !lean_is_exclusive(v___x_2790_);
if (v_isSharedCheck_2798_ == 0)
{
lean_object* v_unused_2799_; 
v_unused_2799_ = lean_ctor_get(v___x_2790_, 0);
lean_dec(v_unused_2799_);
v___x_2792_ = v___x_2790_;
v_isShared_2793_ = v_isSharedCheck_2798_;
goto v_resetjp_2791_;
}
else
{
lean_dec(v___x_2790_);
v___x_2792_ = lean_box(0);
v_isShared_2793_ = v_isSharedCheck_2798_;
goto v_resetjp_2791_;
}
v_resetjp_2791_:
{
lean_object* v___x_2794_; lean_object* v___x_2796_; 
v___x_2794_ = l_main___boxed__const__1;
if (v_isShared_2793_ == 0)
{
lean_ctor_set(v___x_2792_, 0, v___x_2794_);
v___x_2796_ = v___x_2792_;
goto v_reusejp_2795_;
}
else
{
lean_object* v_reuseFailAlloc_2797_; 
v_reuseFailAlloc_2797_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2797_, 0, v___x_2794_);
v___x_2796_ = v_reuseFailAlloc_2797_;
goto v_reusejp_2795_;
}
v_reusejp_2795_:
{
return v___x_2796_;
}
}
}
else
{
lean_object* v_a_2800_; lean_object* v___x_2802_; uint8_t v_isShared_2803_; uint8_t v_isSharedCheck_2807_; 
v_a_2800_ = lean_ctor_get(v___x_2790_, 0);
v_isSharedCheck_2807_ = !lean_is_exclusive(v___x_2790_);
if (v_isSharedCheck_2807_ == 0)
{
v___x_2802_ = v___x_2790_;
v_isShared_2803_ = v_isSharedCheck_2807_;
goto v_resetjp_2801_;
}
else
{
lean_inc(v_a_2800_);
lean_dec(v___x_2790_);
v___x_2802_ = lean_box(0);
v_isShared_2803_ = v_isSharedCheck_2807_;
goto v_resetjp_2801_;
}
v_resetjp_2801_:
{
lean_object* v___x_2805_; 
if (v_isShared_2803_ == 0)
{
v___x_2805_ = v___x_2802_;
goto v_reusejp_2804_;
}
else
{
lean_object* v_reuseFailAlloc_2806_; 
v_reuseFailAlloc_2806_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2806_, 0, v_a_2800_);
v___x_2805_ = v_reuseFailAlloc_2806_;
goto v_reusejp_2804_;
}
v_reusejp_2804_:
{
return v___x_2805_;
}
}
}
}
v___jp_2808_:
{
lean_object* v___x_2809_; lean_object* v___x_2810_; 
v___x_2809_ = l_main___boxed__const__2;
v___x_2810_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2810_, 0, v___x_2809_);
return v___x_2810_;
}
}
}
LEAN_EXPORT lean_object* l_main___boxed(lean_object* v_args_3503_, lean_object* v_a_3504_){
_start:
{
lean_object* v_res_3505_; 
v_res_3505_ = _lean_main(v_args_3503_);
return v_res_3505_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__1(lean_object* v_as_3506_, lean_object* v_as_x27_3507_, lean_object* v_b_3508_, lean_object* v_a_3509_){
_start:
{
lean_object* v___x_3511_; 
v___x_3511_ = l_List_forIn_x27_loop___at___00main_spec__1___redArg(v_as_x27_3507_, v_b_3508_);
return v___x_3511_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__1___boxed(lean_object* v_as_3512_, lean_object* v_as_x27_3513_, lean_object* v_b_3514_, lean_object* v_a_3515_, lean_object* v___y_3516_){
_start:
{
lean_object* v_res_3517_; 
v_res_3517_ = l_List_forIn_x27_loop___at___00main_spec__1(v_as_3512_, v_as_x27_3513_, v_b_3514_, v_a_3515_);
lean_dec(v_as_x27_3513_);
lean_dec(v_as_3512_);
return v_res_3517_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__15(lean_object* v___y_3518_, lean_object* v___y_3519_){
_start:
{
lean_object* v___x_3521_; 
v___x_3521_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__15___redArg(v___y_3519_);
return v___x_3521_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__15___boxed(lean_object* v___y_3522_, lean_object* v___y_3523_, lean_object* v___y_3524_){
_start:
{
lean_object* v_res_3525_; 
v_res_3525_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__15(v___y_3522_, v___y_3523_);
lean_dec(v___y_3523_);
lean_dec_ref(v___y_3522_);
return v_res_3525_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__16(lean_object* v_00_u03b2_3526_, lean_object* v_m_3527_, lean_object* v_a_3528_, lean_object* v_fallback_3529_){
_start:
{
lean_object* v___x_3530_; 
v___x_3530_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__16___redArg(v_m_3527_, v_a_3528_, v_fallback_3529_);
return v___x_3530_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__16___boxed(lean_object* v_00_u03b2_3531_, lean_object* v_m_3532_, lean_object* v_a_3533_, lean_object* v_fallback_3534_){
_start:
{
lean_object* v_res_3535_; 
v_res_3535_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__16(v_00_u03b2_3531_, v_m_3532_, v_a_3533_, v_fallback_3534_);
lean_dec(v_fallback_3534_);
lean_dec_ref(v_a_3533_);
lean_dec_ref(v_m_3532_);
return v_res_3535_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__17(lean_object* v_00_u03b2_3536_, lean_object* v_m_3537_, lean_object* v_a_3538_, lean_object* v_b_3539_){
_start:
{
lean_object* v___x_3540_; 
v___x_3540_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__17___redArg(v_m_3537_, v_a_3538_, v_b_3539_);
return v___x_3540_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__20(lean_object* v_n_3541_, lean_object* v_as_3542_, lean_object* v_lo_3543_, lean_object* v_hi_3544_, lean_object* v_w_3545_, lean_object* v_hlo_3546_, lean_object* v_hhi_3547_){
_start:
{
lean_object* v___x_3548_; 
v___x_3548_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__20___redArg(v_n_3541_, v_as_3542_, v_lo_3543_, v_hi_3544_);
return v___x_3548_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__20___boxed(lean_object* v_n_3549_, lean_object* v_as_3550_, lean_object* v_lo_3551_, lean_object* v_hi_3552_, lean_object* v_w_3553_, lean_object* v_hlo_3554_, lean_object* v_hhi_3555_){
_start:
{
lean_object* v_res_3556_; 
v_res_3556_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__20(v_n_3549_, v_as_3550_, v_lo_3551_, v_hi_3552_, v_w_3553_, v_hlo_3554_, v_hhi_3555_);
lean_dec(v_hi_3552_);
lean_dec(v_n_3549_);
return v_res_3556_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__16_spec__20(lean_object* v_00_u03b2_3557_, lean_object* v_a_3558_, lean_object* v_fallback_3559_, lean_object* v_x_3560_){
_start:
{
lean_object* v___x_3561_; 
v___x_3561_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__16_spec__20___redArg(v_a_3558_, v_fallback_3559_, v_x_3560_);
return v___x_3561_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__16_spec__20___boxed(lean_object* v_00_u03b2_3562_, lean_object* v_a_3563_, lean_object* v_fallback_3564_, lean_object* v_x_3565_){
_start:
{
lean_object* v_res_3566_; 
v_res_3566_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__16_spec__20(v_00_u03b2_3562_, v_a_3563_, v_fallback_3564_, v_x_3565_);
lean_dec(v_x_3565_);
lean_dec(v_fallback_3564_);
lean_dec_ref(v_a_3563_);
return v_res_3566_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__17_spec__22(lean_object* v_00_u03b2_3567_, lean_object* v_a_3568_, lean_object* v_x_3569_){
_start:
{
uint8_t v___x_3570_; 
v___x_3570_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__17_spec__22___redArg(v_a_3568_, v_x_3569_);
return v___x_3570_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__17_spec__22___boxed(lean_object* v_00_u03b2_3571_, lean_object* v_a_3572_, lean_object* v_x_3573_){
_start:
{
uint8_t v_res_3574_; lean_object* v_r_3575_; 
v_res_3574_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__17_spec__22(v_00_u03b2_3571_, v_a_3572_, v_x_3573_);
lean_dec(v_x_3573_);
lean_dec_ref(v_a_3572_);
v_r_3575_ = lean_box(v_res_3574_);
return v_r_3575_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__17_spec__23(lean_object* v_00_u03b2_3576_, lean_object* v_data_3577_){
_start:
{
lean_object* v___x_3578_; 
v___x_3578_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__17_spec__23___redArg(v_data_3577_);
return v___x_3578_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__17_spec__24(lean_object* v_00_u03b2_3579_, lean_object* v_a_3580_, lean_object* v_b_3581_, lean_object* v_x_3582_){
_start:
{
lean_object* v___x_3583_; 
v___x_3583_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__17_spec__24___redArg(v_a_3580_, v_b_3581_, v_x_3582_);
return v___x_3583_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__20_spec__30(lean_object* v_n_3584_, lean_object* v_lo_3585_, lean_object* v_hi_3586_, lean_object* v_hhi_3587_, lean_object* v_pivot_3588_, lean_object* v_as_3589_, lean_object* v_i_3590_, lean_object* v_k_3591_, lean_object* v_ilo_3592_, lean_object* v_ik_3593_, lean_object* v_w_3594_){
_start:
{
lean_object* v___x_3595_; 
v___x_3595_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__20_spec__30___redArg(v_hi_3586_, v_pivot_3588_, v_as_3589_, v_i_3590_, v_k_3591_);
return v___x_3595_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__20_spec__30___boxed(lean_object* v_n_3596_, lean_object* v_lo_3597_, lean_object* v_hi_3598_, lean_object* v_hhi_3599_, lean_object* v_pivot_3600_, lean_object* v_as_3601_, lean_object* v_i_3602_, lean_object* v_k_3603_, lean_object* v_ilo_3604_, lean_object* v_ik_3605_, lean_object* v_w_3606_){
_start:
{
lean_object* v_res_3607_; 
v_res_3607_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__20_spec__30(v_n_3596_, v_lo_3597_, v_hi_3598_, v_hhi_3599_, v_pivot_3600_, v_as_3601_, v_i_3602_, v_k_3603_, v_ilo_3604_, v_ik_3605_, v_w_3606_);
lean_dec_ref(v_pivot_3600_);
lean_dec(v_hi_3598_);
lean_dec(v_lo_3597_);
lean_dec(v_n_3596_);
return v_res_3607_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__11_spec__26_spec__39(lean_object* v_as_3608_, size_t v_sz_3609_, size_t v_i_3610_, lean_object* v_b_3611_, lean_object* v___y_3612_, lean_object* v___y_3613_){
_start:
{
lean_object* v___x_3615_; 
v___x_3615_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__11_spec__26_spec__39___redArg(v_as_3608_, v_sz_3609_, v_i_3610_, v_b_3611_, v___y_3612_);
return v___x_3615_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__11_spec__26_spec__39___boxed(lean_object* v_as_3616_, lean_object* v_sz_3617_, lean_object* v_i_3618_, lean_object* v_b_3619_, lean_object* v___y_3620_, lean_object* v___y_3621_, lean_object* v___y_3622_){
_start:
{
size_t v_sz_boxed_3623_; size_t v_i_boxed_3624_; lean_object* v_res_3625_; 
v_sz_boxed_3623_ = lean_unbox_usize(v_sz_3617_);
lean_dec(v_sz_3617_);
v_i_boxed_3624_ = lean_unbox_usize(v_i_3618_);
lean_dec(v_i_3618_);
v_res_3625_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00main_spec__11_spec__26_spec__39(v_as_3616_, v_sz_boxed_3623_, v_i_boxed_3624_, v_b_3619_, v___y_3620_, v___y_3621_);
lean_dec(v___y_3621_);
lean_dec_ref(v___y_3620_);
lean_dec_ref(v_as_3616_);
return v_res_3625_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__17_spec__23_spec__34(lean_object* v_00_u03b2_3626_, lean_object* v_i_3627_, lean_object* v_source_3628_, lean_object* v_target_3629_){
_start:
{
lean_object* v___x_3630_; 
v___x_3630_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__17_spec__23_spec__34___redArg(v_i_3627_, v_source_3628_, v_target_3629_);
return v___x_3630_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18_spec__27_spec__41(uint8_t v___x_3631_, lean_object* v_as_3632_, size_t v_sz_3633_, size_t v_i_3634_, lean_object* v_b_3635_, lean_object* v___y_3636_, lean_object* v___y_3637_){
_start:
{
lean_object* v___x_3639_; 
v___x_3639_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18_spec__27_spec__41___redArg(v___x_3631_, v_as_3632_, v_sz_3633_, v_i_3634_, v_b_3635_, v___y_3636_);
return v___x_3639_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18_spec__27_spec__41___boxed(lean_object* v___x_3640_, lean_object* v_as_3641_, lean_object* v_sz_3642_, lean_object* v_i_3643_, lean_object* v_b_3644_, lean_object* v___y_3645_, lean_object* v___y_3646_, lean_object* v___y_3647_){
_start:
{
uint8_t v___x_40364__boxed_3648_; size_t v_sz_boxed_3649_; size_t v_i_boxed_3650_; lean_object* v_res_3651_; 
v___x_40364__boxed_3648_ = lean_unbox(v___x_3640_);
v_sz_boxed_3649_ = lean_unbox_usize(v_sz_3642_);
lean_dec(v_sz_3642_);
v_i_boxed_3650_ = lean_unbox_usize(v_i_3643_);
lean_dec(v_i_3643_);
v_res_3651_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18_spec__27_spec__41(v___x_40364__boxed_3648_, v_as_3641_, v_sz_boxed_3649_, v_i_boxed_3650_, v_b_3644_, v___y_3645_, v___y_3646_);
lean_dec(v___y_3646_);
lean_dec_ref(v___y_3645_);
lean_dec_ref(v_as_3641_);
return v_res_3651_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__11_spec__25_spec__37_spec__50(lean_object* v_as_3652_, size_t v_sz_3653_, size_t v_i_3654_, lean_object* v_b_3655_, lean_object* v___y_3656_, lean_object* v___y_3657_){
_start:
{
lean_object* v___x_3659_; 
v___x_3659_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__11_spec__25_spec__37_spec__50___redArg(v_as_3652_, v_sz_3653_, v_i_3654_, v_b_3655_, v___y_3656_);
return v___x_3659_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__11_spec__25_spec__37_spec__50___boxed(lean_object* v_as_3660_, lean_object* v_sz_3661_, lean_object* v_i_3662_, lean_object* v_b_3663_, lean_object* v___y_3664_, lean_object* v___y_3665_, lean_object* v___y_3666_){
_start:
{
size_t v_sz_boxed_3667_; size_t v_i_boxed_3668_; lean_object* v_res_3669_; 
v_sz_boxed_3667_ = lean_unbox_usize(v_sz_3661_);
lean_dec(v_sz_3661_);
v_i_boxed_3668_ = lean_unbox_usize(v_i_3662_);
lean_dec(v_i_3662_);
v_res_3669_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00main_spec__11_spec__25_spec__37_spec__50(v_as_3660_, v_sz_boxed_3667_, v_i_boxed_3668_, v_b_3663_, v___y_3664_, v___y_3665_);
lean_dec(v___y_3665_);
lean_dec_ref(v___y_3664_);
lean_dec_ref(v_as_3660_);
return v_res_3669_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__17_spec__23_spec__34_spec__43(lean_object* v_00_u03b2_3670_, lean_object* v_x_3671_, lean_object* v_x_3672_){
_start:
{
lean_object* v___x_3673_; 
v___x_3673_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__17_spec__23_spec__34_spec__43___redArg(v_x_3671_, v_x_3672_);
return v___x_3673_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18_spec__26_spec__39_spec__48(uint8_t v___x_3674_, lean_object* v_as_3675_, size_t v_sz_3676_, size_t v_i_3677_, lean_object* v_b_3678_, lean_object* v___y_3679_, lean_object* v___y_3680_){
_start:
{
lean_object* v___x_3682_; 
v___x_3682_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18_spec__26_spec__39_spec__48___redArg(v___x_3674_, v_as_3675_, v_sz_3676_, v_i_3677_, v_b_3678_, v___y_3679_);
return v___x_3682_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18_spec__26_spec__39_spec__48___boxed(lean_object* v___x_3683_, lean_object* v_as_3684_, lean_object* v_sz_3685_, lean_object* v_i_3686_, lean_object* v_b_3687_, lean_object* v___y_3688_, lean_object* v___y_3689_, lean_object* v___y_3690_){
_start:
{
uint8_t v___x_40395__boxed_3691_; size_t v_sz_boxed_3692_; size_t v_i_boxed_3693_; lean_object* v_res_3694_; 
v___x_40395__boxed_3691_ = lean_unbox(v___x_3683_);
v_sz_boxed_3692_ = lean_unbox_usize(v_sz_3685_);
lean_dec(v_sz_3685_);
v_i_boxed_3693_ = lean_unbox_usize(v_i_3686_);
lean_dec(v_i_3686_);
v_res_3694_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_addTraceAsMessages___at___00main_spec__9_spec__18_spec__26_spec__39_spec__48(v___x_40395__boxed_3691_, v_as_3684_, v_sz_boxed_3692_, v_i_boxed_3693_, v_b_3687_, v___y_3688_, v___y_3689_);
lean_dec(v___y_3689_);
lean_dec_ref(v___y_3688_);
lean_dec_ref(v_as_3684_);
return v_res_3694_;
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
    return ret;
  } else {
    lean_io_result_show_error(res);
    lean_dec_ref(res);
    return 1;
  }
}
#ifdef __cplusplus
}
#endif
