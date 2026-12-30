// Lean compiler output
// Module: Lean.Elab.Tactic.AutoTry
// Imports: import Init.Try import Lean.Linter.Basic import Lean.Elab.InfoTree.Util import Lean.Elab.Tactic.Try import Lean.Elab.Tactic.Meta import Lean.Elab.BuiltinTerm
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
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
extern lean_object* l_Lean_Options_empty;
lean_object* l_Lean_Core_getMaxHeartbeats(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint64_t l_Lean_Syntax_instHashableRange_hash(lean_object*);
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t l_Lean_Syntax_instBEqRange_beq(lean_object*, lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getRange_x3f(lean_object*, uint8_t);
uint8_t l_Lean_Syntax_Range_includes(lean_object*, lean_object*, uint8_t, uint8_t);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Syntax_getKind(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getTailPos_x3f(lean_object*, uint8_t);
lean_object* l_Lean_Syntax_getPos_x3f(lean_object*, uint8_t);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Elab_Tactic_saveState___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_Try_collectTryCoreSuggestions(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_SavedState_restore___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Exception_isMaxRecDepth(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_Exception_toMessageData(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Elab_SyntheticMVars_0__Lean_Elab_Term_withSynthesizeImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_Term_LocalNameIndex_empty;
struct lean_results_1 l_Lean_Elab_Term_TermElabM_run___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
uint64_t l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
lean_object* lean_mk_io_user_error(lean_object*);
extern lean_object* l_Lean_firstFrontendMacroScope;
uint16_t l_Lean_OptionFlags_ofOptions(lean_object*);
extern lean_object* l_Lean_NameSet_empty;
lean_object* lean_io_get_num_heartbeats();
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_MessageLog_append(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_toString(lean_object*);
struct lean_results_1 l_Lean_InternalExceptionId_getName(lean_object*);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_Lean_Kernel_enableDiag(lean_object*, uint8_t);
uint8_t l_Lean_Kernel_isDiagnosticsEnabled(lean_object*);
uint16_t lean_uint16_land(uint16_t, uint16_t);
uint8_t lean_uint16_dec_eq(uint16_t, uint16_t);
extern lean_object* l_Lean_maxRecDepth;
extern lean_object* l_Lean_inheritedTraceOptions;
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t l_Lean_MessageData_hasTag(lean_object*, lean_object*);
lean_object* l_Lean_FileMap_ofPosition(lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_Command_instInhabitedScope_default;
lean_object* l_List_head_x21___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Command_getRef___redArg(lean_object*);
lean_object* l_List_head_x3f___redArg(lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* lean_register_option(lean_object*, lean_object*);
lean_object* l_Lean_Elab_InfoTree_foldInfo___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
lean_object* l_Lean_Elab_InfoTree_goalsAt_x3f(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Tactic_TryThis_instInhabitedSuggestion_default;
lean_object* l_Lean_FileMap_toPosition(lean_object*, lean_object*);
lean_object* l_List_replicateTR___redArg(lean_object*, lean_object*);
lean_object* lean_string_mk(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PrettyPrinter_ppTactic___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Command_liftCoreM___redArg(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Std_Format_defWidth;
lean_object* l_Std_Format_pretty(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofSyntax(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_String_quote(lean_object*);
struct lean_results_1 l_Lean_Elab_Command_getScope___redArg(lean_object*);
lean_object* l_Lean_MessageLog_add(lean_object*, lean_object*);
lean_object* l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
uint8_t l_Lean_instBEqMessageSeverity_beq(uint8_t, uint8_t);
extern lean_object* l_Lean_warningAsError;
uint8_t l_Lean_MessageData_hasSyntheticSorry(lean_object*);
extern lean_object* l_Lean_MessageData_nil;
struct lean_results_1 l_Lean_Meta_Tactic_TryThis_addSuggestions___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_TryThis_addSuggestion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_SourceInfo_fromRef(lean_object*, uint8_t);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_mkArray0___redArg();
lean_object* l_Lean_Syntax_node1(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node2(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_runTactic(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
uint8_t l_Lean_Syntax_Range_contains(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_MessageLog_reportedPlusUnreported(lean_object*);
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
lean_object* l_Lean_withSetOptionIn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Command_addLinter(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__0_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "autoTry"};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__0_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__0_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__1_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "onEmptyProof"};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__1_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__1_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__2_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__0_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(163, 27, 117, 182, 216, 95, 83, 170)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__2_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__2_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__1_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(246, 66, 211, 114, 249, 119, 53, 144)}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__2_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__2_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__3_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 74, .m_capacity = 74, .m_length = 73, .m_data = "run `try\?` on empty proofs and empty subproofs and report any suggestions"};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__3_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__3_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__4_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__3_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__4_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__4_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__5_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__5_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__5_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__6_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__5_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__6_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__6_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__7_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__7_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__7_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__8_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__6_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__7_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__8_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__8_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__9_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__9_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__9_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__10_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__8_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__9_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(216, 59, 67, 7, 118, 215, 141, 75)}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__10_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__10_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__11_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__11_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__11_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__12_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__10_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__11_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(133, 58, 227, 168, 195, 28, 19, 75)}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__12_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__12_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__13_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "AutoTry"};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__13_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__13_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__14_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__12_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__13_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(123, 158, 41, 193, 164, 214, 205, 50)}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__14_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__14_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__15_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__14_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(134, 107, 19, 219, 142, 120, 71, 103)}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__15_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__15_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__16_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__15_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__7_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(143, 231, 72, 247, 126, 9, 135, 248)}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__16_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__16_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__17_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__16_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__9_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(177, 8, 71, 56, 242, 58, 39, 172)}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__17_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__17_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__18_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__17_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__11_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(56, 117, 79, 29, 89, 186, 57, 0)}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__18_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__18_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__19_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__18_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__13_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(90, 64, 103, 152, 252, 208, 234, 111)}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__19_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__19_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__20_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__19_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__0_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(238, 179, 17, 120, 45, 125, 47, 248)}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__20_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__20_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__21_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__20_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__1_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(207, 38, 249, 99, 24, 26, 215, 145)}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__21_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__21_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTry_onEmptyProof;
static const lean_string_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__0_00___x40_Lean_Elab_Tactic_AutoTry_1181904795____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "tactic"};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__0_00___x40_Lean_Elab_Tactic_AutoTry_1181904795____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__0_00___x40_Lean_Elab_Tactic_AutoTry_1181904795____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__1_00___x40_Lean_Elab_Tactic_AutoTry_1181904795____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "tryOnEmptyBy"};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__1_00___x40_Lean_Elab_Tactic_AutoTry_1181904795____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__1_00___x40_Lean_Elab_Tactic_AutoTry_1181904795____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__2_00___x40_Lean_Elab_Tactic_AutoTry_1181904795____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__0_00___x40_Lean_Elab_Tactic_AutoTry_1181904795____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(99, 76, 33, 121, 85, 143, 17, 224)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__2_00___x40_Lean_Elab_Tactic_AutoTry_1181904795____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__2_00___x40_Lean_Elab_Tactic_AutoTry_1181904795____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__1_00___x40_Lean_Elab_Tactic_AutoTry_1181904795____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(157, 147, 145, 244, 86, 29, 251, 255)}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__2_00___x40_Lean_Elab_Tactic_AutoTry_1181904795____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__2_00___x40_Lean_Elab_Tactic_AutoTry_1181904795____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__3_00___x40_Lean_Elab_Tactic_AutoTry_1181904795____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "deprecated alias for `autoTry.onEmptyProof`"};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__3_00___x40_Lean_Elab_Tactic_AutoTry_1181904795____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__3_00___x40_Lean_Elab_Tactic_AutoTry_1181904795____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__4_00___x40_Lean_Elab_Tactic_AutoTry_1181904795____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "2026-06-29"};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__4_00___x40_Lean_Elab_Tactic_AutoTry_1181904795____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__4_00___x40_Lean_Elab_Tactic_AutoTry_1181904795____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__5_00___x40_Lean_Elab_Tactic_AutoTry_1181904795____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "use `autoTry.onEmptyProof` instead"};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__5_00___x40_Lean_Elab_Tactic_AutoTry_1181904795____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__5_00___x40_Lean_Elab_Tactic_AutoTry_1181904795____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__6_00___x40_Lean_Elab_Tactic_AutoTry_1181904795____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__5_00___x40_Lean_Elab_Tactic_AutoTry_1181904795____hygCtx___hyg_4__value)}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__6_00___x40_Lean_Elab_Tactic_AutoTry_1181904795____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__6_00___x40_Lean_Elab_Tactic_AutoTry_1181904795____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__7_00___x40_Lean_Elab_Tactic_AutoTry_1181904795____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__4_00___x40_Lean_Elab_Tactic_AutoTry_1181904795____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__6_00___x40_Lean_Elab_Tactic_AutoTry_1181904795____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__7_00___x40_Lean_Elab_Tactic_AutoTry_1181904795____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__7_00___x40_Lean_Elab_Tactic_AutoTry_1181904795____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__8_00___x40_Lean_Elab_Tactic_AutoTry_1181904795____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__7_00___x40_Lean_Elab_Tactic_AutoTry_1181904795____hygCtx___hyg_4__value)}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__8_00___x40_Lean_Elab_Tactic_AutoTry_1181904795____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__8_00___x40_Lean_Elab_Tactic_AutoTry_1181904795____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__9_00___x40_Lean_Elab_Tactic_AutoTry_1181904795____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__3_00___x40_Lean_Elab_Tactic_AutoTry_1181904795____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__8_00___x40_Lean_Elab_Tactic_AutoTry_1181904795____hygCtx___hyg_4__value)}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__9_00___x40_Lean_Elab_Tactic_AutoTry_1181904795____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__9_00___x40_Lean_Elab_Tactic_AutoTry_1181904795____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__10_00___x40_Lean_Elab_Tactic_AutoTry_1181904795____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__19_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__0_00___x40_Lean_Elab_Tactic_AutoTry_1181904795____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(46, 131, 101, 225, 212, 78, 145, 106)}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__10_00___x40_Lean_Elab_Tactic_AutoTry_1181904795____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__10_00___x40_Lean_Elab_Tactic_AutoTry_1181904795____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__11_00___x40_Lean_Elab_Tactic_AutoTry_1181904795____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__10_00___x40_Lean_Elab_Tactic_AutoTry_1181904795____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__1_00___x40_Lean_Elab_Tactic_AutoTry_1181904795____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(116, 35, 199, 123, 211, 20, 145, 177)}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__11_00___x40_Lean_Elab_Tactic_AutoTry_1181904795____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__11_00___x40_Lean_Elab_Tactic_AutoTry_1181904795____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn_00___x40_Lean_Elab_Tactic_AutoTry_1181904795____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn_00___x40_Lean_Elab_Tactic_AutoTry_1181904795____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_tactic_tryOnEmptyBy;
static const lean_string_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__0_00___x40_Lean_Elab_Tactic_AutoTry_419759358____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "onUnsolvedGoal"};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__0_00___x40_Lean_Elab_Tactic_AutoTry_419759358____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__0_00___x40_Lean_Elab_Tactic_AutoTry_419759358____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__1_00___x40_Lean_Elab_Tactic_AutoTry_419759358____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__0_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(163, 27, 117, 182, 216, 95, 83, 170)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__1_00___x40_Lean_Elab_Tactic_AutoTry_419759358____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__1_00___x40_Lean_Elab_Tactic_AutoTry_419759358____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__0_00___x40_Lean_Elab_Tactic_AutoTry_419759358____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(227, 35, 177, 27, 37, 159, 95, 227)}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__1_00___x40_Lean_Elab_Tactic_AutoTry_419759358____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__1_00___x40_Lean_Elab_Tactic_AutoTry_419759358____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__2_00___x40_Lean_Elab_Tactic_AutoTry_419759358____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 90, .m_capacity = 90, .m_length = 89, .m_data = "run `try\?` on each proof or subproof that left a goal unsolved and report any suggestions"};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__2_00___x40_Lean_Elab_Tactic_AutoTry_419759358____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__2_00___x40_Lean_Elab_Tactic_AutoTry_419759358____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__3_00___x40_Lean_Elab_Tactic_AutoTry_419759358____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__2_00___x40_Lean_Elab_Tactic_AutoTry_419759358____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__3_00___x40_Lean_Elab_Tactic_AutoTry_419759358____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__3_00___x40_Lean_Elab_Tactic_AutoTry_419759358____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__4_00___x40_Lean_Elab_Tactic_AutoTry_419759358____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__20_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__0_00___x40_Lean_Elab_Tactic_AutoTry_419759358____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(226, 125, 75, 37, 214, 50, 216, 179)}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__4_00___x40_Lean_Elab_Tactic_AutoTry_419759358____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__4_00___x40_Lean_Elab_Tactic_AutoTry_419759358____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn_00___x40_Lean_Elab_Tactic_AutoTry_419759358____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn_00___x40_Lean_Elab_Tactic_AutoTry_419759358____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTry_onUnsolvedGoal;
static const lean_string_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__0_00___x40_Lean_Elab_Tactic_AutoTry_3925664777____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "onSorry"};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__0_00___x40_Lean_Elab_Tactic_AutoTry_3925664777____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__0_00___x40_Lean_Elab_Tactic_AutoTry_3925664777____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__1_00___x40_Lean_Elab_Tactic_AutoTry_3925664777____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__0_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(163, 27, 117, 182, 216, 95, 83, 170)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__1_00___x40_Lean_Elab_Tactic_AutoTry_3925664777____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__1_00___x40_Lean_Elab_Tactic_AutoTry_3925664777____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__0_00___x40_Lean_Elab_Tactic_AutoTry_3925664777____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(114, 120, 5, 251, 211, 194, 145, 174)}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__1_00___x40_Lean_Elab_Tactic_AutoTry_3925664777____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__1_00___x40_Lean_Elab_Tactic_AutoTry_3925664777____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__2_00___x40_Lean_Elab_Tactic_AutoTry_3925664777____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 61, .m_capacity = 61, .m_length = 60, .m_data = "run `try\?` on each `sorry` tactic and report any suggestions"};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__2_00___x40_Lean_Elab_Tactic_AutoTry_3925664777____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__2_00___x40_Lean_Elab_Tactic_AutoTry_3925664777____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__3_00___x40_Lean_Elab_Tactic_AutoTry_3925664777____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__2_00___x40_Lean_Elab_Tactic_AutoTry_3925664777____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__3_00___x40_Lean_Elab_Tactic_AutoTry_3925664777____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__3_00___x40_Lean_Elab_Tactic_AutoTry_3925664777____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__4_00___x40_Lean_Elab_Tactic_AutoTry_3925664777____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__20_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__0_00___x40_Lean_Elab_Tactic_AutoTry_3925664777____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(243, 152, 110, 4, 119, 174, 78, 244)}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__4_00___x40_Lean_Elab_Tactic_AutoTry_3925664777____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__4_00___x40_Lean_Elab_Tactic_AutoTry_3925664777____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn_00___x40_Lean_Elab_Tactic_AutoTry_3925664777____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn_00___x40_Lean_Elab_Tactic_AutoTry_3925664777____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTry_onSorry;
static const lean_string_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__0_00___x40_Lean_Elab_Tactic_AutoTry_1514339415____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "debug"};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__0_00___x40_Lean_Elab_Tactic_AutoTry_1514339415____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__0_00___x40_Lean_Elab_Tactic_AutoTry_1514339415____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__1_00___x40_Lean_Elab_Tactic_AutoTry_1514339415____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "showEdits"};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__1_00___x40_Lean_Elab_Tactic_AutoTry_1514339415____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__1_00___x40_Lean_Elab_Tactic_AutoTry_1514339415____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__2_00___x40_Lean_Elab_Tactic_AutoTry_1514339415____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__0_00___x40_Lean_Elab_Tactic_AutoTry_1514339415____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(40, 215, 222, 176, 152, 52, 0, 225)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__2_00___x40_Lean_Elab_Tactic_AutoTry_1514339415____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__2_00___x40_Lean_Elab_Tactic_AutoTry_1514339415____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__0_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(20, 21, 81, 144, 12, 72, 243, 203)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__2_00___x40_Lean_Elab_Tactic_AutoTry_1514339415____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__2_00___x40_Lean_Elab_Tactic_AutoTry_1514339415____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__1_00___x40_Lean_Elab_Tactic_AutoTry_1514339415____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(17, 28, 27, 160, 121, 115, 26, 139)}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__2_00___x40_Lean_Elab_Tactic_AutoTry_1514339415____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__2_00___x40_Lean_Elab_Tactic_AutoTry_1514339415____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__3_00___x40_Lean_Elab_Tactic_AutoTry_1514339415____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 155, .m_capacity = 155, .m_length = 154, .m_data = "if set, autoTry logs an info message per emitted suggestion showing the edit's source range and the literal replacement text (for testing the widget data)"};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__3_00___x40_Lean_Elab_Tactic_AutoTry_1514339415____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__3_00___x40_Lean_Elab_Tactic_AutoTry_1514339415____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__4_00___x40_Lean_Elab_Tactic_AutoTry_1514339415____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__3_00___x40_Lean_Elab_Tactic_AutoTry_1514339415____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__4_00___x40_Lean_Elab_Tactic_AutoTry_1514339415____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__4_00___x40_Lean_Elab_Tactic_AutoTry_1514339415____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__5_00___x40_Lean_Elab_Tactic_AutoTry_1514339415____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__19_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__0_00___x40_Lean_Elab_Tactic_AutoTry_1514339415____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(29, 204, 20, 75, 31, 132, 119, 169)}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__5_00___x40_Lean_Elab_Tactic_AutoTry_1514339415____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__5_00___x40_Lean_Elab_Tactic_AutoTry_1514339415____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__6_00___x40_Lean_Elab_Tactic_AutoTry_1514339415____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__5_00___x40_Lean_Elab_Tactic_AutoTry_1514339415____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__0_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(69, 93, 158, 104, 42, 66, 94, 233)}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__6_00___x40_Lean_Elab_Tactic_AutoTry_1514339415____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__6_00___x40_Lean_Elab_Tactic_AutoTry_1514339415____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__7_00___x40_Lean_Elab_Tactic_AutoTry_1514339415____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__6_00___x40_Lean_Elab_Tactic_AutoTry_1514339415____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__1_00___x40_Lean_Elab_Tactic_AutoTry_1514339415____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(12, 153, 76, 12, 100, 0, 9, 151)}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__7_00___x40_Lean_Elab_Tactic_AutoTry_1514339415____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__7_00___x40_Lean_Elab_Tactic_AutoTry_1514339415____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn_00___x40_Lean_Elab_Tactic_AutoTry_1514339415____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn_00___x40_Lean_Elab_Tactic_AutoTry_1514339415____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_debug_autoTry_showEdits;
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__0_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__0_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(163, 27, 117, 182, 216, 95, 83, 170)}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__0_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__0_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__1_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__1_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__1_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__2_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__19_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__1_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(191, 70, 59, 26, 74, 166, 147, 107)}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__2_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__2_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__3_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__3_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__3_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__4_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__2_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__3_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(74, 139, 48, 72, 56, 123, 120, 146)}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__4_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__4_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__5_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__4_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__7_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(75, 21, 162, 206, 138, 91, 239, 46)}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__5_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__5_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__6_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__5_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__9_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(29, 163, 242, 57, 142, 233, 206, 75)}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__6_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__6_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__7_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__6_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__11_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(4, 255, 74, 69, 64, 33, 149, 223)}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__7_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__7_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__8_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__7_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__13_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(102, 105, 242, 12, 167, 164, 120, 157)}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__8_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__8_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__9_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__8_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2__value),((lean_object*)(((size_t)(938150806) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(180, 57, 244, 78, 41, 42, 251, 188)}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__9_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__9_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__10_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__10_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__10_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__11_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__9_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__10_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(187, 82, 166, 189, 92, 2, 80, 56)}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__11_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__11_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__12_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__12_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__12_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__13_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__11_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__12_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(27, 225, 145, 109, 89, 49, 216, 44)}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__13_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__13_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__14_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__13_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2__value),((lean_object*)(((size_t)(2) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(110, 154, 234, 233, 174, 233, 200, 29)}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__14_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__14_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2____boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__1___redArg___closed__0;
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__1___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__1___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__1___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__1___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__2___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__0_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__0_spec__0___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__0_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__0_spec__0___redArg___boxed(lean_object*);
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 24, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 1, 1, 0),LEAN_SCALAR_PTR_LITERAL(1, 1, 0, 1, 1, 1, 2, 1),LEAN_SCALAR_PTR_LITERAL(1, 1, 1, 0, 1, 0, 0, 0)}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static uint64_t l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__1;
static lean_once_cell_t l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__2;
static const lean_array_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__3_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__4;
static lean_once_cell_t l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__5;
static lean_once_cell_t l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__6;
static lean_once_cell_t l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__7;
static lean_once_cell_t l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__8;
static lean_once_cell_t l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__9;
static lean_once_cell_t l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__10;
static lean_once_cell_t l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__11;
static lean_once_cell_t l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__12;
static lean_once_cell_t l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__13;
static lean_once_cell_t l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static uint16_t l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__14;
static lean_once_cell_t l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__15;
static const lean_string_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "_uniq"};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__16 = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__16_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__16_value),LEAN_SCALAR_PTR_LITERAL(237, 141, 162, 170, 202, 74, 55, 55)}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__17 = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__17_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__17_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__18 = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__18_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__19 = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__19_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__20;
static lean_once_cell_t l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__21;
static lean_once_cell_t l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__22;
static lean_once_cell_t l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__23;
static lean_once_cell_t l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__24;
static const lean_string_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "internal exception "};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__25 = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__25_value;
static const lean_string_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "internal exception #"};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__26 = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__26_value;
static const lean_string_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = " (unknown)"};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__27 = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__27_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__28_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__28;
static lean_once_cell_t l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__29_once = LEAN_ONCE_CELL_INITIALIZER;
static uint16_t l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__29;
static lean_once_cell_t l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__30_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__30;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__0(lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_isSorryTactic___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_isSorryTactic___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_isSorryTactic___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_isSorryTactic___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "tacticSorry"};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_isSorryTactic___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_isSorryTactic___closed__1_value;
static const lean_string_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_isSorryTactic___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "tacticAdmit"};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_isSorryTactic___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_isSorryTactic___closed__2_value;
LEAN_EXPORT uint8_t l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_isSorryTactic(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_isSorryTactic___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_TriggerKind_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_TriggerKind_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_TriggerKind_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_TriggerKind_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_TriggerKind_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_TriggerKind_unsolvedGoal_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_TriggerKind_unsolvedGoal_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_TriggerKind_sorryTactic_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_TriggerKind_sorryTactic_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_computeAppendSep___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\n"};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_computeAppendSep___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_computeAppendSep___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_computeAppendSep___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "; "};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_computeAppendSep___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_computeAppendSep___closed__1_value;
static const lean_string_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_computeAppendSep___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_computeAppendSep___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_computeAppendSep___closed__2_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_computeAppendSep___boxed__const__1;
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_computeAppendSep(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_computeAppendSep___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_mkEmptyRangeStx___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_mkEmptyRangeStx___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_mkEmptyRangeStx___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_mkEmptyRangeStx___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_mkEmptyRangeStx___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_mkEmptyRangeStx___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_mkEmptyRangeStx___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_mkEmptyRangeStx(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_mkRangeStx(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectGoalsAndCtxFromMessage_go(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectGoalsAndCtxFromMessage_go_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectGoalsAndCtxFromMessage_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectGoalsAndCtxFromMessage_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectGoalsAndCtxFromMessage___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectGoalsAndCtxFromMessage___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectGoalsAndCtxFromMessage___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectGoalsAndCtxFromMessage(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectGoalsAndCtxFromMessage___boxed(lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_findTacticSeqBody_seqBodyAndInsertPos_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "tacticSeq1Indented"};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_findTacticSeqBody_seqBodyAndInsertPos_x3f___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_findTacticSeqBody_seqBodyAndInsertPos_x3f___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_findTacticSeqBody_seqBodyAndInsertPos_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "tacticSeqBracketed"};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_findTacticSeqBody_seqBodyAndInsertPos_x3f___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_findTacticSeqBody_seqBodyAndInsertPos_x3f___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_findTacticSeqBody_seqBodyAndInsertPos_x3f(lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_findTacticSeqBody_outermostSeqInSubtree_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_findTacticSeqBody_outermostSeqInSubtree_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_findTacticSeqBody_outermostSeqInSubtree_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_findTacticSeqBody_outermostSeqInSubtree(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_findTacticSeqBody_outermostSeqInSubtree_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_findTacticSeqBody_outermostSeqInSubtree_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_findTacticSeqBody_walkAndFind(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_findTacticSeqBody_walkAndFind_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_findTacticSeqBody_walkAndFind_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_findTacticSeqBody(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "unsolvedGoals"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9___lam__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9___lam__0___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9___lam__0___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__11_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(186, 205, 46, 93, 234, 75, 44, 75)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9___lam__0___closed__1_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(83, 55, 102, 232, 177, 170, 100, 130)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9___lam__0___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9___lam__0___closed__1_value;
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9___lam__0___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__1_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__2_spec__3_spec__4_spec__9___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__2_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__2_spec__3___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4_spec__6___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4_spec__6___redArg___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4_spec__6___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4_spec__6___redArg___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4_spec__6___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4_spec__6___redArg___closed__2;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4_spec__6___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4_spec__6___redArg___closed__3;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4_spec__6___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4_spec__6___redArg___closed__4;
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4_spec__6___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__1_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__1_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__3;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 145, .m_capacity = 145, .m_length = 144, .m_data = "Tactic.unsolvedGoals message yielded no (msgCtx, namingCtx, goal) tuples; producer not following the `withContext`/`withNamingContext` contract\?"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__4_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__5;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 55, .m_capacity = 55, .m_length = 54, .m_data = "no tacticSeq body found for unsolved-goals message at "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__6 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__6_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__7;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "-"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__8 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__8_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__9;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "; unrecognised seq variant\?"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__10 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__10_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__11;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__8_spec__11_spec__13(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__8_spec__11_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__8_spec__11(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__8_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__8_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__8_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints___closed__0;
static lean_once_cell_t l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints___closed__1;
static const lean_closure_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints___closed__2_value;
static const lean_array_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4_spec__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__1_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__2_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__2_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__2_spec__3_spec__4_spec__9(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__0___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__0___closed__0_value)}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__2(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "try\? raised: "};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__3___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__3___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__3___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__4(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "term elab raised: "};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__5___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__5___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__5___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__5___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__0_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__0___redArg___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__0___boxed, .m_arity = 10, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___closed__0_value;
static const lean_closure_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__1___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___closed__1_value;
static const lean_closure_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__2___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(8) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(1, 1, 0, 0, 1, 0, 1, 0)}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___closed__4_value;
static const lean_array_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___closed__5 = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___closed__5_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*8 + 16, .m_other = 8, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___closed__2_value),((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___closed__5_value),LEAN_SCALAR_PTR_LITERAL(1, 1, 1, 1, 0, 0, 0, 0),LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___closed__6 = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___closed__6_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___closed__7;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "Try these:"};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions___lam__0___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Try this:"};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions___lam__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logInfoAt___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__0_spec__0___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logInfoAt___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__0_spec__0___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logInfoAt___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__0_spec__0(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logInfoAt___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logInfoAt___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logInfoAt___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__1___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "Try this: "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__1___lam__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__1___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__1___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__1___lam__0___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "autoTry edit: insert "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__1___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__1___closed__1;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = " at +"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__1___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__1___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__1___closed__3;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ":"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__1___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__1___closed__4_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__1___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__1___closed__5;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__1(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__0___boxed(lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "try\?"};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__1___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "tryTrace"};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__7_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__1___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_isSorryTactic___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__1___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__1___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__11_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__1___closed__2_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(222, 128, 230, 128, 87, 180, 97, 21)}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__1___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__1___closed__2_value;
static const lean_string_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__1___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__1___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__1___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__1___closed__4_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__1___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__1___closed__5;
static const lean_string_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "optConfig"};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__1___closed__6 = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__1___closed__6_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__1___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__7_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__1___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__1___closed__7_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_isSorryTactic___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__1___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__1___closed__7_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__11_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__1___closed__7_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(137, 208, 10, 74, 108, 50, 106, 48)}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__1___closed__7 = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__1___closed__7_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__1___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__1___closed__8;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_hasNonUnsolvedGoalError_spec__0_spec__1(lean_object*, lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_hasNonUnsolvedGoalError_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_hasNonUnsolvedGoalError_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_hasNonUnsolvedGoalError_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_hasNonUnsolvedGoalError_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_hasNonUnsolvedGoalError_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentArray_anyM___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_hasNonUnsolvedGoalError_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_anyM___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_hasNonUnsolvedGoalError_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_hasNonUnsolvedGoalError(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_hasNonUnsolvedGoalError___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_singleGoalAtInsertPos(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_singleGoalAtInsertPos___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getInfoTrees___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_getInfoTrees___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getInfoTrees___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_getInfoTrees___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 88, .m_capacity = 88, .m_length = 87, .m_data = "suppressed: InfoView at insert point does not show exactly one goal state with one goal"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__1___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__1___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__3_spec__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__3_spec__6___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__3_spec__6___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__3_spec__6___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "trigger points: "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__3_spec__6___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__3_spec__6___closed__1_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__3_spec__6___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__3_spec__6___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__3_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__2_spec__4_spec__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__2_spec__4_spec__5___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__2_spec__4_spec__5___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__2_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__2_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = " onSorry="};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___lam__0___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___lam__0___closed__1;
static const lean_string_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___lam__0___closed__2_value;
static const lean_string_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___lam__0___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___lam__0___closed__3_value;
static const lean_string_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = " onUnsolved="};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___lam__0___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___lam__0___closed__4_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___lam__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___lam__0___closed__5;
static const lean_string_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "running: onEmpty="};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___lam__0___closed__6 = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___lam__0___closed__6_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___lam__0___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___lam__0___closed__7;
static const lean_string_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___lam__0___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 47, .m_capacity = 47, .m_length = 46, .m_data = "skipping: command has non-unsolved-goal errors"};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___lam__0___closed__8 = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___lam__0___closed__8_value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___lam__0___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___lam__0___closed__9;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___lam__0___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___closed__0_value;
static const lean_closure_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_withSetOptionIn___boxed, .m_arity = 6, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___closed__0_value)} };
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___closed__1_value;
static const lean_string_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "autoTryHook"};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__19_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___closed__2_value),LEAN_SCALAR_PTR_LITERAL(234, 31, 149, 163, 211, 218, 138, 113)}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___closed__1_value),((lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___closed__3_value)}};
static const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___closed__4_value;
LEAN_EXPORT const lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook = (const lean_object*)&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___closed__4_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn_00___x40_Lean_Elab_Tactic_AutoTry_2389746878____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn_00___x40_Lean_Elab_Tactic_AutoTry_2389746878____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__spec__0(lean_object* v_name_1_, lean_object* v_decl_2_, lean_object* v_ref_3_){
_start:
{
lean_object* v_defValue_5_; lean_object* v_descr_6_; lean_object* v_deprecation_x3f_7_; lean_object* v___x_8_; uint8_t v___x_9_; lean_object* v___x_10_; lean_object* v___x_11_; 
v_defValue_5_ = lean_ctor_get(v_decl_2_, 0);
v_descr_6_ = lean_ctor_get(v_decl_2_, 1);
v_deprecation_x3f_7_ = lean_ctor_get(v_decl_2_, 2);
v___x_8_ = lean_alloc_ctor(1, 0, 1);
v___x_9_ = lean_unbox(v_defValue_5_);
lean_ctor_set_uint8(v___x_8_, 0, v___x_9_);
lean_inc(v_deprecation_x3f_7_);
lean_inc_ref(v_descr_6_);
lean_inc_n(v_name_1_, 2);
v___x_10_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_10_, 0, v_name_1_);
lean_ctor_set(v___x_10_, 1, v_ref_3_);
lean_ctor_set(v___x_10_, 2, v___x_8_);
lean_ctor_set(v___x_10_, 3, v_descr_6_);
lean_ctor_set(v___x_10_, 4, v_deprecation_x3f_7_);
v___x_11_ = lean_register_option(v_name_1_, v___x_10_);
if (lean_ptr_tag(v___x_11_) == 0)
{
lean_object* v___x_12_; uint8_t v_tag_13_; 
lean_dec_ref_known(v___x_11_, 1);
lean_inc(v_defValue_5_);
v___x_12_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_12_, 0, v_name_1_);
lean_ctor_set(v___x_12_, 1, v_defValue_5_);
v_tag_13_ = 0;
struct lean_results_1 _res = {v___x_12_, v_tag_13_};
return _res;
}
else
{
lean_object* v_a_14_; uint8_t v_tag_15_; 
lean_dec(v_name_1_);
v_a_14_ = lean_ctor_get(v___x_11_, 0);
lean_inc(v_a_14_);
lean_dec_ref_known(v___x_11_, 1);
v_tag_15_ = 1;
struct lean_results_1 _res = {v_a_14_, v_tag_15_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_16_, lean_object* v_decl_17_, lean_object* v_ref_18_, lean_object* v_a_19_){
_start:
{
lean_object* v_res_20_; 
{
struct lean_results_1 _res = l_Lean_Option_register___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__spec__0(v_name_16_, v_decl_17_, v_ref_18_);
v_res_20_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_20_, 0, _res.v0);
}
lean_dec_ref(v_decl_17_);
return v_res_20_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_76_; 
v___x_74_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__2_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4_));
v___x_75_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__4_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4_));
v___x_76_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__21_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__spec__0(v___x_74_, v___x_75_, v___x_76_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4____boxed(lean_object* v_a_79_){
_start:
{
lean_object* v_res_80_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4_();
v_res_80_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_80_, 0, _res.v0);
}
return v_res_80_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn_00___x40_Lean_Elab_Tactic_AutoTry_1181904795____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_109_; lean_object* v___x_110_; lean_object* v___x_111_; 
v___x_109_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__2_00___x40_Lean_Elab_Tactic_AutoTry_1181904795____hygCtx___hyg_4_));
v___x_110_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__9_00___x40_Lean_Elab_Tactic_AutoTry_1181904795____hygCtx___hyg_4_));
v___x_111_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__11_00___x40_Lean_Elab_Tactic_AutoTry_1181904795____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__spec__0(v___x_109_, v___x_110_, v___x_111_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn_00___x40_Lean_Elab_Tactic_AutoTry_1181904795____hygCtx___hyg_4____boxed(lean_object* v_a_114_){
_start:
{
lean_object* v_res_115_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn_00___x40_Lean_Elab_Tactic_AutoTry_1181904795____hygCtx___hyg_4_();
v_res_115_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_115_, 0, _res.v0);
}
return v_res_115_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn_00___x40_Lean_Elab_Tactic_AutoTry_419759358____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_130_; lean_object* v___x_131_; lean_object* v___x_132_; 
v___x_130_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__1_00___x40_Lean_Elab_Tactic_AutoTry_419759358____hygCtx___hyg_4_));
v___x_131_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__3_00___x40_Lean_Elab_Tactic_AutoTry_419759358____hygCtx___hyg_4_));
v___x_132_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__4_00___x40_Lean_Elab_Tactic_AutoTry_419759358____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__spec__0(v___x_130_, v___x_131_, v___x_132_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn_00___x40_Lean_Elab_Tactic_AutoTry_419759358____hygCtx___hyg_4____boxed(lean_object* v_a_135_){
_start:
{
lean_object* v_res_136_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn_00___x40_Lean_Elab_Tactic_AutoTry_419759358____hygCtx___hyg_4_();
v_res_136_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_136_, 0, _res.v0);
}
return v_res_136_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn_00___x40_Lean_Elab_Tactic_AutoTry_3925664777____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_151_; lean_object* v___x_152_; lean_object* v___x_153_; 
v___x_151_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__1_00___x40_Lean_Elab_Tactic_AutoTry_3925664777____hygCtx___hyg_4_));
v___x_152_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__3_00___x40_Lean_Elab_Tactic_AutoTry_3925664777____hygCtx___hyg_4_));
v___x_153_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__4_00___x40_Lean_Elab_Tactic_AutoTry_3925664777____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__spec__0(v___x_151_, v___x_152_, v___x_153_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn_00___x40_Lean_Elab_Tactic_AutoTry_3925664777____hygCtx___hyg_4____boxed(lean_object* v_a_156_){
_start:
{
lean_object* v_res_157_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn_00___x40_Lean_Elab_Tactic_AutoTry_3925664777____hygCtx___hyg_4_();
v_res_157_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_157_, 0, _res.v0);
}
return v_res_157_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn_00___x40_Lean_Elab_Tactic_AutoTry_1514339415____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_180_; lean_object* v___x_181_; lean_object* v___x_182_; 
v___x_180_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__2_00___x40_Lean_Elab_Tactic_AutoTry_1514339415____hygCtx___hyg_4_));
v___x_181_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__4_00___x40_Lean_Elab_Tactic_AutoTry_1514339415____hygCtx___hyg_4_));
v___x_182_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__7_00___x40_Lean_Elab_Tactic_AutoTry_1514339415____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4__spec__0(v___x_180_, v___x_181_, v___x_182_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn_00___x40_Lean_Elab_Tactic_AutoTry_1514339415____hygCtx___hyg_4____boxed(lean_object* v_a_185_){
_start:
{
lean_object* v_res_186_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn_00___x40_Lean_Elab_Tactic_AutoTry_1514339415____hygCtx___hyg_4_();
v_res_186_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_186_, 0, _res.v0);
}
return v_res_186_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_224_; uint8_t v___x_225_; lean_object* v___x_226_; 
v___x_224_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__0_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2_));
v___x_225_ = 0;
v___x_226_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__14_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2_));
return l_Lean_registerTraceClass(v___x_224_, v___x_225_, v___x_226_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2____boxed(lean_object* v_a_229_){
_start:
{
lean_object* v_res_230_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2_();
v_res_230_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_230_, 0, _res.v0);
}
return v_res_230_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_231_; 
v___x_231_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_231_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_232_; lean_object* v___x_233_; 
v___x_232_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__1___redArg___closed__0);
v___x_233_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_233_, 0, v___x_232_);
return v___x_233_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__1___redArg(){
_start:
{
lean_object* v___x_235_; 
v___x_235_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__1___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__1___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__1___redArg___closed__1);
return v___x_235_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__1___redArg___boxed(lean_object* v___dummy_236_){
_start:
{
lean_object* v_res_237_; 
v_res_237_ = l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__1___redArg();
return v_res_237_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__1___closed__0(void){
_start:
{
lean_object* v___x_238_; 
v___x_238_ = l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__1___redArg();
return v___x_238_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__1(lean_object* v_00_u03b2_239_){
_start:
{
lean_object* v___x_240_; 
v___x_240_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__1___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__1___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__1___closed__0);
return v___x_240_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__2(lean_object* v_opts_241_, lean_object* v_opt_242_){
_start:
{
lean_object* v_name_243_; lean_object* v_defValue_244_; lean_object* v_map_245_; lean_object* v___x_246_; 
v_name_243_ = lean_ctor_get(v_opt_242_, 0);
v_defValue_244_ = lean_ctor_get(v_opt_242_, 1);
v_map_245_ = lean_ctor_get(v_opts_241_, 0);
v___x_246_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_245_, v_name_243_);
if (!lean_is_scalar(v___x_246_))
{
lean_object* v_val_247_; 
v_val_247_ = lean_ctor_get(v___x_246_, 0);
lean_inc(v_val_247_);
lean_dec_ref_known(v___x_246_, 1);
if (lean_obj_tag(v_val_247_) == 3)
{
lean_object* v_v_248_; 
v_v_248_ = lean_ctor_get(v_val_247_, 0);
lean_inc(v_v_248_);
lean_dec_ref_known(v_val_247_, 1);
return v_v_248_;
}
else
{
lean_dec(v_val_247_);
lean_inc(v_defValue_244_);
return v_defValue_244_;
}
}
else
{
lean_inc(v_defValue_244_);
return v_defValue_244_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__2___boxed(lean_object* v_opts_249_, lean_object* v_opt_250_){
_start:
{
lean_object* v_res_251_; 
v_res_251_ = l_Lean_Option_get___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__2(v_opts_249_, v_opt_250_);
lean_dec_ref(v_opt_250_);
lean_dec_ref(v_opts_249_);
return v_res_251_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_252_; lean_object* v___x_253_; 
v___x_252_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__1___redArg___closed__0);
v___x_253_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_253_, 0, v___x_252_);
return v___x_253_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__0_spec__0___redArg(){
_start:
{
lean_object* v___x_255_; 
v___x_255_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__0_spec__0___redArg___closed__0);
return v___x_255_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__0_spec__0___redArg___boxed(lean_object* v___dummy_256_){
_start:
{
lean_object* v_res_257_; 
v_res_257_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__0_spec__0___redArg();
return v_res_257_;
}
}
static uint64_t _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__1(void){
_start:
{
lean_object* v___x_264_; uint64_t v___x_265_; 
v___x_264_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__0));
v___x_265_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_264_);
return v___x_265_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__2(void){
_start:
{
uint64_t v___x_266_; lean_object* v___x_267_; lean_object* v___x_268_; 
v___x_266_ = lean_uint64_once(&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__1, &l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__1_once, _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__1);
v___x_267_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__0));
v___x_268_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_268_, 0, v___x_267_);
lean_ctor_set_uint64(v___x_268_, sizeof(void*)*1, v___x_266_);
return v___x_268_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__4(void){
_start:
{
lean_object* v___x_271_; 
v___x_271_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__0_spec__0___redArg();
return v___x_271_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__5(void){
_start:
{
lean_object* v___x_272_; lean_object* v___x_273_; 
v___x_272_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__1___redArg___closed__0);
v___x_273_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_273_, 0, v___x_272_);
return v___x_273_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__6(void){
_start:
{
lean_object* v___x_274_; lean_object* v___x_275_; 
v___x_274_ = lean_obj_once(&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__5, &l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__5_once, _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__5);
v___x_275_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_275_, 0, v___x_274_);
lean_ctor_set(v___x_275_, 1, v___x_274_);
return v___x_275_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__7(void){
_start:
{
lean_object* v___x_276_; lean_object* v___x_277_; lean_object* v___x_278_; 
v___x_276_ = lean_unsigned_to_nat(0u);
v___x_277_ = lean_obj_once(&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__5, &l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__5_once, _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__5);
v___x_278_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_278_, 0, v___x_277_);
lean_ctor_set(v___x_278_, 1, v___x_277_);
lean_ctor_set(v___x_278_, 2, v___x_276_);
return v___x_278_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__8(void){
_start:
{
lean_object* v___x_279_; lean_object* v___x_280_; 
v___x_279_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__1___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__1___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__1___closed__0);
v___x_280_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_280_, 0, v___x_279_);
lean_ctor_set(v___x_280_, 1, v___x_279_);
return v___x_280_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__9(void){
_start:
{
lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; 
v___x_281_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__1___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__1___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__1___closed__0);
v___x_282_ = lean_obj_once(&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__8, &l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__8_once, _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__8);
v___x_283_ = lean_obj_once(&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__7, &l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__7_once, _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__7);
v___x_284_ = lean_obj_once(&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__6, &l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__6_once, _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__6);
v___x_285_ = lean_obj_once(&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__5, &l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__5_once, _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__5);
v___x_286_ = lean_obj_once(&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__4, &l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__4_once, _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__4);
v___x_287_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_287_, 0, v___x_286_);
lean_ctor_set(v___x_287_, 1, v___x_285_);
lean_ctor_set(v___x_287_, 2, v___x_284_);
lean_ctor_set(v___x_287_, 3, v___x_285_);
lean_ctor_set(v___x_287_, 4, v___x_285_);
lean_ctor_set(v___x_287_, 5, v___x_285_);
lean_ctor_set(v___x_287_, 6, v___x_283_);
lean_ctor_set(v___x_287_, 7, v___x_282_);
lean_ctor_set(v___x_287_, 8, v___x_281_);
return v___x_287_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__10(void){
_start:
{
lean_object* v___x_288_; lean_object* v___x_289_; lean_object* v___x_290_; 
v___x_288_ = lean_unsigned_to_nat(32u);
v___x_289_ = lean_mk_empty_array_with_capacity(v___x_288_);
v___x_290_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_290_, 0, v___x_289_);
return v___x_290_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__11(void){
_start:
{
size_t v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; lean_object* v___x_296_; 
v___x_291_ = ((size_t)5ULL);
v___x_292_ = lean_unsigned_to_nat(0u);
v___x_293_ = lean_unsigned_to_nat(32u);
v___x_294_ = lean_mk_empty_array_with_capacity(v___x_293_);
v___x_295_ = lean_obj_once(&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__10, &l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__10_once, _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__10);
v___x_296_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_296_, 0, v___x_295_);
lean_ctor_set(v___x_296_, 1, v___x_294_);
lean_ctor_set(v___x_296_, 2, v___x_292_);
lean_ctor_set(v___x_296_, 3, v___x_292_);
lean_ctor_set_usize(v___x_296_, 4, v___x_291_);
return v___x_296_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__12(void){
_start:
{
lean_object* v___x_297_; lean_object* v___x_298_; 
v___x_297_ = lean_obj_once(&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__5, &l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__5_once, _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__5);
v___x_298_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_298_, 0, v___x_297_);
lean_ctor_set(v___x_298_, 1, v___x_297_);
lean_ctor_set(v___x_298_, 2, v___x_297_);
lean_ctor_set(v___x_298_, 3, v___x_297_);
lean_ctor_set(v___x_298_, 4, v___x_297_);
return v___x_298_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__13(void){
_start:
{
lean_object* v___x_299_; lean_object* v___x_300_; 
v___x_299_ = l_Lean_Options_empty;
v___x_300_ = l_Lean_Core_getMaxHeartbeats(v___x_299_);
return v___x_300_;
}
}
static uint16_t _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__14(void){
_start:
{
lean_object* v___x_301_; uint16_t v___x_302_; 
v___x_301_ = l_Lean_Options_empty;
v___x_302_ = l_Lean_OptionFlags_ofOptions(v___x_301_);
return v___x_302_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__15(void){
_start:
{
lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___x_305_; 
v___x_303_ = lean_unsigned_to_nat(1u);
v___x_304_ = l_Lean_firstFrontendMacroScope;
v___x_305_ = lean_nat_add(v___x_304_, v___x_303_);
return v___x_305_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__20(void){
_start:
{
lean_object* v___x_316_; uint64_t v___x_317_; lean_object* v___x_318_; 
v___x_316_ = lean_obj_once(&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__11, &l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__11_once, _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__11);
v___x_317_ = 0ULL;
v___x_318_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_318_, 0, v___x_316_);
lean_ctor_set_uint64(v___x_318_, sizeof(void*)*1, v___x_317_);
return v___x_318_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__21(void){
_start:
{
lean_object* v___x_319_; lean_object* v___x_320_; 
v___x_319_ = lean_obj_once(&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__5, &l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__5_once, _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__5);
v___x_320_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_320_, 0, v___x_319_);
lean_ctor_set(v___x_320_, 1, v___x_319_);
return v___x_320_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__22(void){
_start:
{
lean_object* v___x_321_; lean_object* v___x_322_; lean_object* v___x_323_; lean_object* v___x_324_; 
v___x_321_ = lean_unsigned_to_nat(0u);
v___x_322_ = l_Lean_Options_empty;
v___x_323_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__3));
v___x_324_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_324_, 0, v___x_323_);
lean_ctor_set(v___x_324_, 1, v___x_322_);
lean_ctor_set(v___x_324_, 2, v___x_323_);
lean_ctor_set(v___x_324_, 3, v___x_321_);
lean_ctor_set(v___x_324_, 4, v___x_321_);
lean_ctor_set(v___x_324_, 5, v___x_321_);
lean_ctor_set(v___x_324_, 6, v___x_323_);
lean_ctor_set(v___x_324_, 7, v___x_323_);
return v___x_324_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__23(void){
_start:
{
lean_object* v___x_325_; lean_object* v___x_326_; lean_object* v___x_327_; 
v___x_325_ = l_Lean_NameSet_empty;
v___x_326_ = lean_obj_once(&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__11, &l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__11_once, _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__11);
v___x_327_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_327_, 0, v___x_326_);
lean_ctor_set(v___x_327_, 1, v___x_326_);
lean_ctor_set(v___x_327_, 2, v___x_325_);
return v___x_327_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__24(void){
_start:
{
lean_object* v___x_328_; lean_object* v___x_329_; uint8_t v___x_330_; lean_object* v___x_331_; 
v___x_328_ = lean_obj_once(&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__11, &l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__11_once, _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__11);
v___x_329_ = lean_obj_once(&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__5, &l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__5_once, _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__5);
v___x_330_ = 1;
v___x_331_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_331_, 0, v___x_329_);
lean_ctor_set(v___x_331_, 1, v___x_329_);
lean_ctor_set(v___x_331_, 2, v___x_328_);
lean_ctor_set_uint8(v___x_331_, sizeof(void*)*3, v___x_330_);
return v___x_331_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__28(void){
_start:
{
lean_object* v___x_335_; lean_object* v___x_336_; lean_object* v___x_337_; 
v___x_335_ = l_Lean_maxRecDepth;
v___x_336_ = l_Lean_Options_empty;
v___x_337_ = l_Lean_Option_get___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__2(v___x_336_, v___x_335_);
return v___x_337_;
}
}
static uint16_t _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__29(void){
_start:
{
uint16_t v___x_338_; uint16_t v___x_339_; uint16_t v___x_340_; 
v___x_338_ = 512;
v___x_339_ = lean_uint16_once(&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__14, &l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__14_once, _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__14);
v___x_340_ = lean_uint16_land(v___x_339_, v___x_338_);
return v___x_340_;
}
}
static uint8_t _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__30(void){
_start:
{
uint16_t v___x_341_; uint16_t v___x_342_; uint8_t v___x_343_; 
v___x_341_ = 0;
v___x_342_ = lean_uint16_once(&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__29, &l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__29_once, _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__29);
v___x_343_ = lean_uint16_dec_eq(v___x_342_, v___x_341_);
return v___x_343_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg(lean_object* v_env_344_, lean_object* v_mctx_345_, lean_object* v_lctx_346_, lean_object* v_opts_347_, lean_object* v_namingCtx_348_, lean_object* v_x_349_, lean_object* v_a_350_, lean_object* v_a_351_){
_start:
{
lean_object* v___x_353_; uint8_t v___x_354_; lean_object* v___x_355_; uint8_t v___x_356_; lean_object* v___x_357_; lean_object* v___x_358_; lean_object* v___x_359_; lean_object* v___x_360_; lean_object* v___x_361_; lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v___x_364_; lean_object* v_fileName_365_; lean_object* v_fileMap_366_; lean_object* v_ref_367_; lean_object* v_cancelTk_x3f_368_; lean_object* v_a_370_; lean_object* v_a_377_; lean_object* v_currNamespace_379_; lean_object* v_openDecls_380_; lean_object* v___x_381_; lean_object* v___x_382_; lean_object* v___x_383_; lean_object* v___x_384_; lean_object* v___x_385_; lean_object* v___x_386_; uint16_t v___x_387_; uint8_t v___x_388_; lean_object* v___x_389_; lean_object* v___x_390_; lean_object* v___x_391_; lean_object* v___x_392_; lean_object* v___x_393_; lean_object* v___x_394_; lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v___x_397_; lean_object* v___x_398_; lean_object* v___x_399_; lean_object* v___y_401_; lean_object* v___y_402_; uint16_t v___y_403_; lean_object* v___y_404_; lean_object* v___y_405_; lean_object* v___y_498_; lean_object* v___y_499_; uint8_t v___y_500_; lean_object* v___y_501_; lean_object* v___y_502_; uint16_t v___y_503_; lean_object* v___y_525_; lean_object* v___y_526_; lean_object* v___y_527_; lean_object* v___y_528_; lean_object* v_fileName_538_; lean_object* v_fileMap_539_; lean_object* v_currNamespace_540_; lean_object* v_openDecls_541_; lean_object* v_initHeartbeats_542_; lean_object* v_maxHeartbeats_543_; lean_object* v_quotContext_544_; lean_object* v_currMacroScope_545_; lean_object* v_cancelTk_x3f_546_; lean_object* v_inheritedTraceOptions_547_; lean_object* v_currRecDepth_548_; lean_object* v_ref_549_; uint8_t v_suppressElabErrors_550_; uint8_t v_checkDeprecated_551_; uint8_t v_isRecordingDeps_552_; lean_object* v___x_557_; lean_object* v___x_558_; lean_object* v___x_559_; uint8_t v___y_561_; lean_object* v_env_582_; uint8_t v___x_583_; uint8_t v___x_584_; 
v___x_353_ = lean_box(1);
v___x_354_ = 0;
v___x_355_ = l_Lean_Environment_setExporting(v_env_344_, v___x_354_);
v___x_356_ = 1;
v___x_357_ = lean_obj_once(&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__2, &l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__2_once, _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__2);
v___x_358_ = lean_unsigned_to_nat(0u);
v___x_359_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__3));
v___x_360_ = lean_box(0);
v___x_361_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_361_, 0, v___x_357_);
lean_ctor_set(v___x_361_, 1, v___x_353_);
lean_ctor_set(v___x_361_, 2, v_lctx_346_);
lean_ctor_set(v___x_361_, 3, v___x_359_);
lean_ctor_set(v___x_361_, 4, v___x_360_);
lean_ctor_set(v___x_361_, 5, v___x_358_);
lean_ctor_set(v___x_361_, 6, v___x_360_);
lean_ctor_set_uint8(v___x_361_, sizeof(void*)*7, v___x_354_);
lean_ctor_set_uint8(v___x_361_, sizeof(void*)*7 + 1, v___x_354_);
lean_ctor_set_uint8(v___x_361_, sizeof(void*)*7 + 2, v___x_354_);
lean_ctor_set_uint8(v___x_361_, sizeof(void*)*7 + 3, v___x_356_);
v___x_362_ = lean_obj_once(&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__9, &l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__9_once, _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__9);
v___x_363_ = lean_obj_once(&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__11, &l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__11_once, _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__11);
v___x_364_ = lean_obj_once(&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__12, &l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__12_once, _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__12);
v_fileName_365_ = lean_ctor_get(v_a_350_, 0);
v_fileMap_366_ = lean_ctor_get(v_a_350_, 1);
v_ref_367_ = lean_ctor_get(v_a_350_, 7);
v_cancelTk_x3f_368_ = lean_ctor_get(v_a_350_, 9);
v_currNamespace_379_ = lean_ctor_get(v_namingCtx_348_, 0);
lean_inc(v_currNamespace_379_);
v_openDecls_380_ = lean_ctor_get(v_namingCtx_348_, 1);
lean_inc(v_openDecls_380_);
lean_dec_ref(v_namingCtx_348_);
v___x_381_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_381_, 0, v_mctx_345_);
lean_ctor_set(v___x_381_, 1, v___x_362_);
lean_ctor_set(v___x_381_, 2, v___x_353_);
lean_ctor_set(v___x_381_, 3, v___x_363_);
lean_ctor_set(v___x_381_, 4, v___x_364_);
v___x_382_ = l_Lean_Options_empty;
v___x_383_ = lean_obj_once(&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__13, &l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__13_once, _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__13);
v___x_384_ = lean_box(0);
v___x_385_ = l_Lean_firstFrontendMacroScope;
v___x_386_ = lean_box(0);
v___x_387_ = lean_uint16_once(&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__14, &l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__14_once, _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__14);
v___x_388_ = 0;
v___x_389_ = lean_obj_once(&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__15, &l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__15_once, _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__15);
v___x_390_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__18));
v___x_391_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__19));
v___x_392_ = lean_obj_once(&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__20, &l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__20_once, _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__20);
v___x_393_ = lean_obj_once(&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__21, &l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__21_once, _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__21);
v___x_394_ = lean_obj_once(&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__22, &l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__22_once, _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__22);
v___x_395_ = lean_obj_once(&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__23, &l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__23_once, _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__23);
v___x_396_ = lean_obj_once(&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__24, &l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__24_once, _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__24);
v___x_397_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_397_, 0, v___x_355_);
lean_ctor_set(v___x_397_, 1, v___x_389_);
lean_ctor_set(v___x_397_, 2, v___x_390_);
lean_ctor_set(v___x_397_, 3, v___x_391_);
lean_ctor_set(v___x_397_, 4, v___x_392_);
lean_ctor_set(v___x_397_, 5, v___x_393_);
lean_ctor_set(v___x_397_, 6, v___x_394_);
lean_ctor_set(v___x_397_, 7, v___x_395_);
lean_ctor_set(v___x_397_, 8, v___x_396_);
lean_ctor_set(v___x_397_, 9, v___x_359_);
v___x_398_ = lean_io_get_num_heartbeats();
v___x_399_ = lean_st_mk_ref(v___x_397_);
v___x_557_ = l_Lean_inheritedTraceOptions;
v___x_558_ = lean_st_ref_get(v___x_557_);
v___x_559_ = lean_st_ref_get(v___x_399_);
v_env_582_ = lean_ctor_get(v___x_559_, 0);
lean_inc_ref(v_env_582_);
lean_dec(v___x_559_);
v___x_583_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_582_);
lean_dec_ref(v_env_582_);
v___x_584_ = lean_uint8_once(&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__30, &l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__30_once, _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__30);
if (v___x_584_ == 0)
{
if (v___x_583_ == 0)
{
v___y_561_ = v___x_356_;
goto v___jp_560_;
}
else
{
v_fileName_538_ = v_fileName_365_;
v_fileMap_539_ = v_fileMap_366_;
v_currNamespace_540_ = v_currNamespace_379_;
v_openDecls_541_ = v_openDecls_380_;
v_initHeartbeats_542_ = v___x_398_;
v_maxHeartbeats_543_ = v___x_383_;
v_quotContext_544_ = v___x_384_;
v_currMacroScope_545_ = v___x_385_;
v_cancelTk_x3f_546_ = v_cancelTk_x3f_368_;
v_inheritedTraceOptions_547_ = v___x_558_;
v_currRecDepth_548_ = v___x_358_;
v_ref_549_ = v___x_386_;
v_suppressElabErrors_550_ = v___x_354_;
v_checkDeprecated_551_ = v___x_388_;
v_isRecordingDeps_552_ = v___x_354_;
goto v___jp_537_;
}
}
else
{
if (v___x_583_ == 0)
{
v_fileName_538_ = v_fileName_365_;
v_fileMap_539_ = v_fileMap_366_;
v_currNamespace_540_ = v_currNamespace_379_;
v_openDecls_541_ = v_openDecls_380_;
v_initHeartbeats_542_ = v___x_398_;
v_maxHeartbeats_543_ = v___x_383_;
v_quotContext_544_ = v___x_384_;
v_currMacroScope_545_ = v___x_385_;
v_cancelTk_x3f_546_ = v_cancelTk_x3f_368_;
v_inheritedTraceOptions_547_ = v___x_558_;
v_currRecDepth_548_ = v___x_358_;
v_ref_549_ = v___x_386_;
v_suppressElabErrors_550_ = v___x_354_;
v_checkDeprecated_551_ = v___x_388_;
v_isRecordingDeps_552_ = v___x_354_;
goto v___jp_537_;
}
else
{
v___y_561_ = v___x_354_;
goto v___jp_560_;
}
}
v___jp_369_:
{
lean_object* v___x_371_; lean_object* v___x_372_; lean_object* v___x_373_; lean_object* v___x_374_; uint8_t v_tag_375_; 
v___x_371_ = lean_io_error_to_string(v_a_370_);
v___x_372_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_372_, 0, v___x_371_);
v___x_373_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_373_, 0, v___x_372_);
lean_inc(v_ref_367_);
v___x_374_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_374_, 0, v_ref_367_);
lean_ctor_set(v___x_374_, 1, v___x_373_);
v_tag_375_ = 1;
struct lean_results_1 _res = {v___x_374_, v_tag_375_};
return _res;
}
v___jp_376_:
{
lean_object* v___x_378_; 
v___x_378_ = lean_mk_io_user_error(v_a_377_);
v_a_370_ = v___x_378_;
goto v___jp_369_;
}
v___jp_400_:
{
lean_object* v_toCold_406_; lean_object* v_currRecDepth_407_; lean_object* v_ref_408_; uint8_t v_suppressElabErrors_409_; uint8_t v_checkDeprecated_410_; uint8_t v_isRecordingDeps_411_; lean_object* v___x_413_; uint8_t v_isShared_414_; uint8_t v_isSharedCheck_496_; 
v_toCold_406_ = lean_ctor_get(v___y_404_, 0);
v_currRecDepth_407_ = lean_ctor_get(v___y_404_, 1);
v_ref_408_ = lean_ctor_get(v___y_404_, 2);
v_suppressElabErrors_409_ = lean_ctor_get_uint8(v___y_404_, sizeof(void*)*3 + 2);
v_checkDeprecated_410_ = lean_ctor_get_uint8(v___y_404_, sizeof(void*)*3 + 3);
v_isRecordingDeps_411_ = lean_ctor_get_uint8(v___y_404_, sizeof(void*)*3 + 4);
v_isSharedCheck_496_ = !lean_is_exclusive(v___y_404_);
if (v_isSharedCheck_496_ == 0)
{
v___x_413_ = v___y_404_;
v_isShared_414_ = v_isSharedCheck_496_;
goto v_resetjp_412_;
}
else
{
lean_inc(v_ref_408_);
lean_inc(v_currRecDepth_407_);
lean_inc(v_toCold_406_);
lean_dec(v___y_404_);
v___x_413_ = lean_box(0);
v_isShared_414_ = v_isSharedCheck_496_;
goto v_resetjp_412_;
}
v_resetjp_412_:
{
lean_object* v_fileName_415_; lean_object* v_fileMap_416_; lean_object* v_currNamespace_417_; lean_object* v_openDecls_418_; lean_object* v_initHeartbeats_419_; lean_object* v_maxHeartbeats_420_; lean_object* v_quotContext_421_; lean_object* v_currMacroScope_422_; lean_object* v_cancelTk_x3f_423_; lean_object* v_inheritedTraceOptions_424_; lean_object* v___x_426_; uint8_t v_isShared_427_; uint8_t v_isSharedCheck_493_; 
v_fileName_415_ = lean_ctor_get(v_toCold_406_, 0);
v_fileMap_416_ = lean_ctor_get(v_toCold_406_, 1);
v_currNamespace_417_ = lean_ctor_get(v_toCold_406_, 4);
v_openDecls_418_ = lean_ctor_get(v_toCold_406_, 5);
v_initHeartbeats_419_ = lean_ctor_get(v_toCold_406_, 6);
v_maxHeartbeats_420_ = lean_ctor_get(v_toCold_406_, 7);
v_quotContext_421_ = lean_ctor_get(v_toCold_406_, 8);
v_currMacroScope_422_ = lean_ctor_get(v_toCold_406_, 9);
v_cancelTk_x3f_423_ = lean_ctor_get(v_toCold_406_, 10);
v_inheritedTraceOptions_424_ = lean_ctor_get(v_toCold_406_, 11);
v_isSharedCheck_493_ = !lean_is_exclusive(v_toCold_406_);
if (v_isSharedCheck_493_ == 0)
{
lean_object* v_unused_494_; lean_object* v_unused_495_; 
v_unused_494_ = lean_ctor_get(v_toCold_406_, 3);
lean_dec(v_unused_494_);
v_unused_495_ = lean_ctor_get(v_toCold_406_, 2);
lean_dec(v_unused_495_);
v___x_426_ = v_toCold_406_;
v_isShared_427_ = v_isSharedCheck_493_;
goto v_resetjp_425_;
}
else
{
lean_inc(v_inheritedTraceOptions_424_);
lean_inc(v_cancelTk_x3f_423_);
lean_inc(v_currMacroScope_422_);
lean_inc(v_quotContext_421_);
lean_inc(v_maxHeartbeats_420_);
lean_inc(v_initHeartbeats_419_);
lean_inc(v_openDecls_418_);
lean_inc(v_currNamespace_417_);
lean_inc(v_fileMap_416_);
lean_inc(v_fileName_415_);
lean_dec(v_toCold_406_);
v___x_426_ = lean_box(0);
v_isShared_427_ = v_isSharedCheck_493_;
goto v_resetjp_425_;
}
v_resetjp_425_:
{
lean_object* v___x_428_; lean_object* v___x_430_; 
v___x_428_ = l_Lean_Option_get___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__2(v___y_402_, v___y_401_);
if (v_isShared_427_ == 0)
{
lean_ctor_set(v___x_426_, 3, v___x_428_);
lean_ctor_set(v___x_426_, 2, v___y_402_);
v___x_430_ = v___x_426_;
goto v_reusejp_429_;
}
else
{
lean_object* v_reuseFailAlloc_492_; 
v_reuseFailAlloc_492_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_492_, 0, v_fileName_415_);
lean_ctor_set(v_reuseFailAlloc_492_, 1, v_fileMap_416_);
lean_ctor_set(v_reuseFailAlloc_492_, 2, v___y_402_);
lean_ctor_set(v_reuseFailAlloc_492_, 3, v___x_428_);
lean_ctor_set(v_reuseFailAlloc_492_, 4, v_currNamespace_417_);
lean_ctor_set(v_reuseFailAlloc_492_, 5, v_openDecls_418_);
lean_ctor_set(v_reuseFailAlloc_492_, 6, v_initHeartbeats_419_);
lean_ctor_set(v_reuseFailAlloc_492_, 7, v_maxHeartbeats_420_);
lean_ctor_set(v_reuseFailAlloc_492_, 8, v_quotContext_421_);
lean_ctor_set(v_reuseFailAlloc_492_, 9, v_currMacroScope_422_);
lean_ctor_set(v_reuseFailAlloc_492_, 10, v_cancelTk_x3f_423_);
lean_ctor_set(v_reuseFailAlloc_492_, 11, v_inheritedTraceOptions_424_);
v___x_430_ = v_reuseFailAlloc_492_;
goto v_reusejp_429_;
}
v_reusejp_429_:
{
lean_object* v___x_432_; 
if (v_isShared_414_ == 0)
{
lean_ctor_set(v___x_413_, 0, v___x_430_);
v___x_432_ = v___x_413_;
goto v_reusejp_431_;
}
else
{
lean_object* v_reuseFailAlloc_491_; 
v_reuseFailAlloc_491_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_491_, 0, v___x_430_);
lean_ctor_set(v_reuseFailAlloc_491_, 1, v_currRecDepth_407_);
lean_ctor_set(v_reuseFailAlloc_491_, 2, v_ref_408_);
lean_ctor_set_uint8(v_reuseFailAlloc_491_, sizeof(void*)*3 + 2, v_suppressElabErrors_409_);
lean_ctor_set_uint8(v_reuseFailAlloc_491_, sizeof(void*)*3 + 3, v_checkDeprecated_410_);
lean_ctor_set_uint8(v_reuseFailAlloc_491_, sizeof(void*)*3 + 4, v_isRecordingDeps_411_);
v___x_432_ = v_reuseFailAlloc_491_;
goto v_reusejp_431_;
}
v_reusejp_431_:
{
lean_object* v___x_433_; lean_object* v___x_434_; 
lean_ctor_set_uint16(v___x_432_, sizeof(void*)*3, v___y_403_);
v___x_433_ = lean_st_mk_ref(v___x_381_);
lean_inc(v___x_433_);
v___x_434_ = lean_apply_5(v_x_349_, v___x_361_, v___x_433_, v___x_432_, v___y_405_, lean_box(0));
if (lean_ptr_tag(v___x_434_) == 0)
{
lean_object* v_a_435_; lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v_traceState_439_; lean_object* v_traceState_440_; lean_object* v_env_441_; lean_object* v_messages_442_; lean_object* v_scopes_443_; lean_object* v_usedQuotCtxts_444_; lean_object* v_nextMacroScope_445_; lean_object* v_maxRecDepth_446_; lean_object* v_ngen_447_; lean_object* v_auxDeclNGen_448_; lean_object* v_infoState_449_; lean_object* v_snapshotTasks_450_; lean_object* v_prevLinterStates_451_; lean_object* v_codeQualityEntryTasks_452_; lean_object* v___x_454_; uint8_t v_isShared_455_; uint8_t v_isSharedCheck_474_; 
v_a_435_ = lean_ctor_get(v___x_434_, 0);
lean_inc(v_a_435_);
lean_dec_ref_known(v___x_434_, 1);
v___x_436_ = lean_st_ref_get(v___x_433_);
lean_dec(v___x_433_);
lean_dec(v___x_436_);
v___x_437_ = lean_st_ref_get(v___x_399_);
lean_dec(v___x_399_);
v___x_438_ = lean_st_ref_take(v_a_351_);
v_traceState_439_ = lean_ctor_get(v___x_438_, 9);
lean_inc_ref(v_traceState_439_);
v_traceState_440_ = lean_ctor_get(v___x_437_, 4);
lean_inc_ref(v_traceState_440_);
v_env_441_ = lean_ctor_get(v___x_438_, 0);
v_messages_442_ = lean_ctor_get(v___x_438_, 1);
v_scopes_443_ = lean_ctor_get(v___x_438_, 2);
v_usedQuotCtxts_444_ = lean_ctor_get(v___x_438_, 3);
v_nextMacroScope_445_ = lean_ctor_get(v___x_438_, 4);
v_maxRecDepth_446_ = lean_ctor_get(v___x_438_, 5);
v_ngen_447_ = lean_ctor_get(v___x_438_, 6);
v_auxDeclNGen_448_ = lean_ctor_get(v___x_438_, 7);
v_infoState_449_ = lean_ctor_get(v___x_438_, 8);
v_snapshotTasks_450_ = lean_ctor_get(v___x_438_, 10);
v_prevLinterStates_451_ = lean_ctor_get(v___x_438_, 11);
v_codeQualityEntryTasks_452_ = lean_ctor_get(v___x_438_, 12);
v_isSharedCheck_474_ = !lean_is_exclusive(v___x_438_);
if (v_isSharedCheck_474_ == 0)
{
lean_object* v_unused_475_; 
v_unused_475_ = lean_ctor_get(v___x_438_, 9);
lean_dec(v_unused_475_);
v___x_454_ = v___x_438_;
v_isShared_455_ = v_isSharedCheck_474_;
goto v_resetjp_453_;
}
else
{
lean_inc(v_codeQualityEntryTasks_452_);
lean_inc(v_prevLinterStates_451_);
lean_inc(v_snapshotTasks_450_);
lean_inc(v_infoState_449_);
lean_inc(v_auxDeclNGen_448_);
lean_inc(v_ngen_447_);
lean_inc(v_maxRecDepth_446_);
lean_inc(v_nextMacroScope_445_);
lean_inc(v_usedQuotCtxts_444_);
lean_inc(v_scopes_443_);
lean_inc(v_messages_442_);
lean_inc(v_env_441_);
lean_dec(v___x_438_);
v___x_454_ = lean_box(0);
v_isShared_455_ = v_isSharedCheck_474_;
goto v_resetjp_453_;
}
v_resetjp_453_:
{
lean_object* v_messages_456_; uint64_t v_tid_457_; lean_object* v_traces_458_; lean_object* v_traces_459_; lean_object* v___x_461_; uint8_t v_isShared_462_; uint8_t v_isSharedCheck_473_; 
v_messages_456_ = lean_ctor_get(v___x_437_, 7);
lean_inc_ref(v_messages_456_);
lean_dec(v___x_437_);
v_tid_457_ = lean_ctor_get_uint64(v_traceState_439_, sizeof(void*)*1);
v_traces_458_ = lean_ctor_get(v_traceState_439_, 0);
lean_inc_ref(v_traces_458_);
lean_dec_ref(v_traceState_439_);
v_traces_459_ = lean_ctor_get(v_traceState_440_, 0);
v_isSharedCheck_473_ = !lean_is_exclusive(v_traceState_440_);
if (v_isSharedCheck_473_ == 0)
{
v___x_461_ = v_traceState_440_;
v_isShared_462_ = v_isSharedCheck_473_;
goto v_resetjp_460_;
}
else
{
lean_inc(v_traces_459_);
lean_dec(v_traceState_440_);
v___x_461_ = lean_box(0);
v_isShared_462_ = v_isSharedCheck_473_;
goto v_resetjp_460_;
}
v_resetjp_460_:
{
lean_object* v___x_463_; lean_object* v___x_464_; lean_object* v___x_466_; 
v___x_463_ = l_Lean_MessageLog_append(v_messages_442_, v_messages_456_);
v___x_464_ = l_Lean_PersistentArray_append___redArg(v_traces_458_, v_traces_459_);
lean_dec_ref(v_traces_459_);
if (v_isShared_462_ == 0)
{
lean_ctor_set(v___x_461_, 0, v___x_464_);
v___x_466_ = v___x_461_;
goto v_reusejp_465_;
}
else
{
lean_object* v_reuseFailAlloc_472_; 
v_reuseFailAlloc_472_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_472_, 0, v___x_464_);
v___x_466_ = v_reuseFailAlloc_472_;
goto v_reusejp_465_;
}
v_reusejp_465_:
{
lean_object* v___x_468_; 
lean_ctor_set_uint64(v___x_466_, sizeof(void*)*1, v_tid_457_);
if (v_isShared_455_ == 0)
{
lean_ctor_set(v___x_454_, 9, v___x_466_);
lean_ctor_set(v___x_454_, 1, v___x_463_);
v___x_468_ = v___x_454_;
goto v_reusejp_467_;
}
else
{
lean_object* v_reuseFailAlloc_471_; 
v_reuseFailAlloc_471_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_471_, 0, v_env_441_);
lean_ctor_set(v_reuseFailAlloc_471_, 1, v___x_463_);
lean_ctor_set(v_reuseFailAlloc_471_, 2, v_scopes_443_);
lean_ctor_set(v_reuseFailAlloc_471_, 3, v_usedQuotCtxts_444_);
lean_ctor_set(v_reuseFailAlloc_471_, 4, v_nextMacroScope_445_);
lean_ctor_set(v_reuseFailAlloc_471_, 5, v_maxRecDepth_446_);
lean_ctor_set(v_reuseFailAlloc_471_, 6, v_ngen_447_);
lean_ctor_set(v_reuseFailAlloc_471_, 7, v_auxDeclNGen_448_);
lean_ctor_set(v_reuseFailAlloc_471_, 8, v_infoState_449_);
lean_ctor_set(v_reuseFailAlloc_471_, 9, v___x_466_);
lean_ctor_set(v_reuseFailAlloc_471_, 10, v_snapshotTasks_450_);
lean_ctor_set(v_reuseFailAlloc_471_, 11, v_prevLinterStates_451_);
lean_ctor_set(v_reuseFailAlloc_471_, 12, v_codeQualityEntryTasks_452_);
v___x_468_ = v_reuseFailAlloc_471_;
goto v_reusejp_467_;
}
v_reusejp_467_:
{
lean_object* v___x_469_; uint8_t v_tag_470_; 
v___x_469_ = lean_st_ref_put(v_a_351_, v___x_468_);
v_tag_470_ = 0;
struct lean_results_1 _res = {v_a_435_, v_tag_470_};
return _res;
}
}
}
}
}
else
{
lean_object* v_a_476_; 
lean_dec(v___x_433_);
lean_dec(v___x_399_);
v_a_476_ = lean_ctor_get(v___x_434_, 0);
lean_inc(v_a_476_);
lean_dec_ref_known(v___x_434_, 1);
if (lean_obj_tag(v_a_476_) == 0)
{
lean_object* v_msg_477_; lean_object* v___x_478_; lean_object* v___x_479_; 
v_msg_477_ = lean_ctor_get(v_a_476_, 1);
lean_inc_ref(v_msg_477_);
lean_dec_ref_known(v_a_476_, 2);
v___x_478_ = l_Lean_MessageData_toString(v_msg_477_);
v___x_479_ = lean_mk_io_user_error(v___x_478_);
v_a_370_ = v___x_479_;
goto v___jp_369_;
}
else
{
lean_object* v_id_480_; lean_object* v___y_481_; uint8_t v___y_482_; 
v_id_480_ = lean_ctor_get(v_a_476_, 0);
lean_inc(v_id_480_);
lean_dec_ref_known(v_a_476_, 2);
{
struct lean_results_1 _res = l_Lean_InternalExceptionId_getName(v_id_480_);
v___y_481_ = _res.v0;
v___y_482_ = _res.v1;
}
if (v___y_482_ == 0)
{
lean_object* v___x_483_; lean_object* v___x_484_; lean_object* v___x_485_; 
lean_dec(v_id_480_);
v___x_483_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__25));
v___x_484_ = l_Lean_Name_toString(v___y_481_, v___x_356_);
v___x_485_ = lean_string_append(v___x_483_, v___x_484_);
lean_dec_ref(v___x_484_);
v_a_377_ = v___x_485_;
goto v___jp_376_;
}
else
{
lean_object* v___x_486_; lean_object* v___x_487_; lean_object* v___x_488_; lean_object* v___x_489_; lean_object* v___x_490_; 
lean_dec(v___y_481_);
v___x_486_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__26));
v___x_487_ = l_Nat_reprFast(v_id_480_);
lean_dec(v_id_480_);
v___x_488_ = lean_string_append(v___x_486_, v___x_487_);
lean_dec_ref(v___x_487_);
v___x_489_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__27));
v___x_490_ = lean_string_append(v___x_488_, v___x_489_);
v_a_377_ = v___x_490_;
goto v___jp_376_;
}
}
}
}
}
}
}
}
v___jp_497_:
{
lean_object* v___x_504_; lean_object* v_env_505_; lean_object* v_nextMacroScope_506_; lean_object* v_ngen_507_; lean_object* v_auxDeclNGen_508_; lean_object* v_traceState_509_; lean_object* v_recordedDeps_510_; lean_object* v_messages_511_; lean_object* v_infoState_512_; lean_object* v_snapshotTasks_513_; lean_object* v___x_515_; uint8_t v_isShared_516_; uint8_t v_isSharedCheck_522_; 
v___x_504_ = lean_st_ref_take(v___y_499_);
v_env_505_ = lean_ctor_get(v___x_504_, 0);
v_nextMacroScope_506_ = lean_ctor_get(v___x_504_, 1);
v_ngen_507_ = lean_ctor_get(v___x_504_, 2);
v_auxDeclNGen_508_ = lean_ctor_get(v___x_504_, 3);
v_traceState_509_ = lean_ctor_get(v___x_504_, 4);
v_recordedDeps_510_ = lean_ctor_get(v___x_504_, 6);
v_messages_511_ = lean_ctor_get(v___x_504_, 7);
v_infoState_512_ = lean_ctor_get(v___x_504_, 8);
v_snapshotTasks_513_ = lean_ctor_get(v___x_504_, 9);
v_isSharedCheck_522_ = !lean_is_exclusive(v___x_504_);
if (v_isSharedCheck_522_ == 0)
{
lean_object* v_unused_523_; 
v_unused_523_ = lean_ctor_get(v___x_504_, 5);
lean_dec(v_unused_523_);
v___x_515_ = v___x_504_;
v_isShared_516_ = v_isSharedCheck_522_;
goto v_resetjp_514_;
}
else
{
lean_inc(v_snapshotTasks_513_);
lean_inc(v_infoState_512_);
lean_inc(v_messages_511_);
lean_inc(v_recordedDeps_510_);
lean_inc(v_traceState_509_);
lean_inc(v_auxDeclNGen_508_);
lean_inc(v_ngen_507_);
lean_inc(v_nextMacroScope_506_);
lean_inc(v_env_505_);
lean_dec(v___x_504_);
v___x_515_ = lean_box(0);
v_isShared_516_ = v_isSharedCheck_522_;
goto v_resetjp_514_;
}
v_resetjp_514_:
{
lean_object* v___x_517_; lean_object* v___x_519_; 
v___x_517_ = l_Lean_Kernel_enableDiag(v_env_505_, v___y_500_);
if (v_isShared_516_ == 0)
{
lean_ctor_set(v___x_515_, 5, v___x_393_);
lean_ctor_set(v___x_515_, 0, v___x_517_);
v___x_519_ = v___x_515_;
goto v_reusejp_518_;
}
else
{
lean_object* v_reuseFailAlloc_521_; 
v_reuseFailAlloc_521_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_521_, 0, v___x_517_);
lean_ctor_set(v_reuseFailAlloc_521_, 1, v_nextMacroScope_506_);
lean_ctor_set(v_reuseFailAlloc_521_, 2, v_ngen_507_);
lean_ctor_set(v_reuseFailAlloc_521_, 3, v_auxDeclNGen_508_);
lean_ctor_set(v_reuseFailAlloc_521_, 4, v_traceState_509_);
lean_ctor_set(v_reuseFailAlloc_521_, 5, v___x_393_);
lean_ctor_set(v_reuseFailAlloc_521_, 6, v_recordedDeps_510_);
lean_ctor_set(v_reuseFailAlloc_521_, 7, v_messages_511_);
lean_ctor_set(v_reuseFailAlloc_521_, 8, v_infoState_512_);
lean_ctor_set(v_reuseFailAlloc_521_, 9, v_snapshotTasks_513_);
v___x_519_ = v_reuseFailAlloc_521_;
goto v_reusejp_518_;
}
v_reusejp_518_:
{
lean_object* v___x_520_; 
v___x_520_ = lean_st_ref_put(v___y_499_, v___x_519_);
v___y_401_ = v___y_501_;
v___y_402_ = v___y_502_;
v___y_403_ = v___y_503_;
v___y_404_ = v___y_498_;
v___y_405_ = v___y_499_;
goto v___jp_400_;
}
}
}
v___jp_524_:
{
uint16_t v___x_529_; lean_object* v___x_530_; lean_object* v_env_531_; uint8_t v___x_532_; uint16_t v___x_533_; uint16_t v___x_534_; uint16_t v___x_535_; uint8_t v___x_536_; 
v___x_529_ = l_Lean_OptionFlags_ofOptions(v___y_528_);
v___x_530_ = lean_st_ref_get(v___y_526_);
v_env_531_ = lean_ctor_get(v___x_530_, 0);
lean_inc_ref(v_env_531_);
lean_dec(v___x_530_);
v___x_532_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_531_);
lean_dec_ref(v_env_531_);
v___x_533_ = 512;
v___x_534_ = lean_uint16_land(v___x_529_, v___x_533_);
v___x_535_ = 0;
v___x_536_ = lean_uint16_dec_eq(v___x_534_, v___x_535_);
if (v___x_536_ == 0)
{
if (v___x_532_ == 0)
{
v___y_498_ = v___y_525_;
v___y_499_ = v___y_526_;
v___y_500_ = v___x_356_;
v___y_501_ = v___y_527_;
v___y_502_ = v___y_528_;
v___y_503_ = v___x_529_;
goto v___jp_497_;
}
else
{
v___y_401_ = v___y_527_;
v___y_402_ = v___y_528_;
v___y_403_ = v___x_529_;
v___y_404_ = v___y_525_;
v___y_405_ = v___y_526_;
goto v___jp_400_;
}
}
else
{
if (v___x_532_ == 0)
{
v___y_401_ = v___y_527_;
v___y_402_ = v___y_528_;
v___y_403_ = v___x_529_;
v___y_404_ = v___y_525_;
v___y_405_ = v___y_526_;
goto v___jp_400_;
}
else
{
v___y_498_ = v___y_525_;
v___y_499_ = v___y_526_;
v___y_500_ = v___x_354_;
v___y_501_ = v___y_527_;
v___y_502_ = v___y_528_;
v___y_503_ = v___x_529_;
goto v___jp_497_;
}
}
}
v___jp_537_:
{
lean_object* v___x_553_; lean_object* v___x_554_; lean_object* v___x_555_; lean_object* v___x_556_; 
v___x_553_ = l_Lean_maxRecDepth;
v___x_554_ = lean_obj_once(&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__28, &l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__28_once, _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__28);
lean_inc(v_cancelTk_x3f_546_);
lean_inc(v_currMacroScope_545_);
lean_inc(v_quotContext_544_);
lean_inc(v_maxHeartbeats_543_);
lean_inc_ref(v_fileMap_539_);
lean_inc_ref(v_fileName_538_);
v___x_555_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_555_, 0, v_fileName_538_);
lean_ctor_set(v___x_555_, 1, v_fileMap_539_);
lean_ctor_set(v___x_555_, 2, v___x_382_);
lean_ctor_set(v___x_555_, 3, v___x_554_);
lean_ctor_set(v___x_555_, 4, v_currNamespace_540_);
lean_ctor_set(v___x_555_, 5, v_openDecls_541_);
lean_ctor_set(v___x_555_, 6, v_initHeartbeats_542_);
lean_ctor_set(v___x_555_, 7, v_maxHeartbeats_543_);
lean_ctor_set(v___x_555_, 8, v_quotContext_544_);
lean_ctor_set(v___x_555_, 9, v_currMacroScope_545_);
lean_ctor_set(v___x_555_, 10, v_cancelTk_x3f_546_);
lean_ctor_set(v___x_555_, 11, v_inheritedTraceOptions_547_);
lean_inc(v_ref_549_);
v___x_556_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_556_, 0, v___x_555_);
lean_ctor_set(v___x_556_, 1, v_currRecDepth_548_);
lean_ctor_set(v___x_556_, 2, v_ref_549_);
lean_ctor_set_uint16(v___x_556_, sizeof(void*)*3, v___x_387_);
lean_ctor_set_uint8(v___x_556_, sizeof(void*)*3 + 2, v_suppressElabErrors_550_);
lean_ctor_set_uint8(v___x_556_, sizeof(void*)*3 + 3, v_checkDeprecated_551_);
lean_ctor_set_uint8(v___x_556_, sizeof(void*)*3 + 4, v_isRecordingDeps_552_);
lean_inc(v___x_399_);
v___y_525_ = v___x_556_;
v___y_526_ = v___x_399_;
v___y_527_ = v___x_553_;
v___y_528_ = v_opts_347_;
goto v___jp_524_;
}
v___jp_560_:
{
lean_object* v___x_562_; lean_object* v_env_563_; lean_object* v_nextMacroScope_564_; lean_object* v_ngen_565_; lean_object* v_auxDeclNGen_566_; lean_object* v_traceState_567_; lean_object* v_recordedDeps_568_; lean_object* v_messages_569_; lean_object* v_infoState_570_; lean_object* v_snapshotTasks_571_; lean_object* v___x_573_; uint8_t v_isShared_574_; uint8_t v_isSharedCheck_580_; 
v___x_562_ = lean_st_ref_take(v___x_399_);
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
lean_ctor_set(v___x_573_, 5, v___x_393_);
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
lean_ctor_set(v_reuseFailAlloc_579_, 5, v___x_393_);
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
v___x_578_ = lean_st_ref_put(v___x_399_, v___x_577_);
v_fileName_538_ = v_fileName_365_;
v_fileMap_539_ = v_fileMap_366_;
v_currNamespace_540_ = v_currNamespace_379_;
v_openDecls_541_ = v_openDecls_380_;
v_initHeartbeats_542_ = v___x_398_;
v_maxHeartbeats_543_ = v___x_383_;
v_quotContext_544_ = v___x_384_;
v_currMacroScope_545_ = v___x_385_;
v_cancelTk_x3f_546_ = v_cancelTk_x3f_368_;
v_inheritedTraceOptions_547_ = v___x_558_;
v_currRecDepth_548_ = v___x_358_;
v_ref_549_ = v___x_386_;
v_suppressElabErrors_550_ = v___x_354_;
v_checkDeprecated_551_ = v___x_388_;
v_isRecordingDeps_552_ = v___x_354_;
goto v___jp_537_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___boxed(lean_object* v_env_585_, lean_object* v_mctx_586_, lean_object* v_lctx_587_, lean_object* v_opts_588_, lean_object* v_namingCtx_589_, lean_object* v_x_590_, lean_object* v_a_591_, lean_object* v_a_592_, lean_object* v_a_593_){
_start:
{
lean_object* v_res_594_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg(v_env_585_, v_mctx_586_, v_lctx_587_, v_opts_588_, v_namingCtx_589_, v_x_590_, v_a_591_, v_a_592_);
v_res_594_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_594_, 0, _res.v0);
}
lean_dec(v_a_592_);
lean_dec_ref(v_a_591_);
return v_res_594_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope(lean_object* v_00_u03b1_595_, lean_object* v_env_596_, lean_object* v_mctx_597_, lean_object* v_lctx_598_, lean_object* v_opts_599_, lean_object* v_namingCtx_600_, lean_object* v_x_601_, lean_object* v_a_602_, lean_object* v_a_603_){
_start:
{
return l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg(v_env_596_, v_mctx_597_, v_lctx_598_, v_opts_599_, v_namingCtx_600_, v_x_601_, v_a_602_, v_a_603_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___boxed(lean_object* v_00_u03b1_607_, lean_object* v_env_608_, lean_object* v_mctx_609_, lean_object* v_lctx_610_, lean_object* v_opts_611_, lean_object* v_namingCtx_612_, lean_object* v_x_613_, lean_object* v_a_614_, lean_object* v_a_615_, lean_object* v_a_616_){
_start:
{
lean_object* v_res_617_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope(v_00_u03b1_607_, v_env_608_, v_mctx_609_, v_lctx_610_, v_opts_611_, v_namingCtx_612_, v_x_613_, v_a_614_, v_a_615_);
v_res_617_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_617_, 0, _res.v0);
}
lean_dec(v_a_615_);
lean_dec_ref(v_a_614_);
return v_res_617_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__0_spec__0(lean_object* v_00_u03b2_618_){
_start:
{
lean_object* v___x_619_; 
v___x_619_ = lean_obj_once(&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__4, &l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__4_once, _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__4);
return v___x_619_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__0___redArg(){
_start:
{
lean_object* v___x_621_; 
v___x_621_ = lean_obj_once(&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__4, &l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__4_once, _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__4);
return v___x_621_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__0___redArg___boxed(lean_object* v___dummy_622_){
_start:
{
lean_object* v_res_623_; 
v_res_623_ = l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__0___redArg();
return v_res_623_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__0(lean_object* v_00_u03b2_624_){
_start:
{
lean_object* v___x_625_; 
v___x_625_ = lean_obj_once(&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__4, &l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__4_once, _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg___closed__4);
return v___x_625_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_isSorryTactic(lean_object* v_stx_629_){
_start:
{
lean_object* v___x_630_; 
v___x_630_ = l_Lean_Syntax_getKind(v_stx_629_);
if (lean_obj_tag(v___x_630_) == 1)
{
lean_object* v_pre_631_; 
v_pre_631_ = lean_ctor_get(v___x_630_, 0);
lean_inc(v_pre_631_);
if (lean_obj_tag(v_pre_631_) == 1)
{
lean_object* v_pre_632_; 
v_pre_632_ = lean_ctor_get(v_pre_631_, 0);
lean_inc(v_pre_632_);
if (lean_obj_tag(v_pre_632_) == 1)
{
lean_object* v_pre_633_; 
v_pre_633_ = lean_ctor_get(v_pre_632_, 0);
lean_inc(v_pre_633_);
if (lean_obj_tag(v_pre_633_) == 1)
{
lean_object* v_pre_634_; 
v_pre_634_ = lean_ctor_get(v_pre_633_, 0);
if (lean_obj_tag(v_pre_634_) == 0)
{
lean_object* v_str_635_; lean_object* v_str_636_; lean_object* v_str_637_; lean_object* v_str_638_; lean_object* v___x_639_; uint8_t v___x_640_; 
v_str_635_ = lean_ctor_get(v___x_630_, 1);
lean_inc_ref(v_str_635_);
lean_dec_ref_known(v___x_630_, 2);
v_str_636_ = lean_ctor_get(v_pre_631_, 1);
lean_inc_ref(v_str_636_);
lean_dec_ref_known(v_pre_631_, 2);
v_str_637_ = lean_ctor_get(v_pre_632_, 1);
lean_inc_ref(v_str_637_);
lean_dec_ref_known(v_pre_632_, 2);
v_str_638_ = lean_ctor_get(v_pre_633_, 1);
lean_inc_ref(v_str_638_);
lean_dec_ref_known(v_pre_633_, 2);
v___x_639_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__7_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4_));
v___x_640_ = lean_string_dec_eq(v_str_638_, v___x_639_);
lean_dec_ref(v_str_638_);
if (v___x_640_ == 0)
{
lean_dec_ref(v_str_637_);
lean_dec_ref(v_str_636_);
lean_dec_ref(v_str_635_);
return v___x_640_;
}
else
{
lean_object* v___x_641_; uint8_t v___x_642_; 
v___x_641_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_isSorryTactic___closed__0));
v___x_642_ = lean_string_dec_eq(v_str_637_, v___x_641_);
lean_dec_ref(v_str_637_);
if (v___x_642_ == 0)
{
lean_dec_ref(v_str_636_);
lean_dec_ref(v_str_635_);
return v___x_642_;
}
else
{
lean_object* v___x_643_; uint8_t v___x_644_; 
v___x_643_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__11_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4_));
v___x_644_ = lean_string_dec_eq(v_str_636_, v___x_643_);
lean_dec_ref(v_str_636_);
if (v___x_644_ == 0)
{
lean_dec_ref(v_str_635_);
return v___x_644_;
}
else
{
lean_object* v___x_645_; uint8_t v___x_646_; 
v___x_645_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_isSorryTactic___closed__1));
v___x_646_ = lean_string_dec_eq(v_str_635_, v___x_645_);
if (v___x_646_ == 0)
{
lean_object* v___x_647_; uint8_t v___x_648_; 
v___x_647_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_isSorryTactic___closed__2));
v___x_648_ = lean_string_dec_eq(v_str_635_, v___x_647_);
lean_dec_ref(v_str_635_);
return v___x_648_;
}
else
{
lean_dec_ref(v_str_635_);
return v___x_646_;
}
}
}
}
}
else
{
uint8_t v___x_649_; 
lean_dec_ref_known(v_pre_633_, 2);
lean_dec_ref_known(v_pre_632_, 2);
lean_dec_ref_known(v_pre_631_, 2);
lean_dec_ref_known(v___x_630_, 2);
v___x_649_ = 0;
return v___x_649_;
}
}
else
{
uint8_t v___x_650_; 
lean_dec_ref_known(v_pre_632_, 2);
lean_dec(v_pre_633_);
lean_dec_ref_known(v_pre_631_, 2);
lean_dec_ref_known(v___x_630_, 2);
v___x_650_ = 0;
return v___x_650_;
}
}
else
{
uint8_t v___x_651_; 
lean_dec(v_pre_632_);
lean_dec_ref_known(v_pre_631_, 2);
lean_dec_ref_known(v___x_630_, 2);
v___x_651_ = 0;
return v___x_651_;
}
}
else
{
uint8_t v___x_652_; 
lean_dec_ref_known(v___x_630_, 2);
lean_dec(v_pre_631_);
v___x_652_ = 0;
return v___x_652_;
}
}
else
{
uint8_t v___x_653_; 
lean_dec(v___x_630_);
v___x_653_ = 0;
return v___x_653_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_isSorryTactic___boxed(lean_object* v_stx_654_){
_start:
{
uint8_t v_res_655_; lean_object* v_r_656_; 
v_res_655_ = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_isSorryTactic(v_stx_654_);
v_r_656_ = lean_box(v_res_655_);
return v_r_656_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_TriggerKind_ctorIdx___impl(lean_object* v_x_657_){
_start:
{
lean_object* v___x_658_; 
v___x_658_ = lean_obj_tag_nat(v_x_657_);
return v___x_658_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_TriggerKind_ctorIdx___impl___boxed(lean_object* v_x_659_){
_start:
{
lean_object* v_res_660_; 
v_res_660_ = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_TriggerKind_ctorIdx___impl(v_x_659_);
lean_dec(v_x_659_);
return v_res_660_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_TriggerKind_ctorElim___redArg(lean_object* v_t_661_, lean_object* v_k_662_){
_start:
{
if (!lean_is_scalar(v_t_661_))
{
lean_object* v_tacticSeq_663_; lean_object* v_insertPos_664_; lean_object* v___x_665_; 
v_tacticSeq_663_ = lean_ctor_get(v_t_661_, 0);
lean_inc(v_tacticSeq_663_);
v_insertPos_664_ = lean_ctor_get(v_t_661_, 1);
lean_inc(v_insertPos_664_);
lean_dec_ref_known(v_t_661_, 2);
v___x_665_ = lean_apply_2(v_k_662_, v_tacticSeq_663_, v_insertPos_664_);
return v___x_665_;
}
else
{
return v_k_662_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_TriggerKind_ctorElim(lean_object* v_motive_666_, lean_object* v_ctorIdx_667_, lean_object* v_t_668_, lean_object* v_h_669_, lean_object* v_k_670_){
_start:
{
lean_object* v___x_671_; 
v___x_671_ = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_TriggerKind_ctorElim___redArg(v_t_668_, v_k_670_);
return v___x_671_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_TriggerKind_ctorElim___boxed(lean_object* v_motive_672_, lean_object* v_ctorIdx_673_, lean_object* v_t_674_, lean_object* v_h_675_, lean_object* v_k_676_){
_start:
{
lean_object* v_res_677_; 
v_res_677_ = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_TriggerKind_ctorElim(v_motive_672_, v_ctorIdx_673_, v_t_674_, v_h_675_, v_k_676_);
lean_dec(v_ctorIdx_673_);
return v_res_677_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_TriggerKind_unsolvedGoal_elim___redArg(lean_object* v_t_678_, lean_object* v_unsolvedGoal_679_){
_start:
{
lean_object* v___x_680_; 
v___x_680_ = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_TriggerKind_ctorElim___redArg(v_t_678_, v_unsolvedGoal_679_);
return v___x_680_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_TriggerKind_unsolvedGoal_elim(lean_object* v_motive_681_, lean_object* v_t_682_, lean_object* v_h_683_, lean_object* v_unsolvedGoal_684_){
_start:
{
lean_object* v___x_685_; 
v___x_685_ = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_TriggerKind_ctorElim___redArg(v_t_682_, v_unsolvedGoal_684_);
return v___x_685_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_TriggerKind_sorryTactic_elim___redArg(lean_object* v_t_686_, lean_object* v_sorryTactic_687_){
_start:
{
lean_object* v___x_688_; 
v___x_688_ = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_TriggerKind_ctorElim___redArg(v_t_686_, v_sorryTactic_687_);
return v___x_688_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_TriggerKind_sorryTactic_elim(lean_object* v_motive_689_, lean_object* v_t_690_, lean_object* v_h_691_, lean_object* v_sorryTactic_692_){
_start:
{
lean_object* v___x_693_; 
v___x_693_ = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_TriggerKind_ctorElim___redArg(v_t_690_, v_sorryTactic_692_);
return v___x_693_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_computeAppendSep___boxed__const__1(void){
_start:
{
uint32_t v___x_697_; lean_object* v___x_698_; 
v___x_697_ = 32;
v___x_698_ = lean_box_uint32(v___x_697_);
return v___x_698_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_computeAppendSep(lean_object* v_tacticSeq_699_, lean_object* v_fileMap_700_){
_start:
{
uint8_t v___x_701_; lean_object* v___x_702_; 
v___x_701_ = 0;
v___x_702_ = l_Lean_Syntax_getPos_x3f(v_tacticSeq_699_, v___x_701_);
if (lean_obj_tag(v___x_702_) == 1)
{
lean_object* v_val_703_; lean_object* v___x_704_; 
v_val_703_ = lean_ctor_get(v___x_702_, 0);
lean_inc(v_val_703_);
lean_dec_ref_known(v___x_702_, 1);
v___x_704_ = l_Lean_Syntax_getTailPos_x3f(v_tacticSeq_699_, v___x_701_);
if (lean_obj_tag(v___x_704_) == 1)
{
lean_object* v_val_705_; lean_object* v_startPos_706_; lean_object* v_line_707_; lean_object* v_column_708_; lean_object* v_endPos_709_; lean_object* v_line_710_; uint8_t v___x_711_; 
v_val_705_ = lean_ctor_get(v___x_704_, 0);
lean_inc(v_val_705_);
lean_dec_ref_known(v___x_704_, 1);
lean_inc_ref(v_fileMap_700_);
v_startPos_706_ = l_Lean_FileMap_toPosition(v_fileMap_700_, v_val_703_);
lean_dec(v_val_703_);
v_line_707_ = lean_ctor_get(v_startPos_706_, 0);
lean_inc(v_line_707_);
v_column_708_ = lean_ctor_get(v_startPos_706_, 1);
lean_inc(v_column_708_);
lean_dec_ref(v_startPos_706_);
v_endPos_709_ = l_Lean_FileMap_toPosition(v_fileMap_700_, v_val_705_);
lean_dec(v_val_705_);
v_line_710_ = lean_ctor_get(v_endPos_709_, 0);
lean_inc(v_line_710_);
lean_dec_ref(v_endPos_709_);
v___x_711_ = lean_nat_dec_eq(v_line_707_, v_line_710_);
lean_dec(v_line_710_);
lean_dec(v_line_707_);
if (v___x_711_ == 0)
{
lean_object* v___x_712_; lean_object* v___x_713_; lean_object* v___x_714_; lean_object* v___x_715_; lean_object* v___x_716_; 
v___x_712_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_computeAppendSep___closed__0));
v___x_713_ = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_computeAppendSep___boxed__const__1;
v___x_714_ = l_List_replicateTR___redArg(v_column_708_, v___x_713_);
v___x_715_ = lean_string_mk(v___x_714_);
v___x_716_ = lean_string_append(v___x_712_, v___x_715_);
lean_dec_ref(v___x_715_);
return v___x_716_;
}
else
{
lean_object* v___x_717_; 
lean_dec(v_column_708_);
v___x_717_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_computeAppendSep___closed__1));
return v___x_717_;
}
}
else
{
lean_object* v___x_718_; 
lean_dec(v___x_704_);
lean_dec(v_val_703_);
lean_dec_ref(v_fileMap_700_);
v___x_718_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_computeAppendSep___closed__2));
return v___x_718_;
}
}
else
{
lean_object* v___x_719_; 
lean_dec(v___x_702_);
lean_dec_ref(v_fileMap_700_);
v___x_719_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_computeAppendSep___closed__2));
return v___x_719_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_computeAppendSep___boxed(lean_object* v_tacticSeq_720_, lean_object* v_fileMap_721_){
_start:
{
lean_object* v_res_722_; 
v_res_722_ = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_computeAppendSep(v_tacticSeq_720_, v_fileMap_721_);
lean_dec(v_tacticSeq_720_);
return v_res_722_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_mkEmptyRangeStx(lean_object* v_p_727_){
_start:
{
lean_object* v___x_728_; lean_object* v___x_729_; lean_object* v___x_730_; lean_object* v___x_731_; 
v___x_728_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_mkEmptyRangeStx___closed__0));
v___x_729_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_mkEmptyRangeStx___closed__1));
lean_inc(v_p_727_);
v___x_730_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_730_, 0, v___x_729_);
lean_ctor_set(v___x_730_, 1, v_p_727_);
lean_ctor_set(v___x_730_, 2, v___x_729_);
lean_ctor_set(v___x_730_, 3, v_p_727_);
v___x_731_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_731_, 0, v___x_730_);
lean_ctor_set(v___x_731_, 1, v___x_728_);
return v___x_731_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_mkRangeStx(lean_object* v_range_732_){
_start:
{
lean_object* v___x_733_; lean_object* v___x_734_; lean_object* v_start_735_; lean_object* v_stop_736_; lean_object* v___x_738_; uint8_t v_isShared_739_; uint8_t v_isSharedCheck_744_; 
v___x_733_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_mkEmptyRangeStx___closed__0));
v___x_734_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_mkEmptyRangeStx___closed__1));
v_start_735_ = lean_ctor_get(v_range_732_, 0);
v_stop_736_ = lean_ctor_get(v_range_732_, 1);
v_isSharedCheck_744_ = !lean_is_exclusive(v_range_732_);
if (v_isSharedCheck_744_ == 0)
{
v___x_738_ = v_range_732_;
v_isShared_739_ = v_isSharedCheck_744_;
goto v_resetjp_737_;
}
else
{
lean_inc(v_stop_736_);
lean_inc(v_start_735_);
lean_dec(v_range_732_);
v___x_738_ = lean_box(0);
v_isShared_739_ = v_isSharedCheck_744_;
goto v_resetjp_737_;
}
v_resetjp_737_:
{
lean_object* v___x_740_; lean_object* v___x_742_; 
v___x_740_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_740_, 0, v___x_734_);
lean_ctor_set(v___x_740_, 1, v_start_735_);
lean_ctor_set(v___x_740_, 2, v___x_734_);
lean_ctor_set(v___x_740_, 3, v_stop_736_);
if (v_isShared_739_ == 0)
{
lean_ctor_set_tag(v___x_738_, 2);
lean_ctor_set(v___x_738_, 1, v___x_733_);
lean_ctor_set(v___x_738_, 0, v___x_740_);
v___x_742_ = v___x_738_;
goto v_reusejp_741_;
}
else
{
lean_object* v_reuseFailAlloc_743_; 
v_reuseFailAlloc_743_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_743_, 0, v___x_740_);
lean_ctor_set(v_reuseFailAlloc_743_, 1, v___x_733_);
v___x_742_ = v_reuseFailAlloc_743_;
goto v_reusejp_741_;
}
v_reusejp_741_:
{
return v___x_742_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectGoalsAndCtxFromMessage_go(lean_object* v_mc_x3f_745_, lean_object* v_nc_x3f_746_, lean_object* v_msg_747_, lean_object* v_acc_748_){
_start:
{
switch(lean_ptr_tag(v_msg_747_))
{
case 4:
{
lean_object* v_a_749_; lean_object* v_a_750_; lean_object* v___x_751_; 
lean_dec(v_mc_x3f_745_);
v_a_749_ = lean_ctor_get(v_msg_747_, 0);
v_a_750_ = lean_ctor_get(v_msg_747_, 1);
lean_inc_ref(v_a_749_);
v___x_751_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_751_, 0, v_a_749_);
v_mc_x3f_745_ = v___x_751_;
v_msg_747_ = v_a_750_;
goto _start;
}
case 5:
{
lean_object* v_a_753_; lean_object* v_a_754_; lean_object* v___x_755_; 
lean_dec(v_nc_x3f_746_);
v_a_753_ = lean_ctor_get(v_msg_747_, 0);
v_a_754_ = lean_ctor_get(v_msg_747_, 1);
lean_inc_ref(v_a_753_);
v___x_755_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_755_, 0, v_a_753_);
v_nc_x3f_746_ = v___x_755_;
v_msg_747_ = v_a_754_;
goto _start;
}
case 6:
{
lean_object* v_a_757_; 
v_a_757_ = lean_ctor_get(v_msg_747_, 1);
v_msg_747_ = v_a_757_;
goto _start;
}
case 7:
{
lean_object* v_a_759_; 
v_a_759_ = lean_ctor_get(v_msg_747_, 0);
v_msg_747_ = v_a_759_;
goto _start;
}
case 9:
{
lean_object* v_a_761_; 
v_a_761_ = lean_ctor_get(v_msg_747_, 1);
v_msg_747_ = v_a_761_;
goto _start;
}
case 8:
{
lean_object* v_a_763_; lean_object* v_a_764_; lean_object* v___x_765_; 
v_a_763_ = lean_ctor_get(v_msg_747_, 0);
v_a_764_ = lean_ctor_get(v_msg_747_, 1);
lean_inc(v_nc_x3f_746_);
lean_inc(v_mc_x3f_745_);
v___x_765_ = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectGoalsAndCtxFromMessage_go(v_mc_x3f_745_, v_nc_x3f_746_, v_a_763_, v_acc_748_);
v_msg_747_ = v_a_764_;
v_acc_748_ = v___x_765_;
goto _start;
}
case 3:
{
lean_object* v_a_767_; 
v_a_767_ = lean_ctor_get(v_msg_747_, 1);
v_msg_747_ = v_a_767_;
goto _start;
}
case 10:
{
lean_object* v_msg_769_; lean_object* v_children_770_; lean_object* v___x_771_; lean_object* v___x_772_; lean_object* v___x_773_; uint8_t v___x_774_; 
v_msg_769_ = lean_ctor_get(v_msg_747_, 1);
v_children_770_ = lean_ctor_get(v_msg_747_, 2);
lean_inc(v_nc_x3f_746_);
lean_inc(v_mc_x3f_745_);
v___x_771_ = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectGoalsAndCtxFromMessage_go(v_mc_x3f_745_, v_nc_x3f_746_, v_msg_769_, v_acc_748_);
v___x_772_ = lean_unsigned_to_nat(0u);
v___x_773_ = lean_array_get_size(v_children_770_);
v___x_774_ = lean_nat_dec_lt(v___x_772_, v___x_773_);
if (v___x_774_ == 0)
{
lean_dec(v_nc_x3f_746_);
lean_dec(v_mc_x3f_745_);
return v___x_771_;
}
else
{
size_t v___x_775_; size_t v___x_776_; lean_object* v___x_777_; 
v___x_775_ = ((size_t)0ULL);
v___x_776_ = lean_usize_of_nat(v___x_773_);
v___x_777_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectGoalsAndCtxFromMessage_go_spec__0(v_mc_x3f_745_, v_nc_x3f_746_, v_children_770_, v___x_775_, v___x_776_, v___x_771_);
return v___x_777_;
}
}
case 2:
{
if (lean_obj_tag(v_mc_x3f_745_) == 1)
{
if (lean_obj_tag(v_nc_x3f_746_) == 1)
{
lean_object* v_a_778_; lean_object* v_val_779_; lean_object* v_val_780_; lean_object* v___x_781_; lean_object* v___x_782_; lean_object* v___x_783_; 
v_a_778_ = lean_ctor_get(v_msg_747_, 0);
v_val_779_ = lean_ctor_get(v_mc_x3f_745_, 0);
lean_inc(v_val_779_);
lean_dec_ref_known(v_mc_x3f_745_, 1);
v_val_780_ = lean_ctor_get(v_nc_x3f_746_, 0);
lean_inc(v_val_780_);
lean_dec_ref_known(v_nc_x3f_746_, 1);
lean_inc(v_a_778_);
v___x_781_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_781_, 0, v_val_780_);
lean_ctor_set(v___x_781_, 1, v_a_778_);
v___x_782_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_782_, 0, v_val_779_);
lean_ctor_set(v___x_782_, 1, v___x_781_);
v___x_783_ = lean_array_push(v_acc_748_, v___x_782_);
return v___x_783_;
}
else
{
lean_dec_ref_known(v_mc_x3f_745_, 1);
lean_dec(v_nc_x3f_746_);
return v_acc_748_;
}
}
else
{
lean_dec(v_nc_x3f_746_);
lean_dec(v_mc_x3f_745_);
return v_acc_748_;
}
}
default: 
{
lean_dec(v_nc_x3f_746_);
lean_dec(v_mc_x3f_745_);
return v_acc_748_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectGoalsAndCtxFromMessage_go_spec__0(lean_object* v_mc_x3f_784_, lean_object* v_nc_x3f_785_, lean_object* v_as_786_, size_t v_i_787_, size_t v_stop_788_, lean_object* v_b_789_){
_start:
{
uint8_t v___x_790_; 
v___x_790_ = lean_usize_dec_eq(v_i_787_, v_stop_788_);
if (v___x_790_ == 0)
{
lean_object* v___x_791_; lean_object* v___x_792_; size_t v___x_793_; size_t v___x_794_; 
v___x_791_ = lean_array_uget_borrowed(v_as_786_, v_i_787_);
lean_inc(v_nc_x3f_785_);
lean_inc(v_mc_x3f_784_);
v___x_792_ = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectGoalsAndCtxFromMessage_go(v_mc_x3f_784_, v_nc_x3f_785_, v___x_791_, v_b_789_);
v___x_793_ = ((size_t)1ULL);
v___x_794_ = lean_usize_add(v_i_787_, v___x_793_);
v_i_787_ = v___x_794_;
v_b_789_ = v___x_792_;
goto _start;
}
else
{
lean_dec(v_nc_x3f_785_);
lean_dec(v_mc_x3f_784_);
return v_b_789_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectGoalsAndCtxFromMessage_go_spec__0___boxed(lean_object* v_mc_x3f_796_, lean_object* v_nc_x3f_797_, lean_object* v_as_798_, lean_object* v_i_799_, lean_object* v_stop_800_, lean_object* v_b_801_){
_start:
{
size_t v_i_boxed_802_; size_t v_stop_boxed_803_; lean_object* v_res_804_; 
v_i_boxed_802_ = lean_unbox_usize(v_i_799_);
lean_dec(v_i_799_);
v_stop_boxed_803_ = lean_unbox_usize(v_stop_800_);
lean_dec(v_stop_800_);
v_res_804_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectGoalsAndCtxFromMessage_go_spec__0(v_mc_x3f_796_, v_nc_x3f_797_, v_as_798_, v_i_boxed_802_, v_stop_boxed_803_, v_b_801_);
lean_dec_ref(v_as_798_);
return v_res_804_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectGoalsAndCtxFromMessage_go___boxed(lean_object* v_mc_x3f_805_, lean_object* v_nc_x3f_806_, lean_object* v_msg_807_, lean_object* v_acc_808_){
_start:
{
lean_object* v_res_809_; 
v_res_809_ = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectGoalsAndCtxFromMessage_go(v_mc_x3f_805_, v_nc_x3f_806_, v_msg_807_, v_acc_808_);
lean_dec_ref(v_msg_807_);
return v_res_809_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectGoalsAndCtxFromMessage(lean_object* v_msg_812_){
_start:
{
lean_object* v___x_813_; lean_object* v___x_814_; lean_object* v___x_815_; 
v___x_813_ = lean_box(0);
v___x_814_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectGoalsAndCtxFromMessage___closed__0));
v___x_815_ = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectGoalsAndCtxFromMessage_go(v___x_813_, v___x_813_, v_msg_812_, v___x_814_);
return v___x_815_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectGoalsAndCtxFromMessage___boxed(lean_object* v_msg_816_){
_start:
{
lean_object* v_res_817_; 
v_res_817_ = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectGoalsAndCtxFromMessage(v_msg_816_);
lean_dec_ref(v_msg_816_);
return v_res_817_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_findTacticSeqBody_seqBodyAndInsertPos_x3f(lean_object* v_range_820_, lean_object* v_stx_821_){
_start:
{
lean_object* v___x_822_; 
lean_inc(v_stx_821_);
v___x_822_ = l_Lean_Syntax_getKind(v_stx_821_);
if (lean_obj_tag(v___x_822_) == 1)
{
lean_object* v_pre_823_; 
v_pre_823_ = lean_ctor_get(v___x_822_, 0);
lean_inc(v_pre_823_);
if (lean_obj_tag(v_pre_823_) == 1)
{
lean_object* v_pre_824_; 
v_pre_824_ = lean_ctor_get(v_pre_823_, 0);
lean_inc(v_pre_824_);
if (lean_obj_tag(v_pre_824_) == 1)
{
lean_object* v_pre_825_; 
v_pre_825_ = lean_ctor_get(v_pre_824_, 0);
lean_inc(v_pre_825_);
if (lean_obj_tag(v_pre_825_) == 1)
{
lean_object* v_pre_826_; 
v_pre_826_ = lean_ctor_get(v_pre_825_, 0);
if (lean_obj_tag(v_pre_826_) == 0)
{
lean_object* v_str_827_; lean_object* v_str_828_; lean_object* v_str_829_; lean_object* v_str_830_; lean_object* v___x_831_; uint8_t v___x_832_; 
v_str_827_ = lean_ctor_get(v___x_822_, 1);
lean_inc_ref(v_str_827_);
lean_dec_ref_known(v___x_822_, 2);
v_str_828_ = lean_ctor_get(v_pre_823_, 1);
lean_inc_ref(v_str_828_);
lean_dec_ref_known(v_pre_823_, 2);
v_str_829_ = lean_ctor_get(v_pre_824_, 1);
lean_inc_ref(v_str_829_);
lean_dec_ref_known(v_pre_824_, 2);
v_str_830_ = lean_ctor_get(v_pre_825_, 1);
lean_inc_ref(v_str_830_);
lean_dec_ref_known(v_pre_825_, 2);
v___x_831_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__7_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4_));
v___x_832_ = lean_string_dec_eq(v_str_830_, v___x_831_);
lean_dec_ref(v_str_830_);
if (v___x_832_ == 0)
{
lean_object* v___x_833_; 
lean_dec_ref(v_str_829_);
lean_dec_ref(v_str_828_);
lean_dec_ref(v_str_827_);
lean_dec(v_stx_821_);
lean_dec_ref(v_range_820_);
v___x_833_ = lean_box(0);
return v___x_833_;
}
else
{
lean_object* v___x_834_; uint8_t v___x_835_; 
v___x_834_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_isSorryTactic___closed__0));
v___x_835_ = lean_string_dec_eq(v_str_829_, v___x_834_);
lean_dec_ref(v_str_829_);
if (v___x_835_ == 0)
{
lean_object* v___x_836_; 
lean_dec_ref(v_str_828_);
lean_dec_ref(v_str_827_);
lean_dec(v_stx_821_);
lean_dec_ref(v_range_820_);
v___x_836_ = lean_box(0);
return v___x_836_;
}
else
{
lean_object* v___x_837_; uint8_t v___x_838_; 
v___x_837_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__11_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4_));
v___x_838_ = lean_string_dec_eq(v_str_828_, v___x_837_);
lean_dec_ref(v_str_828_);
if (v___x_838_ == 0)
{
lean_object* v___x_839_; 
lean_dec_ref(v_str_827_);
lean_dec(v_stx_821_);
lean_dec_ref(v_range_820_);
v___x_839_ = lean_box(0);
return v___x_839_;
}
else
{
lean_object* v___x_840_; uint8_t v___x_841_; 
v___x_840_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_findTacticSeqBody_seqBodyAndInsertPos_x3f___closed__0));
v___x_841_ = lean_string_dec_eq(v_str_827_, v___x_840_);
if (v___x_841_ == 0)
{
lean_object* v___x_842_; uint8_t v___x_843_; 
v___x_842_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_findTacticSeqBody_seqBodyAndInsertPos_x3f___closed__1));
v___x_843_ = lean_string_dec_eq(v_str_827_, v___x_842_);
lean_dec_ref(v_str_827_);
if (v___x_843_ == 0)
{
lean_object* v___x_844_; 
lean_dec(v_stx_821_);
lean_dec_ref(v_range_820_);
v___x_844_ = lean_box(0);
return v___x_844_;
}
else
{
lean_object* v___x_845_; lean_object* v_body_846_; lean_object* v___y_848_; lean_object* v___x_851_; 
v___x_845_ = lean_unsigned_to_nat(1u);
v_body_846_ = l_Lean_Syntax_getArg(v_stx_821_, v___x_845_);
v___x_851_ = l_Lean_Syntax_getTailPos_x3f(v_body_846_, v___x_841_);
if (!lean_is_scalar(v___x_851_))
{
lean_object* v_val_857_; 
lean_dec(v_stx_821_);
lean_dec_ref(v_range_820_);
v_val_857_ = lean_ctor_get(v___x_851_, 0);
lean_inc(v_val_857_);
lean_dec_ref_known(v___x_851_, 1);
v___y_848_ = v_val_857_;
goto v___jp_847_;
}
else
{
lean_object* v___x_852_; lean_object* v___x_853_; lean_object* v___x_854_; 
v___x_852_ = lean_unsigned_to_nat(2u);
v___x_853_ = l_Lean_Syntax_getArg(v_stx_821_, v___x_852_);
lean_dec(v_stx_821_);
v___x_854_ = l_Lean_Syntax_getPos_x3f(v___x_853_, v___x_841_);
lean_dec(v___x_853_);
if (!lean_is_scalar(v___x_854_))
{
lean_object* v_val_856_; 
lean_dec_ref(v_range_820_);
v_val_856_ = lean_ctor_get(v___x_854_, 0);
lean_inc(v_val_856_);
lean_dec_ref_known(v___x_854_, 1);
v___y_848_ = v_val_856_;
goto v___jp_847_;
}
else
{
lean_object* v_stop_855_; 
v_stop_855_ = lean_ctor_get(v_range_820_, 1);
lean_inc(v_stop_855_);
lean_dec_ref(v_range_820_);
v___y_848_ = v_stop_855_;
goto v___jp_847_;
}
}
v___jp_847_:
{
lean_object* v___x_849_; lean_object* v___x_850_; 
v___x_849_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_849_, 0, v_body_846_);
lean_ctor_set(v___x_849_, 1, v___y_848_);
v___x_850_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_850_, 0, v___x_849_);
return v___x_850_;
}
}
}
else
{
lean_object* v___x_858_; lean_object* v_body_859_; lean_object* v___y_861_; uint8_t v___x_864_; lean_object* v___x_865_; 
lean_dec_ref(v_str_827_);
v___x_858_ = lean_unsigned_to_nat(0u);
v_body_859_ = l_Lean_Syntax_getArg(v_stx_821_, v___x_858_);
lean_dec(v_stx_821_);
v___x_864_ = 0;
v___x_865_ = l_Lean_Syntax_getTailPos_x3f(v_body_859_, v___x_864_);
if (!lean_is_scalar(v___x_865_))
{
lean_object* v_val_867_; 
lean_dec_ref(v_range_820_);
v_val_867_ = lean_ctor_get(v___x_865_, 0);
lean_inc(v_val_867_);
lean_dec_ref_known(v___x_865_, 1);
v___y_861_ = v_val_867_;
goto v___jp_860_;
}
else
{
lean_object* v_stop_866_; 
v_stop_866_ = lean_ctor_get(v_range_820_, 1);
lean_inc(v_stop_866_);
lean_dec_ref(v_range_820_);
v___y_861_ = v_stop_866_;
goto v___jp_860_;
}
v___jp_860_:
{
lean_object* v___x_862_; lean_object* v___x_863_; 
v___x_862_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_862_, 0, v_body_859_);
lean_ctor_set(v___x_862_, 1, v___y_861_);
v___x_863_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_863_, 0, v___x_862_);
return v___x_863_;
}
}
}
}
}
}
else
{
lean_object* v___x_868_; 
lean_dec_ref_known(v_pre_825_, 2);
lean_dec_ref_known(v_pre_824_, 2);
lean_dec_ref_known(v_pre_823_, 2);
lean_dec_ref_known(v___x_822_, 2);
lean_dec(v_stx_821_);
lean_dec_ref(v_range_820_);
v___x_868_ = lean_box(0);
return v___x_868_;
}
}
else
{
lean_object* v___x_869_; 
lean_dec_ref_known(v_pre_824_, 2);
lean_dec(v_pre_825_);
lean_dec_ref_known(v_pre_823_, 2);
lean_dec_ref_known(v___x_822_, 2);
lean_dec(v_stx_821_);
lean_dec_ref(v_range_820_);
v___x_869_ = lean_box(0);
return v___x_869_;
}
}
else
{
lean_object* v___x_870_; 
lean_dec(v_pre_824_);
lean_dec_ref_known(v_pre_823_, 2);
lean_dec_ref_known(v___x_822_, 2);
lean_dec(v_stx_821_);
lean_dec_ref(v_range_820_);
v___x_870_ = lean_box(0);
return v___x_870_;
}
}
else
{
lean_object* v___x_871_; 
lean_dec_ref_known(v___x_822_, 2);
lean_dec(v_pre_823_);
lean_dec(v_stx_821_);
lean_dec_ref(v_range_820_);
v___x_871_ = lean_box(0);
return v___x_871_;
}
}
else
{
lean_object* v___x_872_; 
lean_dec(v___x_822_);
lean_dec(v_stx_821_);
lean_dec_ref(v_range_820_);
v___x_872_ = lean_box(0);
return v___x_872_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_findTacticSeqBody_outermostSeqInSubtree(lean_object* v_range_876_, lean_object* v_stx_877_){
_start:
{
lean_object* v___x_878_; 
lean_inc(v_stx_877_);
lean_inc_ref(v_range_876_);
v___x_878_ = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_findTacticSeqBody_seqBodyAndInsertPos_x3f(v_range_876_, v_stx_877_);
if (lean_obj_tag(v___x_878_) == 1)
{
lean_dec(v_stx_877_);
lean_dec_ref(v_range_876_);
return v___x_878_;
}
else
{
lean_object* v___x_879_; lean_object* v___x_880_; lean_object* v___x_881_; size_t v_sz_882_; size_t v___x_883_; lean_object* v___x_884_; lean_object* v_fst_885_; 
lean_dec(v___x_878_);
v___x_879_ = l_Lean_Syntax_getArgs(v_stx_877_);
lean_dec(v_stx_877_);
v___x_880_ = lean_box(0);
v___x_881_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_findTacticSeqBody_outermostSeqInSubtree_spec__0___closed__0));
v_sz_882_ = lean_array_size(v___x_879_);
v___x_883_ = ((size_t)0ULL);
v___x_884_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_findTacticSeqBody_outermostSeqInSubtree_spec__0(v_range_876_, v___x_879_, v_sz_882_, v___x_883_, v___x_881_);
lean_dec_ref(v___x_879_);
v_fst_885_ = lean_ctor_get(v___x_884_, 0);
lean_inc(v_fst_885_);
lean_dec_ref(v___x_884_);
if (!lean_is_scalar(v_fst_885_))
{
lean_object* v_val_886_; 
v_val_886_ = lean_ctor_get(v_fst_885_, 0);
lean_inc(v_val_886_);
lean_dec_ref_known(v_fst_885_, 1);
return v_val_886_;
}
else
{
return v___x_880_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_findTacticSeqBody_outermostSeqInSubtree_spec__0(lean_object* v_range_887_, lean_object* v_as_888_, size_t v_sz_889_, size_t v_i_890_, lean_object* v_b_891_){
_start:
{
uint8_t v___x_892_; 
v___x_892_ = lean_usize_dec_lt(v_i_890_, v_sz_889_);
if (v___x_892_ == 0)
{
lean_dec_ref(v_range_887_);
lean_inc_ref(v_b_891_);
return v_b_891_;
}
else
{
lean_object* v___x_893_; lean_object* v_a_894_; lean_object* v___x_895_; 
v___x_893_ = lean_box(0);
v_a_894_ = lean_array_uget_borrowed(v_as_888_, v_i_890_);
lean_inc(v_a_894_);
lean_inc_ref(v_range_887_);
v___x_895_ = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_findTacticSeqBody_outermostSeqInSubtree(v_range_887_, v_a_894_);
if (lean_obj_tag(v___x_895_) == 1)
{
lean_object* v___x_896_; lean_object* v___x_897_; 
lean_dec_ref(v_range_887_);
v___x_896_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_896_, 0, v___x_895_);
v___x_897_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_897_, 0, v___x_896_);
lean_ctor_set(v___x_897_, 1, v___x_893_);
return v___x_897_;
}
else
{
lean_object* v___x_898_; size_t v___x_899_; size_t v___x_900_; 
lean_dec(v___x_895_);
v___x_898_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_findTacticSeqBody_outermostSeqInSubtree_spec__0___closed__0));
v___x_899_ = ((size_t)1ULL);
v___x_900_ = lean_usize_add(v_i_890_, v___x_899_);
v_i_890_ = v___x_900_;
v_b_891_ = v___x_898_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_findTacticSeqBody_outermostSeqInSubtree_spec__0___boxed(lean_object* v_range_902_, lean_object* v_as_903_, lean_object* v_sz_904_, lean_object* v_i_905_, lean_object* v_b_906_){
_start:
{
size_t v_sz_boxed_907_; size_t v_i_boxed_908_; lean_object* v_res_909_; 
v_sz_boxed_907_ = lean_unbox_usize(v_sz_904_);
lean_dec(v_sz_904_);
v_i_boxed_908_ = lean_unbox_usize(v_i_905_);
lean_dec(v_i_905_);
v_res_909_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_findTacticSeqBody_outermostSeqInSubtree_spec__0(v_range_902_, v_as_903_, v_sz_boxed_907_, v_i_boxed_908_, v_b_906_);
lean_dec_ref(v_b_906_);
lean_dec_ref(v_as_903_);
return v_res_909_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_findTacticSeqBody_walkAndFind(lean_object* v_range_910_, lean_object* v_stx_911_){
_start:
{
uint8_t v___x_912_; lean_object* v___x_913_; 
v___x_912_ = 0;
v___x_913_ = l_Lean_Syntax_getRange_x3f(v_stx_911_, v___x_912_);
if (lean_obj_tag(v___x_913_) == 1)
{
lean_object* v_val_914_; uint8_t v___x_915_; 
v_val_914_ = lean_ctor_get(v___x_913_, 0);
lean_inc(v_val_914_);
lean_dec_ref_known(v___x_913_, 1);
v___x_915_ = l_Lean_Syntax_Range_includes(v_val_914_, v_range_910_, v___x_912_, v___x_912_);
lean_dec(v_val_914_);
if (v___x_915_ == 0)
{
lean_object* v___x_916_; 
lean_dec(v_stx_911_);
lean_dec_ref(v_range_910_);
v___x_916_ = lean_box(0);
return v___x_916_;
}
else
{
lean_object* v___x_917_; lean_object* v___x_918_; size_t v_sz_919_; size_t v___x_920_; lean_object* v___x_921_; lean_object* v_fst_922_; 
v___x_917_ = l_Lean_Syntax_getArgs(v_stx_911_);
v___x_918_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_findTacticSeqBody_outermostSeqInSubtree_spec__0___closed__0));
v_sz_919_ = lean_array_size(v___x_917_);
v___x_920_ = ((size_t)0ULL);
lean_inc_ref(v_range_910_);
v___x_921_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_findTacticSeqBody_walkAndFind_spec__0(v_range_910_, v___x_917_, v_sz_919_, v___x_920_, v___x_918_);
lean_dec_ref(v___x_917_);
v_fst_922_ = lean_ctor_get(v___x_921_, 0);
lean_inc(v_fst_922_);
lean_dec_ref(v___x_921_);
if (!lean_is_scalar(v_fst_922_))
{
lean_object* v_val_924_; 
lean_dec(v_stx_911_);
lean_dec_ref(v_range_910_);
v_val_924_ = lean_ctor_get(v_fst_922_, 0);
lean_inc(v_val_924_);
lean_dec_ref_known(v_fst_922_, 1);
return v_val_924_;
}
else
{
lean_object* v___x_923_; 
v___x_923_ = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_findTacticSeqBody_outermostSeqInSubtree(v_range_910_, v_stx_911_);
return v___x_923_;
}
}
}
else
{
lean_object* v___x_925_; 
lean_dec(v___x_913_);
lean_dec(v_stx_911_);
lean_dec_ref(v_range_910_);
v___x_925_ = lean_box(0);
return v___x_925_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_findTacticSeqBody_walkAndFind_spec__0(lean_object* v_range_926_, lean_object* v_as_927_, size_t v_sz_928_, size_t v_i_929_, lean_object* v_b_930_){
_start:
{
uint8_t v___x_931_; 
v___x_931_ = lean_usize_dec_lt(v_i_929_, v_sz_928_);
if (v___x_931_ == 0)
{
lean_dec_ref(v_range_926_);
lean_inc_ref(v_b_930_);
return v_b_930_;
}
else
{
lean_object* v___x_932_; lean_object* v_a_933_; lean_object* v___x_934_; 
v___x_932_ = lean_box(0);
v_a_933_ = lean_array_uget_borrowed(v_as_927_, v_i_929_);
lean_inc(v_a_933_);
lean_inc_ref(v_range_926_);
v___x_934_ = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_findTacticSeqBody_walkAndFind(v_range_926_, v_a_933_);
if (lean_obj_tag(v___x_934_) == 1)
{
lean_object* v___x_935_; lean_object* v___x_936_; 
lean_dec_ref(v_range_926_);
v___x_935_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_935_, 0, v___x_934_);
v___x_936_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_936_, 0, v___x_935_);
lean_ctor_set(v___x_936_, 1, v___x_932_);
return v___x_936_;
}
else
{
lean_object* v___x_937_; size_t v___x_938_; size_t v___x_939_; 
lean_dec(v___x_934_);
v___x_937_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_findTacticSeqBody_outermostSeqInSubtree_spec__0___closed__0));
v___x_938_ = ((size_t)1ULL);
v___x_939_ = lean_usize_add(v_i_929_, v___x_938_);
v_i_929_ = v___x_939_;
v_b_930_ = v___x_937_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_findTacticSeqBody_walkAndFind_spec__0___boxed(lean_object* v_range_941_, lean_object* v_as_942_, lean_object* v_sz_943_, lean_object* v_i_944_, lean_object* v_b_945_){
_start:
{
size_t v_sz_boxed_946_; size_t v_i_boxed_947_; lean_object* v_res_948_; 
v_sz_boxed_946_ = lean_unbox_usize(v_sz_943_);
lean_dec(v_sz_943_);
v_i_boxed_947_ = lean_unbox_usize(v_i_944_);
lean_dec(v_i_944_);
v_res_948_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_findTacticSeqBody_walkAndFind_spec__0(v_range_941_, v_as_942_, v_sz_boxed_946_, v_i_boxed_947_, v_b_945_);
lean_dec_ref(v_b_945_);
lean_dec_ref(v_as_942_);
return v_res_948_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_findTacticSeqBody(lean_object* v_cmd_949_, lean_object* v_range_950_){
_start:
{
lean_object* v___x_951_; 
v___x_951_ = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_findTacticSeqBody_walkAndFind(v_range_950_, v_cmd_949_);
return v___x_951_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__0(lean_object* v_opts_952_, lean_object* v_opt_953_){
_start:
{
lean_object* v_name_954_; lean_object* v_defValue_955_; lean_object* v_map_956_; lean_object* v___x_957_; 
v_name_954_ = lean_ctor_get(v_opt_953_, 0);
v_defValue_955_ = lean_ctor_get(v_opt_953_, 1);
v_map_956_ = lean_ctor_get(v_opts_952_, 0);
v___x_957_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_956_, v_name_954_);
if (!lean_is_scalar(v___x_957_))
{
lean_object* v_val_959_; 
v_val_959_ = lean_ctor_get(v___x_957_, 0);
lean_inc(v_val_959_);
lean_dec_ref_known(v___x_957_, 1);
if (lean_obj_tag(v_val_959_) == 1)
{
uint8_t v_v_960_; 
v_v_960_ = lean_ctor_get_uint8(v_val_959_, 0);
lean_dec_ref_known(v_val_959_, 0);
return v_v_960_;
}
else
{
uint8_t v___x_961_; 
lean_dec(v_val_959_);
v___x_961_ = lean_unbox(v_defValue_955_);
return v___x_961_;
}
}
else
{
uint8_t v___x_958_; 
v___x_958_ = lean_unbox(v_defValue_955_);
return v___x_958_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__0___boxed(lean_object* v_opts_962_, lean_object* v_opt_963_){
_start:
{
uint8_t v_res_964_; lean_object* v_r_965_; 
v_res_964_ = l_Lean_Option_get___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__0(v_opts_962_, v_opt_963_);
lean_dec_ref(v_opt_963_);
lean_dec_ref(v_opts_962_);
v_r_965_ = lean_box(v_res_964_);
return v_r_965_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints___lam__0(lean_object* v_ctx_966_, lean_object* v_info_967_, lean_object* v_acc_968_){
_start:
{
if (lean_ptr_tag(v_info_967_) == 0)
{
lean_object* v_i_969_; lean_object* v_toElabInfo_970_; lean_object* v_mctxBefore_971_; lean_object* v_goalsBefore_972_; lean_object* v_stx_973_; lean_object* v___x_975_; uint8_t v_isShared_976_; uint8_t v_isSharedCheck_991_; 
v_i_969_ = lean_ctor_get(v_info_967_, 0);
lean_inc_ref(v_i_969_);
lean_dec_ref_known(v_info_967_, 1);
v_toElabInfo_970_ = lean_ctor_get(v_i_969_, 0);
lean_inc_ref(v_toElabInfo_970_);
v_mctxBefore_971_ = lean_ctor_get(v_i_969_, 1);
lean_inc_ref(v_mctxBefore_971_);
v_goalsBefore_972_ = lean_ctor_get(v_i_969_, 2);
lean_inc(v_goalsBefore_972_);
lean_dec_ref(v_i_969_);
v_stx_973_ = lean_ctor_get(v_toElabInfo_970_, 1);
v_isSharedCheck_991_ = !lean_is_exclusive(v_toElabInfo_970_);
if (v_isSharedCheck_991_ == 0)
{
lean_object* v_unused_992_; 
v_unused_992_ = lean_ctor_get(v_toElabInfo_970_, 0);
lean_dec(v_unused_992_);
v___x_975_ = v_toElabInfo_970_;
v_isShared_976_ = v_isSharedCheck_991_;
goto v_resetjp_974_;
}
else
{
lean_inc(v_stx_973_);
lean_dec(v_toElabInfo_970_);
v___x_975_ = lean_box(0);
v_isShared_976_ = v_isSharedCheck_991_;
goto v_resetjp_974_;
}
v_resetjp_974_:
{
uint8_t v___x_977_; 
lean_inc(v_stx_973_);
v___x_977_ = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_isSorryTactic(v_stx_973_);
if (v___x_977_ == 0)
{
lean_del_object(v___x_975_);
lean_dec(v_stx_973_);
lean_dec(v_goalsBefore_972_);
lean_dec_ref(v_mctxBefore_971_);
return v_acc_968_;
}
else
{
lean_object* v___x_978_; 
v___x_978_ = l_List_head_x3f___redArg(v_goalsBefore_972_);
lean_dec(v_goalsBefore_972_);
if (lean_obj_tag(v___x_978_) == 1)
{
lean_object* v_toCommandContextInfo_979_; lean_object* v_val_980_; lean_object* v_env_981_; lean_object* v_options_982_; lean_object* v_currNamespace_983_; lean_object* v_openDecls_984_; lean_object* v_namingCtx_986_; 
v_toCommandContextInfo_979_ = lean_ctor_get(v_ctx_966_, 0);
v_val_980_ = lean_ctor_get(v___x_978_, 0);
lean_inc(v_val_980_);
lean_dec_ref_known(v___x_978_, 1);
v_env_981_ = lean_ctor_get(v_toCommandContextInfo_979_, 0);
v_options_982_ = lean_ctor_get(v_toCommandContextInfo_979_, 4);
v_currNamespace_983_ = lean_ctor_get(v_toCommandContextInfo_979_, 5);
v_openDecls_984_ = lean_ctor_get(v_toCommandContextInfo_979_, 6);
lean_inc(v_openDecls_984_);
lean_inc(v_currNamespace_983_);
if (v_isShared_976_ == 0)
{
lean_ctor_set(v___x_975_, 1, v_openDecls_984_);
lean_ctor_set(v___x_975_, 0, v_currNamespace_983_);
v_namingCtx_986_ = v___x_975_;
goto v_reusejp_985_;
}
else
{
lean_object* v_reuseFailAlloc_990_; 
v_reuseFailAlloc_990_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_990_, 0, v_currNamespace_983_);
lean_ctor_set(v_reuseFailAlloc_990_, 1, v_openDecls_984_);
v_namingCtx_986_ = v_reuseFailAlloc_990_;
goto v_reusejp_985_;
}
v_reusejp_985_:
{
lean_object* v___x_987_; lean_object* v___x_988_; lean_object* v___x_989_; 
v___x_987_ = lean_box(1);
lean_inc_ref(v_options_982_);
lean_inc_ref(v_env_981_);
v___x_988_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v___x_988_, 0, v___x_987_);
lean_ctor_set(v___x_988_, 1, v_stx_973_);
lean_ctor_set(v___x_988_, 2, v_env_981_);
lean_ctor_set(v___x_988_, 3, v_mctxBefore_971_);
lean_ctor_set(v___x_988_, 4, v_options_982_);
lean_ctor_set(v___x_988_, 5, v_namingCtx_986_);
lean_ctor_set(v___x_988_, 6, v_val_980_);
v___x_989_ = lean_array_push(v_acc_968_, v___x_988_);
return v___x_989_;
}
}
else
{
lean_dec(v___x_978_);
lean_del_object(v___x_975_);
lean_dec(v_stx_973_);
lean_dec_ref(v_mctxBefore_971_);
return v_acc_968_;
}
}
}
}
else
{
lean_dec_ref(v_info_967_);
return v_acc_968_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints___lam__0___boxed(lean_object* v_ctx_993_, lean_object* v_info_994_, lean_object* v_acc_995_){
_start:
{
lean_object* v_res_996_; 
v_res_996_ = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints___lam__0(v_ctx_993_, v_info_994_, v_acc_995_);
lean_dec_ref(v_ctx_993_);
return v_res_996_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9___lam__0(lean_object* v_x_1001_){
_start:
{
lean_object* v___x_1002_; uint8_t v___x_1003_; 
v___x_1002_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9___lam__0___closed__1));
v___x_1003_ = lean_name_eq(v_x_1001_, v___x_1002_);
return v___x_1003_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9___lam__0___boxed(lean_object* v_x_1004_){
_start:
{
uint8_t v_res_1005_; lean_object* v_r_1006_; 
v_res_1005_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9___lam__0(v_x_1004_);
lean_dec(v_x_1004_);
v_r_1006_ = lean_box(v_res_1005_);
return v_r_1006_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__1_spec__1___redArg(lean_object* v_a_1007_, lean_object* v_x_1008_){
_start:
{
if (!lean_is_scalar(v_x_1008_))
{
lean_object* v_key_1010_; lean_object* v_tail_1011_; lean_object* v_fst_1012_; lean_object* v_snd_1013_; lean_object* v_fst_1014_; lean_object* v_snd_1015_; uint8_t v___x_1016_; 
v_key_1010_ = lean_ctor_get(v_x_1008_, 0);
v_tail_1011_ = lean_ctor_get(v_x_1008_, 2);
v_fst_1012_ = lean_ctor_get(v_key_1010_, 0);
v_snd_1013_ = lean_ctor_get(v_key_1010_, 1);
v_fst_1014_ = lean_ctor_get(v_a_1007_, 0);
v_snd_1015_ = lean_ctor_get(v_a_1007_, 1);
v___x_1016_ = l_Lean_Syntax_instBEqRange_beq(v_fst_1012_, v_fst_1014_);
if (v___x_1016_ == 0)
{
v_x_1008_ = v_tail_1011_;
goto _start;
}
else
{
uint8_t v___x_1018_; 
v___x_1018_ = l_Lean_instBEqMVarId_beq(v_snd_1013_, v_snd_1015_);
if (v___x_1018_ == 0)
{
v_x_1008_ = v_tail_1011_;
goto _start;
}
else
{
return v___x_1018_;
}
}
}
else
{
uint8_t v___x_1009_; 
v___x_1009_ = 0;
return v___x_1009_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__1_spec__1___redArg___boxed(lean_object* v_a_1020_, lean_object* v_x_1021_){
_start:
{
uint8_t v_res_1022_; lean_object* v_r_1023_; 
v_res_1022_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__1_spec__1___redArg(v_a_1020_, v_x_1021_);
lean_dec(v_x_1021_);
lean_dec_ref(v_a_1020_);
v_r_1023_ = lean_box(v_res_1022_);
return v_r_1023_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__2_spec__3_spec__4_spec__9___redArg(lean_object* v_x_1024_, lean_object* v_x_1025_){
_start:
{
if (!lean_is_scalar(v_x_1025_))
{
lean_object* v_key_1026_; lean_object* v_value_1027_; lean_object* v_tail_1028_; lean_object* v___x_1030_; uint8_t v_isShared_1031_; uint8_t v_isSharedCheck_1055_; 
v_key_1026_ = lean_ctor_get(v_x_1025_, 0);
v_value_1027_ = lean_ctor_get(v_x_1025_, 1);
v_tail_1028_ = lean_ctor_get(v_x_1025_, 2);
v_isSharedCheck_1055_ = !lean_is_exclusive(v_x_1025_);
if (v_isSharedCheck_1055_ == 0)
{
v___x_1030_ = v_x_1025_;
v_isShared_1031_ = v_isSharedCheck_1055_;
goto v_resetjp_1029_;
}
else
{
lean_inc(v_tail_1028_);
lean_inc(v_value_1027_);
lean_inc(v_key_1026_);
lean_dec(v_x_1025_);
v___x_1030_ = lean_box(0);
v_isShared_1031_ = v_isSharedCheck_1055_;
goto v_resetjp_1029_;
}
v_resetjp_1029_:
{
lean_object* v_fst_1032_; lean_object* v_snd_1033_; lean_object* v___x_1034_; uint64_t v___x_1035_; uint64_t v___x_1036_; uint64_t v___x_1037_; uint64_t v___x_1038_; uint64_t v___x_1039_; uint64_t v_fold_1040_; uint64_t v___x_1041_; uint64_t v___x_1042_; uint64_t v___x_1043_; size_t v___x_1044_; size_t v___x_1045_; size_t v___x_1046_; size_t v___x_1047_; size_t v___x_1048_; lean_object* v___x_1049_; lean_object* v___x_1051_; 
v_fst_1032_ = lean_ctor_get(v_key_1026_, 0);
v_snd_1033_ = lean_ctor_get(v_key_1026_, 1);
v___x_1034_ = lean_array_get_size(v_x_1024_);
v___x_1035_ = l_Lean_Syntax_instHashableRange_hash(v_fst_1032_);
v___x_1036_ = l_Lean_instHashableMVarId_hash(v_snd_1033_);
v___x_1037_ = lean_uint64_mix_hash(v___x_1035_, v___x_1036_);
v___x_1038_ = 32ULL;
v___x_1039_ = lean_uint64_shift_right(v___x_1037_, v___x_1038_);
v_fold_1040_ = lean_uint64_xor(v___x_1037_, v___x_1039_);
v___x_1041_ = 16ULL;
v___x_1042_ = lean_uint64_shift_right(v_fold_1040_, v___x_1041_);
v___x_1043_ = lean_uint64_xor(v_fold_1040_, v___x_1042_);
v___x_1044_ = lean_uint64_to_usize(v___x_1043_);
v___x_1045_ = lean_usize_of_nat(v___x_1034_);
v___x_1046_ = ((size_t)1ULL);
v___x_1047_ = lean_usize_sub(v___x_1045_, v___x_1046_);
v___x_1048_ = lean_usize_land(v___x_1044_, v___x_1047_);
v___x_1049_ = lean_array_uget_borrowed(v_x_1024_, v___x_1048_);
lean_inc(v___x_1049_);
if (v_isShared_1031_ == 0)
{
lean_ctor_set(v___x_1030_, 2, v___x_1049_);
v___x_1051_ = v___x_1030_;
goto v_reusejp_1050_;
}
else
{
lean_object* v_reuseFailAlloc_1054_; 
v_reuseFailAlloc_1054_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1054_, 0, v_key_1026_);
lean_ctor_set(v_reuseFailAlloc_1054_, 1, v_value_1027_);
lean_ctor_set(v_reuseFailAlloc_1054_, 2, v___x_1049_);
v___x_1051_ = v_reuseFailAlloc_1054_;
goto v_reusejp_1050_;
}
v_reusejp_1050_:
{
lean_object* v___x_1052_; 
v___x_1052_ = lean_array_uset(v_x_1024_, v___x_1048_, v___x_1051_);
v_x_1024_ = v___x_1052_;
v_x_1025_ = v_tail_1028_;
goto _start;
}
}
}
else
{
return v_x_1024_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__2_spec__3_spec__4___redArg(lean_object* v_i_1056_, lean_object* v_source_1057_, lean_object* v_target_1058_){
_start:
{
lean_object* v___x_1059_; uint8_t v___x_1060_; 
v___x_1059_ = lean_array_get_size(v_source_1057_);
v___x_1060_ = lean_nat_dec_lt(v_i_1056_, v___x_1059_);
if (v___x_1060_ == 0)
{
lean_dec_ref(v_source_1057_);
lean_dec(v_i_1056_);
return v_target_1058_;
}
else
{
lean_object* v_xs_1061_; lean_object* v_es_1062_; lean_object* v___x_1063_; lean_object* v_source_1064_; lean_object* v_target_1065_; lean_object* v___x_1066_; lean_object* v___x_1067_; 
v_xs_1061_ = lean_ensure_exclusive_array(v_source_1057_);
v_es_1062_ = lean_array_fget_borrowed(v_xs_1061_, v_i_1056_);
v___x_1063_ = lean_box(0);
v_source_1064_ = lean_array_fset_exclusive_no_dec(v_xs_1061_, v_i_1056_, v___x_1063_);
v_target_1065_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__2_spec__3_spec__4_spec__9___redArg(v_target_1058_, v_es_1062_);
v___x_1066_ = lean_unsigned_to_nat(1u);
v___x_1067_ = lean_nat_add(v_i_1056_, v___x_1066_);
lean_dec(v_i_1056_);
v_i_1056_ = v___x_1067_;
v_source_1057_ = v_source_1064_;
v_target_1058_ = v_target_1065_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__2_spec__3___redArg(lean_object* v_data_1069_){
_start:
{
lean_object* v___x_1070_; lean_object* v___x_1071_; lean_object* v_nbuckets_1072_; lean_object* v___x_1073_; lean_object* v___x_1074_; lean_object* v___x_1075_; lean_object* v___x_1076_; lean_object* v___x_1077_; 
v___x_1070_ = lean_array_get_size(v_data_1069_);
v___x_1071_ = lean_unsigned_to_nat(2u);
v_nbuckets_1072_ = lean_nat_mul(v___x_1070_, v___x_1071_);
v___x_1073_ = lean_unsigned_to_nat(0u);
v___x_1074_ = lean_box(0);
v___x_1075_ = lean_mk_array(v_nbuckets_1072_, v___x_1074_);
v___x_1076_ = lean_array_propagate_mark(v_data_1069_, v___x_1075_);
v___x_1077_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__2_spec__3_spec__4___redArg(v___x_1073_, v_data_1069_, v___x_1076_);
return v___x_1077_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__2___redArg(lean_object* v_m_1078_, lean_object* v_a_1079_, lean_object* v_b_1080_){
_start:
{
lean_object* v_size_1081_; lean_object* v_buckets_1082_; lean_object* v_fst_1083_; lean_object* v_snd_1084_; lean_object* v___x_1085_; uint64_t v___x_1086_; uint64_t v___x_1087_; uint64_t v___x_1088_; uint64_t v___x_1089_; uint64_t v___x_1090_; uint64_t v_fold_1091_; uint64_t v___x_1092_; uint64_t v___x_1093_; uint64_t v___x_1094_; size_t v___x_1095_; size_t v___x_1096_; size_t v___x_1097_; size_t v___x_1098_; size_t v___x_1099_; lean_object* v_bkt_1100_; uint8_t v___x_1101_; 
v_size_1081_ = lean_ctor_get(v_m_1078_, 0);
v_buckets_1082_ = lean_ctor_get(v_m_1078_, 1);
v_fst_1083_ = lean_ctor_get(v_a_1079_, 0);
v_snd_1084_ = lean_ctor_get(v_a_1079_, 1);
v___x_1085_ = lean_array_get_size(v_buckets_1082_);
v___x_1086_ = l_Lean_Syntax_instHashableRange_hash(v_fst_1083_);
v___x_1087_ = l_Lean_instHashableMVarId_hash(v_snd_1084_);
v___x_1088_ = lean_uint64_mix_hash(v___x_1086_, v___x_1087_);
v___x_1089_ = 32ULL;
v___x_1090_ = lean_uint64_shift_right(v___x_1088_, v___x_1089_);
v_fold_1091_ = lean_uint64_xor(v___x_1088_, v___x_1090_);
v___x_1092_ = 16ULL;
v___x_1093_ = lean_uint64_shift_right(v_fold_1091_, v___x_1092_);
v___x_1094_ = lean_uint64_xor(v_fold_1091_, v___x_1093_);
v___x_1095_ = lean_uint64_to_usize(v___x_1094_);
v___x_1096_ = lean_usize_of_nat(v___x_1085_);
v___x_1097_ = ((size_t)1ULL);
v___x_1098_ = lean_usize_sub(v___x_1096_, v___x_1097_);
v___x_1099_ = lean_usize_land(v___x_1095_, v___x_1098_);
v_bkt_1100_ = lean_array_uget_borrowed(v_buckets_1082_, v___x_1099_);
v___x_1101_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__1_spec__1___redArg(v_a_1079_, v_bkt_1100_);
if (v___x_1101_ == 0)
{
lean_object* v___x_1103_; uint8_t v_isShared_1104_; uint8_t v_isSharedCheck_1122_; 
lean_inc_ref(v_buckets_1082_);
lean_inc(v_size_1081_);
v_isSharedCheck_1122_ = !lean_is_exclusive(v_m_1078_);
if (v_isSharedCheck_1122_ == 0)
{
lean_object* v_unused_1123_; lean_object* v_unused_1124_; 
v_unused_1123_ = lean_ctor_get(v_m_1078_, 1);
lean_dec(v_unused_1123_);
v_unused_1124_ = lean_ctor_get(v_m_1078_, 0);
lean_dec(v_unused_1124_);
v___x_1103_ = v_m_1078_;
v_isShared_1104_ = v_isSharedCheck_1122_;
goto v_resetjp_1102_;
}
else
{
lean_dec(v_m_1078_);
v___x_1103_ = lean_box(0);
v_isShared_1104_ = v_isSharedCheck_1122_;
goto v_resetjp_1102_;
}
v_resetjp_1102_:
{
lean_object* v___x_1105_; lean_object* v_size_x27_1106_; lean_object* v___x_1107_; lean_object* v_buckets_x27_1108_; lean_object* v___x_1109_; lean_object* v___x_1110_; lean_object* v___x_1111_; lean_object* v___x_1112_; lean_object* v___x_1113_; uint8_t v___x_1114_; 
v___x_1105_ = lean_unsigned_to_nat(1u);
v_size_x27_1106_ = lean_nat_add(v_size_1081_, v___x_1105_);
lean_dec(v_size_1081_);
lean_inc(v_bkt_1100_);
v___x_1107_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1107_, 0, v_a_1079_);
lean_ctor_set(v___x_1107_, 1, v_b_1080_);
lean_ctor_set(v___x_1107_, 2, v_bkt_1100_);
v_buckets_x27_1108_ = lean_array_uset(v_buckets_1082_, v___x_1099_, v___x_1107_);
v___x_1109_ = lean_unsigned_to_nat(4u);
v___x_1110_ = lean_nat_mul(v_size_x27_1106_, v___x_1109_);
v___x_1111_ = lean_unsigned_to_nat(3u);
v___x_1112_ = lean_nat_div(v___x_1110_, v___x_1111_);
lean_dec(v___x_1110_);
v___x_1113_ = lean_array_get_size(v_buckets_x27_1108_);
v___x_1114_ = lean_nat_dec_le(v___x_1112_, v___x_1113_);
lean_dec(v___x_1112_);
if (v___x_1114_ == 0)
{
lean_object* v_val_1115_; lean_object* v___x_1117_; 
v_val_1115_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__2_spec__3___redArg(v_buckets_x27_1108_);
if (v_isShared_1104_ == 0)
{
lean_ctor_set(v___x_1103_, 1, v_val_1115_);
lean_ctor_set(v___x_1103_, 0, v_size_x27_1106_);
v___x_1117_ = v___x_1103_;
goto v_reusejp_1116_;
}
else
{
lean_object* v_reuseFailAlloc_1118_; 
v_reuseFailAlloc_1118_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1118_, 0, v_size_x27_1106_);
lean_ctor_set(v_reuseFailAlloc_1118_, 1, v_val_1115_);
v___x_1117_ = v_reuseFailAlloc_1118_;
goto v_reusejp_1116_;
}
v_reusejp_1116_:
{
return v___x_1117_;
}
}
else
{
lean_object* v___x_1120_; 
if (v_isShared_1104_ == 0)
{
lean_ctor_set(v___x_1103_, 1, v_buckets_x27_1108_);
lean_ctor_set(v___x_1103_, 0, v_size_x27_1106_);
v___x_1120_ = v___x_1103_;
goto v_reusejp_1119_;
}
else
{
lean_object* v_reuseFailAlloc_1121_; 
v_reuseFailAlloc_1121_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1121_, 0, v_size_x27_1106_);
lean_ctor_set(v_reuseFailAlloc_1121_, 1, v_buckets_x27_1108_);
v___x_1120_ = v_reuseFailAlloc_1121_;
goto v_reusejp_1119_;
}
v_reusejp_1119_:
{
return v___x_1120_;
}
}
}
}
else
{
lean_dec(v_b_1080_);
lean_dec_ref(v_a_1079_);
return v_m_1078_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__1___redArg(lean_object* v_m_1125_, lean_object* v_a_1126_){
_start:
{
lean_object* v_buckets_1127_; lean_object* v_fst_1128_; lean_object* v_snd_1129_; lean_object* v___x_1130_; uint64_t v___x_1131_; uint64_t v___x_1132_; uint64_t v___x_1133_; uint64_t v___x_1134_; uint64_t v___x_1135_; uint64_t v_fold_1136_; uint64_t v___x_1137_; uint64_t v___x_1138_; uint64_t v___x_1139_; size_t v___x_1140_; size_t v___x_1141_; size_t v___x_1142_; size_t v___x_1143_; size_t v___x_1144_; lean_object* v___x_1145_; uint8_t v___x_1146_; 
v_buckets_1127_ = lean_ctor_get(v_m_1125_, 1);
v_fst_1128_ = lean_ctor_get(v_a_1126_, 0);
v_snd_1129_ = lean_ctor_get(v_a_1126_, 1);
v___x_1130_ = lean_array_get_size(v_buckets_1127_);
v___x_1131_ = l_Lean_Syntax_instHashableRange_hash(v_fst_1128_);
v___x_1132_ = l_Lean_instHashableMVarId_hash(v_snd_1129_);
v___x_1133_ = lean_uint64_mix_hash(v___x_1131_, v___x_1132_);
v___x_1134_ = 32ULL;
v___x_1135_ = lean_uint64_shift_right(v___x_1133_, v___x_1134_);
v_fold_1136_ = lean_uint64_xor(v___x_1133_, v___x_1135_);
v___x_1137_ = 16ULL;
v___x_1138_ = lean_uint64_shift_right(v_fold_1136_, v___x_1137_);
v___x_1139_ = lean_uint64_xor(v_fold_1136_, v___x_1138_);
v___x_1140_ = lean_uint64_to_usize(v___x_1139_);
v___x_1141_ = lean_usize_of_nat(v___x_1130_);
v___x_1142_ = ((size_t)1ULL);
v___x_1143_ = lean_usize_sub(v___x_1141_, v___x_1142_);
v___x_1144_ = lean_usize_land(v___x_1140_, v___x_1143_);
v___x_1145_ = lean_array_uget_borrowed(v_buckets_1127_, v___x_1144_);
v___x_1146_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__1_spec__1___redArg(v_a_1126_, v___x_1145_);
return v___x_1146_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__1___redArg___boxed(lean_object* v_m_1147_, lean_object* v_a_1148_){
_start:
{
uint8_t v_res_1149_; lean_object* v_r_1150_; 
v_res_1149_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__1___redArg(v_m_1147_, v_a_1148_);
lean_dec_ref(v_a_1148_);
lean_dec_ref(v_m_1147_);
v_r_1150_ = lean_box(v_res_1149_);
return v_r_1150_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__3___redArg(lean_object* v___x_1151_, lean_object* v_fst_1152_, lean_object* v_snd_1153_, lean_object* v___x_1154_, lean_object* v_as_1155_, size_t v_sz_1156_, size_t v_i_1157_, lean_object* v_b_1158_){
_start:
{
lean_object* v_a_1161_; uint8_t v___x_1166_; 
v___x_1166_ = lean_usize_dec_lt(v_i_1157_, v_sz_1156_);
if (v___x_1166_ == 0)
{
uint8_t v_tag_1167_; 
lean_dec(v___x_1154_);
lean_dec(v_snd_1153_);
lean_dec(v_fst_1152_);
lean_dec_ref(v___x_1151_);
v_tag_1167_ = 0;
struct lean_results_1 _res = {v_b_1158_, v_tag_1167_};
return _res;
}
else
{
lean_object* v_a_1168_; lean_object* v_snd_1169_; lean_object* v_fst_1170_; lean_object* v___x_1172_; uint8_t v_isShared_1173_; uint8_t v_isSharedCheck_1206_; 
v_a_1168_ = lean_array_uget(v_as_1155_, v_i_1157_);
v_snd_1169_ = lean_ctor_get(v_a_1168_, 1);
v_fst_1170_ = lean_ctor_get(v_a_1168_, 0);
v_isSharedCheck_1206_ = !lean_is_exclusive(v_a_1168_);
if (v_isSharedCheck_1206_ == 0)
{
v___x_1172_ = v_a_1168_;
v_isShared_1173_ = v_isSharedCheck_1206_;
goto v_resetjp_1171_;
}
else
{
lean_inc(v_snd_1169_);
lean_inc(v_fst_1170_);
lean_dec(v_a_1168_);
v___x_1172_ = lean_box(0);
v_isShared_1173_ = v_isSharedCheck_1206_;
goto v_resetjp_1171_;
}
v_resetjp_1171_:
{
lean_object* v_fst_1174_; lean_object* v_snd_1175_; lean_object* v___x_1177_; uint8_t v_isShared_1178_; uint8_t v_isSharedCheck_1205_; 
v_fst_1174_ = lean_ctor_get(v_snd_1169_, 0);
v_snd_1175_ = lean_ctor_get(v_snd_1169_, 1);
v_isSharedCheck_1205_ = !lean_is_exclusive(v_snd_1169_);
if (v_isSharedCheck_1205_ == 0)
{
v___x_1177_ = v_snd_1169_;
v_isShared_1178_ = v_isSharedCheck_1205_;
goto v_resetjp_1176_;
}
else
{
lean_inc(v_snd_1175_);
lean_inc(v_fst_1174_);
lean_dec(v_snd_1169_);
v___x_1177_ = lean_box(0);
v_isShared_1178_ = v_isSharedCheck_1205_;
goto v_resetjp_1176_;
}
v_resetjp_1176_:
{
lean_object* v_fst_1179_; lean_object* v_snd_1180_; lean_object* v___x_1182_; uint8_t v_isShared_1183_; uint8_t v_isSharedCheck_1204_; 
v_fst_1179_ = lean_ctor_get(v_b_1158_, 0);
v_snd_1180_ = lean_ctor_get(v_b_1158_, 1);
v_isSharedCheck_1204_ = !lean_is_exclusive(v_b_1158_);
if (v_isSharedCheck_1204_ == 0)
{
v___x_1182_ = v_b_1158_;
v_isShared_1183_ = v_isSharedCheck_1204_;
goto v_resetjp_1181_;
}
else
{
lean_inc(v_snd_1180_);
lean_inc(v_fst_1179_);
lean_dec(v_b_1158_);
v___x_1182_ = lean_box(0);
v_isShared_1183_ = v_isSharedCheck_1204_;
goto v_resetjp_1181_;
}
v_resetjp_1181_:
{
lean_object* v___x_1185_; 
lean_inc(v_snd_1175_);
lean_inc_ref(v___x_1151_);
if (v_isShared_1183_ == 0)
{
lean_ctor_set(v___x_1182_, 1, v_snd_1175_);
lean_ctor_set(v___x_1182_, 0, v___x_1151_);
v___x_1185_ = v___x_1182_;
goto v_reusejp_1184_;
}
else
{
lean_object* v_reuseFailAlloc_1203_; 
v_reuseFailAlloc_1203_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1203_, 0, v___x_1151_);
lean_ctor_set(v_reuseFailAlloc_1203_, 1, v_snd_1175_);
v___x_1185_ = v_reuseFailAlloc_1203_;
goto v_reusejp_1184_;
}
v_reusejp_1184_:
{
uint8_t v___x_1186_; 
v___x_1186_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__1___redArg(v_snd_1180_, v___x_1185_);
if (v___x_1186_ == 0)
{
lean_object* v_env_1187_; lean_object* v_mctx_1188_; lean_object* v_opts_1189_; lean_object* v___x_1190_; lean_object* v___x_1191_; lean_object* v___x_1193_; 
v_env_1187_ = lean_ctor_get(v_fst_1170_, 0);
lean_inc_ref(v_env_1187_);
v_mctx_1188_ = lean_ctor_get(v_fst_1170_, 1);
lean_inc_ref(v_mctx_1188_);
v_opts_1189_ = lean_ctor_get(v_fst_1170_, 3);
lean_inc_ref(v_opts_1189_);
lean_dec(v_fst_1170_);
v___x_1190_ = lean_box(0);
v___x_1191_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__2___redArg(v_snd_1180_, v___x_1185_, v___x_1190_);
lean_inc(v_snd_1153_);
lean_inc(v_fst_1152_);
if (v_isShared_1173_ == 0)
{
lean_ctor_set(v___x_1172_, 1, v_snd_1153_);
lean_ctor_set(v___x_1172_, 0, v_fst_1152_);
v___x_1193_ = v___x_1172_;
goto v_reusejp_1192_;
}
else
{
lean_object* v_reuseFailAlloc_1199_; 
v_reuseFailAlloc_1199_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1199_, 0, v_fst_1152_);
lean_ctor_set(v_reuseFailAlloc_1199_, 1, v_snd_1153_);
v___x_1193_ = v_reuseFailAlloc_1199_;
goto v_reusejp_1192_;
}
v_reusejp_1192_:
{
lean_object* v___x_1194_; lean_object* v___x_1195_; lean_object* v___x_1197_; 
lean_inc(v___x_1154_);
v___x_1194_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v___x_1194_, 0, v___x_1193_);
lean_ctor_set(v___x_1194_, 1, v___x_1154_);
lean_ctor_set(v___x_1194_, 2, v_env_1187_);
lean_ctor_set(v___x_1194_, 3, v_mctx_1188_);
lean_ctor_set(v___x_1194_, 4, v_opts_1189_);
lean_ctor_set(v___x_1194_, 5, v_fst_1174_);
lean_ctor_set(v___x_1194_, 6, v_snd_1175_);
v___x_1195_ = lean_array_push(v_fst_1179_, v___x_1194_);
if (v_isShared_1178_ == 0)
{
lean_ctor_set(v___x_1177_, 1, v___x_1191_);
lean_ctor_set(v___x_1177_, 0, v___x_1195_);
v___x_1197_ = v___x_1177_;
goto v_reusejp_1196_;
}
else
{
lean_object* v_reuseFailAlloc_1198_; 
v_reuseFailAlloc_1198_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1198_, 0, v___x_1195_);
lean_ctor_set(v_reuseFailAlloc_1198_, 1, v___x_1191_);
v___x_1197_ = v_reuseFailAlloc_1198_;
goto v_reusejp_1196_;
}
v_reusejp_1196_:
{
v_a_1161_ = v___x_1197_;
goto v___jp_1160_;
}
}
}
else
{
lean_object* v___x_1201_; 
lean_dec_ref(v___x_1185_);
lean_dec(v_snd_1175_);
lean_dec(v_fst_1174_);
lean_del_object(v___x_1172_);
lean_dec(v_fst_1170_);
if (v_isShared_1178_ == 0)
{
lean_ctor_set(v___x_1177_, 1, v_snd_1180_);
lean_ctor_set(v___x_1177_, 0, v_fst_1179_);
v___x_1201_ = v___x_1177_;
goto v_reusejp_1200_;
}
else
{
lean_object* v_reuseFailAlloc_1202_; 
v_reuseFailAlloc_1202_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1202_, 0, v_fst_1179_);
lean_ctor_set(v_reuseFailAlloc_1202_, 1, v_snd_1180_);
v___x_1201_ = v_reuseFailAlloc_1202_;
goto v_reusejp_1200_;
}
v_reusejp_1200_:
{
v_a_1161_ = v___x_1201_;
goto v___jp_1160_;
}
}
}
}
}
}
}
v___jp_1160_:
{
size_t v___x_1162_; size_t v___x_1163_; 
v___x_1162_ = ((size_t)1ULL);
v___x_1163_ = lean_usize_add(v_i_1157_, v___x_1162_);
v_i_1157_ = v___x_1163_;
v_b_1158_ = v_a_1161_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__3___redArg___boxed(lean_object* v___x_1207_, lean_object* v_fst_1208_, lean_object* v_snd_1209_, lean_object* v___x_1210_, lean_object* v_as_1211_, lean_object* v_sz_1212_, lean_object* v_i_1213_, lean_object* v_b_1214_, lean_object* v___y_1215_){
_start:
{
size_t v_sz_boxed_1216_; size_t v_i_boxed_1217_; lean_object* v_res_1218_; 
v_sz_boxed_1216_ = lean_unbox_usize(v_sz_1212_);
lean_dec(v_sz_1212_);
v_i_boxed_1217_ = lean_unbox_usize(v_i_1213_);
lean_dec(v_i_1213_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__3___redArg(v___x_1207_, v_fst_1208_, v_snd_1209_, v___x_1210_, v_as_1211_, v_sz_boxed_1216_, v_i_boxed_1217_, v_b_1214_);
v_res_1218_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1218_, 0, _res.v0);
}
lean_dec_ref(v_as_1211_);
return v_res_1218_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4_spec__6___redArg___closed__0(void){
_start:
{
lean_object* v___x_1219_; lean_object* v___x_1220_; 
v___x_1219_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope_spec__1___redArg___closed__0);
v___x_1220_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1220_, 0, v___x_1219_);
return v___x_1220_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4_spec__6___redArg___closed__1(void){
_start:
{
lean_object* v___x_1221_; lean_object* v___x_1222_; lean_object* v___x_1223_; 
v___x_1221_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4_spec__6___redArg___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4_spec__6___redArg___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4_spec__6___redArg___closed__0);
v___x_1222_ = lean_unsigned_to_nat(0u);
v___x_1223_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_1223_, 0, v___x_1222_);
lean_ctor_set(v___x_1223_, 1, v___x_1222_);
lean_ctor_set(v___x_1223_, 2, v___x_1222_);
lean_ctor_set(v___x_1223_, 3, v___x_1222_);
lean_ctor_set(v___x_1223_, 4, v___x_1221_);
lean_ctor_set(v___x_1223_, 5, v___x_1221_);
lean_ctor_set(v___x_1223_, 6, v___x_1221_);
lean_ctor_set(v___x_1223_, 7, v___x_1221_);
lean_ctor_set(v___x_1223_, 8, v___x_1221_);
lean_ctor_set(v___x_1223_, 9, v___x_1221_);
lean_ctor_set(v___x_1223_, 10, v___x_1221_);
return v___x_1223_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4_spec__6___redArg___closed__2(void){
_start:
{
lean_object* v___x_1224_; lean_object* v___x_1225_; lean_object* v___x_1226_; 
v___x_1224_ = lean_unsigned_to_nat(32u);
v___x_1225_ = lean_mk_empty_array_with_capacity(v___x_1224_);
v___x_1226_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1226_, 0, v___x_1225_);
return v___x_1226_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4_spec__6___redArg___closed__3(void){
_start:
{
size_t v___x_1227_; lean_object* v___x_1228_; lean_object* v___x_1229_; lean_object* v___x_1230_; lean_object* v___x_1231_; lean_object* v___x_1232_; 
v___x_1227_ = ((size_t)5ULL);
v___x_1228_ = lean_unsigned_to_nat(0u);
v___x_1229_ = lean_unsigned_to_nat(32u);
v___x_1230_ = lean_mk_empty_array_with_capacity(v___x_1229_);
v___x_1231_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4_spec__6___redArg___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4_spec__6___redArg___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4_spec__6___redArg___closed__2);
v___x_1232_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1232_, 0, v___x_1231_);
lean_ctor_set(v___x_1232_, 1, v___x_1230_);
lean_ctor_set(v___x_1232_, 2, v___x_1228_);
lean_ctor_set(v___x_1232_, 3, v___x_1228_);
lean_ctor_set_usize(v___x_1232_, 4, v___x_1227_);
return v___x_1232_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4_spec__6___redArg___closed__4(void){
_start:
{
lean_object* v___x_1233_; lean_object* v___x_1234_; lean_object* v___x_1235_; lean_object* v___x_1236_; 
v___x_1233_ = lean_box(1);
v___x_1234_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4_spec__6___redArg___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4_spec__6___redArg___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4_spec__6___redArg___closed__3);
v___x_1235_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4_spec__6___redArg___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4_spec__6___redArg___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4_spec__6___redArg___closed__0);
v___x_1236_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1236_, 0, v___x_1235_);
lean_ctor_set(v___x_1236_, 1, v___x_1234_);
lean_ctor_set(v___x_1236_, 2, v___x_1233_);
return v___x_1236_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4_spec__6___redArg(lean_object* v_msgData_1237_, lean_object* v___y_1238_){
_start:
{
lean_object* v___x_1240_; lean_object* v_env_1241_; uint8_t v___x_1242_; lean_object* v_env_1243_; lean_object* v___x_1244_; lean_object* v___x_1245_; lean_object* v_scopes_1246_; lean_object* v___x_1247_; lean_object* v_opts_1248_; lean_object* v___x_1249_; lean_object* v___x_1250_; lean_object* v___x_1251_; lean_object* v___x_1252_; uint8_t v_tag_1253_; 
v___x_1240_ = lean_st_ref_get(v___y_1238_);
v_env_1241_ = lean_ctor_get(v___x_1240_, 0);
lean_inc_ref(v_env_1241_);
lean_dec(v___x_1240_);
v___x_1242_ = 0;
v_env_1243_ = l_Lean_Environment_setRecordingDeps(v_env_1241_, v___x_1242_);
v___x_1244_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_1245_ = lean_st_ref_get(v___y_1238_);
v_scopes_1246_ = lean_ctor_get(v___x_1245_, 2);
lean_inc(v_scopes_1246_);
lean_dec(v___x_1245_);
v___x_1247_ = l_List_head_x21___redArg(v___x_1244_, v_scopes_1246_);
lean_dec(v_scopes_1246_);
v_opts_1248_ = lean_ctor_get(v___x_1247_, 1);
lean_inc_ref(v_opts_1248_);
lean_dec(v___x_1247_);
v___x_1249_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4_spec__6___redArg___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4_spec__6___redArg___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4_spec__6___redArg___closed__1);
v___x_1250_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4_spec__6___redArg___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4_spec__6___redArg___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4_spec__6___redArg___closed__4);
v___x_1251_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1251_, 0, v_env_1243_);
lean_ctor_set(v___x_1251_, 1, v___x_1249_);
lean_ctor_set(v___x_1251_, 2, v___x_1250_);
lean_ctor_set(v___x_1251_, 3, v_opts_1248_);
v___x_1252_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1252_, 0, v___x_1251_);
lean_ctor_set(v___x_1252_, 1, v_msgData_1237_);
v_tag_1253_ = 0;
struct lean_results_1 _res = {v___x_1252_, v_tag_1253_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4_spec__6___redArg___boxed(lean_object* v_msgData_1254_, lean_object* v___y_1255_, lean_object* v___y_1256_){
_start:
{
lean_object* v_res_1257_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4_spec__6___redArg(v_msgData_1254_, v___y_1255_);
v_res_1257_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1257_, 0, _res.v0);
}
lean_dec(v___y_1255_);
return v_res_1257_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4(lean_object* v_cls_1260_, lean_object* v_msg_1261_, lean_object* v___y_1262_, lean_object* v___y_1263_){
_start:
{
lean_object* v___y_1265_; uint8_t v___y_1266_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_1262_);
v___y_1265_ = _res.v0;
v___y_1266_ = _res.v1;
}
if (v___y_1266_ == 0)
{
lean_object* v___y_1267_; uint8_t v___y_1268_; lean_object* v___x_1269_; lean_object* v_traceState_1270_; lean_object* v_env_1271_; lean_object* v_messages_1272_; lean_object* v_scopes_1273_; lean_object* v_usedQuotCtxts_1274_; lean_object* v_nextMacroScope_1275_; lean_object* v_maxRecDepth_1276_; lean_object* v_ngen_1277_; lean_object* v_auxDeclNGen_1278_; lean_object* v_infoState_1279_; lean_object* v_snapshotTasks_1280_; lean_object* v_prevLinterStates_1281_; lean_object* v_codeQualityEntryTasks_1282_; lean_object* v___x_1284_; uint8_t v_isShared_1285_; uint8_t v_isSharedCheck_1310_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4_spec__6___redArg(v_msg_1261_, v___y_1263_);
v___y_1267_ = _res.v0;
v___y_1268_ = _res.v1;
}
v___x_1269_ = lean_st_ref_take(v___y_1263_);
v_traceState_1270_ = lean_ctor_get(v___x_1269_, 9);
v_env_1271_ = lean_ctor_get(v___x_1269_, 0);
v_messages_1272_ = lean_ctor_get(v___x_1269_, 1);
v_scopes_1273_ = lean_ctor_get(v___x_1269_, 2);
v_usedQuotCtxts_1274_ = lean_ctor_get(v___x_1269_, 3);
v_nextMacroScope_1275_ = lean_ctor_get(v___x_1269_, 4);
v_maxRecDepth_1276_ = lean_ctor_get(v___x_1269_, 5);
v_ngen_1277_ = lean_ctor_get(v___x_1269_, 6);
v_auxDeclNGen_1278_ = lean_ctor_get(v___x_1269_, 7);
v_infoState_1279_ = lean_ctor_get(v___x_1269_, 8);
v_snapshotTasks_1280_ = lean_ctor_get(v___x_1269_, 10);
v_prevLinterStates_1281_ = lean_ctor_get(v___x_1269_, 11);
v_codeQualityEntryTasks_1282_ = lean_ctor_get(v___x_1269_, 12);
v_isSharedCheck_1310_ = !lean_is_exclusive(v___x_1269_);
if (v_isSharedCheck_1310_ == 0)
{
v___x_1284_ = v___x_1269_;
v_isShared_1285_ = v_isSharedCheck_1310_;
goto v_resetjp_1283_;
}
else
{
lean_inc(v_codeQualityEntryTasks_1282_);
lean_inc(v_prevLinterStates_1281_);
lean_inc(v_snapshotTasks_1280_);
lean_inc(v_traceState_1270_);
lean_inc(v_infoState_1279_);
lean_inc(v_auxDeclNGen_1278_);
lean_inc(v_ngen_1277_);
lean_inc(v_maxRecDepth_1276_);
lean_inc(v_nextMacroScope_1275_);
lean_inc(v_usedQuotCtxts_1274_);
lean_inc(v_scopes_1273_);
lean_inc(v_messages_1272_);
lean_inc(v_env_1271_);
lean_dec(v___x_1269_);
v___x_1284_ = lean_box(0);
v_isShared_1285_ = v_isSharedCheck_1310_;
goto v_resetjp_1283_;
}
v_resetjp_1283_:
{
uint64_t v_tid_1286_; lean_object* v_traces_1287_; lean_object* v___x_1289_; uint8_t v_isShared_1290_; uint8_t v_isSharedCheck_1309_; 
v_tid_1286_ = lean_ctor_get_uint64(v_traceState_1270_, sizeof(void*)*1);
v_traces_1287_ = lean_ctor_get(v_traceState_1270_, 0);
v_isSharedCheck_1309_ = !lean_is_exclusive(v_traceState_1270_);
if (v_isSharedCheck_1309_ == 0)
{
v___x_1289_ = v_traceState_1270_;
v_isShared_1290_ = v_isSharedCheck_1309_;
goto v_resetjp_1288_;
}
else
{
lean_inc(v_traces_1287_);
lean_dec(v_traceState_1270_);
v___x_1289_ = lean_box(0);
v_isShared_1290_ = v_isSharedCheck_1309_;
goto v_resetjp_1288_;
}
v_resetjp_1288_:
{
lean_object* v___x_1291_; lean_object* v___x_1292_; double v___x_1293_; uint8_t v___x_1294_; lean_object* v___x_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; lean_object* v___x_1298_; lean_object* v___x_1299_; lean_object* v___x_1300_; lean_object* v___x_1302_; 
v___x_1291_ = lean_box(0);
v___x_1292_ = lean_box(0);
v___x_1293_ = lean_float_of_bits(0ULL);
v___x_1294_ = 0;
v___x_1295_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_mkEmptyRangeStx___closed__0));
v___x_1296_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_1296_, 0, v_cls_1260_);
lean_ctor_set(v___x_1296_, 1, v___x_1292_);
lean_ctor_set(v___x_1296_, 2, v___x_1295_);
lean_ctor_set_float(v___x_1296_, sizeof(void*)*3, v___x_1293_);
lean_ctor_set_float(v___x_1296_, sizeof(void*)*3 + 8, v___x_1293_);
lean_ctor_set_uint8(v___x_1296_, sizeof(void*)*3 + 16, v___x_1294_);
v___x_1297_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4___closed__0));
v___x_1298_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_1298_, 0, v___x_1296_);
lean_ctor_set(v___x_1298_, 1, v___y_1267_);
lean_ctor_set(v___x_1298_, 2, v___x_1297_);
v___x_1299_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1299_, 0, v___y_1265_);
lean_ctor_set(v___x_1299_, 1, v___x_1298_);
v___x_1300_ = l_Lean_PersistentArray_push___redArg(v_traces_1287_, v___x_1299_);
if (v_isShared_1290_ == 0)
{
lean_ctor_set(v___x_1289_, 0, v___x_1300_);
v___x_1302_ = v___x_1289_;
goto v_reusejp_1301_;
}
else
{
lean_object* v_reuseFailAlloc_1308_; 
v_reuseFailAlloc_1308_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1308_, 0, v___x_1300_);
lean_ctor_set_uint64(v_reuseFailAlloc_1308_, sizeof(void*)*1, v_tid_1286_);
v___x_1302_ = v_reuseFailAlloc_1308_;
goto v_reusejp_1301_;
}
v_reusejp_1301_:
{
lean_object* v___x_1304_; 
if (v_isShared_1285_ == 0)
{
lean_ctor_set(v___x_1284_, 9, v___x_1302_);
v___x_1304_ = v___x_1284_;
goto v_reusejp_1303_;
}
else
{
lean_object* v_reuseFailAlloc_1307_; 
v_reuseFailAlloc_1307_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_1307_, 0, v_env_1271_);
lean_ctor_set(v_reuseFailAlloc_1307_, 1, v_messages_1272_);
lean_ctor_set(v_reuseFailAlloc_1307_, 2, v_scopes_1273_);
lean_ctor_set(v_reuseFailAlloc_1307_, 3, v_usedQuotCtxts_1274_);
lean_ctor_set(v_reuseFailAlloc_1307_, 4, v_nextMacroScope_1275_);
lean_ctor_set(v_reuseFailAlloc_1307_, 5, v_maxRecDepth_1276_);
lean_ctor_set(v_reuseFailAlloc_1307_, 6, v_ngen_1277_);
lean_ctor_set(v_reuseFailAlloc_1307_, 7, v_auxDeclNGen_1278_);
lean_ctor_set(v_reuseFailAlloc_1307_, 8, v_infoState_1279_);
lean_ctor_set(v_reuseFailAlloc_1307_, 9, v___x_1302_);
lean_ctor_set(v_reuseFailAlloc_1307_, 10, v_snapshotTasks_1280_);
lean_ctor_set(v_reuseFailAlloc_1307_, 11, v_prevLinterStates_1281_);
lean_ctor_set(v_reuseFailAlloc_1307_, 12, v_codeQualityEntryTasks_1282_);
v___x_1304_ = v_reuseFailAlloc_1307_;
goto v_reusejp_1303_;
}
v_reusejp_1303_:
{
lean_object* v___x_1305_; uint8_t v_tag_1306_; 
v___x_1305_ = lean_st_ref_put(v___y_1263_, v___x_1304_);
v_tag_1306_ = 0;
struct lean_results_1 _res = {v___x_1291_, v_tag_1306_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_1311_; 
lean_dec_ref(v_msg_1261_);
lean_dec(v_cls_1260_);
v_tag_1311_ = 1;
struct lean_results_1 _res = {v___y_1265_, v_tag_1311_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4___boxed(lean_object* v_cls_1312_, lean_object* v_msg_1313_, lean_object* v___y_1314_, lean_object* v___y_1315_, lean_object* v___y_1316_){
_start:
{
lean_object* v_res_1317_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4(v_cls_1312_, v_msg_1313_, v___y_1314_, v___y_1315_);
v_res_1317_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1317_, 0, _res.v0);
}
lean_dec(v___y_1315_);
lean_dec_ref(v___y_1314_);
return v_res_1317_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__3(void){
_start:
{
lean_object* v___x_1322_; lean_object* v___x_1323_; lean_object* v___x_1324_; 
v___x_1322_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__0_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2_));
v___x_1323_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__2));
v___x_1324_ = l_Lean_Name_append(v___x_1323_, v___x_1322_);
return v___x_1324_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__5(void){
_start:
{
lean_object* v___x_1326_; lean_object* v___x_1327_; 
v___x_1326_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__4));
v___x_1327_ = l_Lean_stringToMessageData(v___x_1326_);
return v___x_1327_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__7(void){
_start:
{
lean_object* v___x_1329_; lean_object* v___x_1330_; 
v___x_1329_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__6));
v___x_1330_ = l_Lean_stringToMessageData(v___x_1329_);
return v___x_1330_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__9(void){
_start:
{
lean_object* v___x_1332_; lean_object* v___x_1333_; 
v___x_1332_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__8));
v___x_1333_ = l_Lean_stringToMessageData(v___x_1332_);
return v___x_1333_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__11(void){
_start:
{
lean_object* v___x_1335_; lean_object* v___x_1336_; 
v___x_1335_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__10));
v___x_1336_ = l_Lean_stringToMessageData(v___x_1335_);
return v___x_1336_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13(lean_object* v___x_1337_, lean_object* v_val_1338_, lean_object* v_cmd_1339_, uint8_t v_onUnsolved_1340_, uint8_t v___y_1341_, lean_object* v_as_1342_, size_t v_sz_1343_, size_t v_i_1344_, lean_object* v_b_1345_, lean_object* v___y_1346_, lean_object* v___y_1347_){
_start:
{
uint8_t v___x_1349_; 
v___x_1349_ = lean_usize_dec_lt(v_i_1344_, v_sz_1343_);
if (v___x_1349_ == 0)
{
uint8_t v_tag_1350_; 
lean_dec(v_cmd_1339_);
v_tag_1350_ = 0;
struct lean_results_1 _res = {v_b_1345_, v_tag_1350_};
return _res;
}
else
{
lean_object* v_snd_1351_; lean_object* v___x_1353_; uint8_t v_isShared_1354_; uint8_t v_isSharedCheck_1481_; 
v_snd_1351_ = lean_ctor_get(v_b_1345_, 1);
v_isSharedCheck_1481_ = !lean_is_exclusive(v_b_1345_);
if (v_isSharedCheck_1481_ == 0)
{
lean_object* v_unused_1482_; 
v_unused_1482_ = lean_ctor_get(v_b_1345_, 0);
lean_dec(v_unused_1482_);
v___x_1353_ = v_b_1345_;
v_isShared_1354_ = v_isSharedCheck_1481_;
goto v_resetjp_1352_;
}
else
{
lean_inc(v_snd_1351_);
lean_dec(v_b_1345_);
v___x_1353_ = lean_box(0);
v_isShared_1354_ = v_isSharedCheck_1481_;
goto v_resetjp_1352_;
}
v_resetjp_1352_:
{
lean_object* v_fst_1355_; lean_object* v_snd_1356_; lean_object* v___x_1358_; uint8_t v_isShared_1359_; uint8_t v_isSharedCheck_1480_; 
v_fst_1355_ = lean_ctor_get(v_snd_1351_, 0);
v_snd_1356_ = lean_ctor_get(v_snd_1351_, 1);
v_isSharedCheck_1480_ = !lean_is_exclusive(v_snd_1351_);
if (v_isSharedCheck_1480_ == 0)
{
v___x_1358_ = v_snd_1351_;
v_isShared_1359_ = v_isSharedCheck_1480_;
goto v_resetjp_1357_;
}
else
{
lean_inc(v_snd_1356_);
lean_inc(v_fst_1355_);
lean_dec(v_snd_1351_);
v___x_1358_ = lean_box(0);
v_isShared_1359_ = v_isSharedCheck_1480_;
goto v_resetjp_1357_;
}
v_resetjp_1357_:
{
lean_object* v_a_1360_; lean_object* v_pos_1361_; lean_object* v_endPos_1362_; uint8_t v_severity_1363_; lean_object* v_data_1364_; lean_object* v___x_1365_; lean_object* v_a_1367_; 
v_a_1360_ = lean_array_uget_borrowed(v_as_1342_, v_i_1344_);
v_pos_1361_ = lean_ctor_get(v_a_1360_, 1);
v_endPos_1362_ = lean_ctor_get(v_a_1360_, 2);
lean_inc(v_endPos_1362_);
v_severity_1363_ = lean_ctor_get_uint8(v_a_1360_, sizeof(void*)*5 + 1);
v_data_1364_ = lean_ctor_get(v_a_1360_, 4);
v___x_1365_ = lean_box(0);
if (v_severity_1363_ == 2)
{
lean_object* v___f_1381_; uint8_t v___x_1382_; 
v___f_1381_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__0));
lean_inc(v_data_1364_);
v___x_1382_ = l_Lean_MessageData_hasTag(v___f_1381_, v_data_1364_);
if (v___x_1382_ == 0)
{
lean_object* v___x_1383_; 
lean_dec(v_endPos_1362_);
lean_del_object(v___x_1353_);
v___x_1383_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1383_, 0, v_fst_1355_);
lean_ctor_set(v___x_1383_, 1, v_snd_1356_);
v_a_1367_ = v___x_1383_;
goto v___jp_1366_;
}
else
{
if (lean_obj_tag(v_endPos_1362_) == 1)
{
lean_object* v_val_1384_; lean_object* v___x_1386_; uint8_t v_isShared_1387_; uint8_t v_isSharedCheck_1477_; 
v_val_1384_ = lean_ctor_get(v_endPos_1362_, 0);
v_isSharedCheck_1477_ = !lean_is_exclusive(v_endPos_1362_);
if (v_isSharedCheck_1477_ == 0)
{
v___x_1386_ = v_endPos_1362_;
v_isShared_1387_ = v_isSharedCheck_1477_;
goto v_resetjp_1385_;
}
else
{
lean_inc(v_val_1384_);
lean_dec(v_endPos_1362_);
v___x_1386_ = lean_box(0);
v_isShared_1387_ = v_isSharedCheck_1477_;
goto v_resetjp_1385_;
}
v_resetjp_1385_:
{
lean_object* v___x_1388_; lean_object* v___x_1389_; lean_object* v___x_1390_; uint8_t v___x_1391_; uint8_t v___x_1392_; 
lean_inc_ref(v_pos_1361_);
v___x_1388_ = l_Lean_FileMap_ofPosition(v___x_1337_, v_pos_1361_);
v___x_1389_ = l_Lean_FileMap_ofPosition(v___x_1337_, v_val_1384_);
lean_inc(v___x_1389_);
lean_inc(v___x_1388_);
v___x_1390_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1390_, 0, v___x_1388_);
lean_ctor_set(v___x_1390_, 1, v___x_1389_);
v___x_1391_ = 0;
v___x_1392_ = l_Lean_Syntax_Range_includes(v_val_1338_, v___x_1390_, v___x_1391_, v___x_1391_);
if (v___x_1392_ == 0)
{
lean_object* v___x_1393_; 
lean_dec_ref_known(v___x_1390_, 2);
lean_dec(v___x_1389_);
lean_dec(v___x_1388_);
lean_del_object(v___x_1386_);
lean_del_object(v___x_1353_);
v___x_1393_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1393_, 0, v_fst_1355_);
lean_ctor_set(v___x_1393_, 1, v_snd_1356_);
v_a_1367_ = v___x_1393_;
goto v___jp_1366_;
}
else
{
lean_object* v___x_1394_; 
lean_inc(v_cmd_1339_);
lean_inc_ref(v___x_1390_);
v___x_1394_ = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_findTacticSeqBody_walkAndFind(v___x_1390_, v_cmd_1339_);
if (lean_obj_tag(v___x_1394_) == 1)
{
lean_object* v_val_1395_; lean_object* v_fst_1396_; lean_object* v_snd_1397_; lean_object* v___x_1399_; uint8_t v_isShared_1400_; uint8_t v_isSharedCheck_1447_; 
lean_dec(v___x_1389_);
lean_dec(v___x_1388_);
lean_del_object(v___x_1386_);
v_val_1395_ = lean_ctor_get(v___x_1394_, 0);
lean_inc(v_val_1395_);
lean_dec_ref_known(v___x_1394_, 1);
v_fst_1396_ = lean_ctor_get(v_val_1395_, 0);
v_snd_1397_ = lean_ctor_get(v_val_1395_, 1);
v_isSharedCheck_1447_ = !lean_is_exclusive(v_val_1395_);
if (v_isSharedCheck_1447_ == 0)
{
v___x_1399_ = v_val_1395_;
v_isShared_1400_ = v_isSharedCheck_1447_;
goto v_resetjp_1398_;
}
else
{
lean_inc(v_snd_1397_);
lean_inc(v_fst_1396_);
lean_dec(v_val_1395_);
v___x_1399_ = lean_box(0);
v_isShared_1400_ = v_isSharedCheck_1447_;
goto v_resetjp_1398_;
}
v_resetjp_1398_:
{
lean_object* v___y_1402_; lean_object* v___y_1403_; lean_object* v___y_1404_; lean_object* v___y_1405_; uint8_t v___y_1445_; lean_object* v___x_1446_; 
v___x_1446_ = l_Lean_Syntax_getPos_x3f(v_fst_1396_, v___x_1391_);
if (!lean_is_scalar(v___x_1446_))
{
lean_dec_ref_known(v___x_1446_, 1);
v___y_1445_ = v___x_1391_;
goto v___jp_1444_;
}
else
{
v___y_1445_ = v___x_1392_;
goto v___jp_1444_;
}
v___jp_1401_:
{
lean_object* v___x_1407_; 
if (v_isShared_1400_ == 0)
{
lean_ctor_set(v___x_1399_, 1, v_snd_1356_);
lean_ctor_set(v___x_1399_, 0, v_fst_1355_);
v___x_1407_ = v___x_1399_;
goto v_reusejp_1406_;
}
else
{
lean_object* v_reuseFailAlloc_1422_; 
v_reuseFailAlloc_1422_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1422_, 0, v_fst_1355_);
lean_ctor_set(v_reuseFailAlloc_1422_, 1, v_snd_1356_);
v___x_1407_ = v_reuseFailAlloc_1422_;
goto v_reusejp_1406_;
}
v_reusejp_1406_:
{
size_t v_sz_1408_; size_t v___x_1409_; lean_object* v___y_1410_; uint8_t v___y_1411_; 
v_sz_1408_ = lean_array_size(v___y_1403_);
v___x_1409_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__3___redArg(v___x_1390_, v_fst_1396_, v_snd_1397_, v___y_1402_, v___y_1403_, v_sz_1408_, v___x_1409_, v___x_1407_);
v___y_1410_ = _res.v0;
v___y_1411_ = _res.v1;
}
lean_dec_ref(v___y_1403_);
if (v___y_1411_ == 0)
{
lean_object* v_fst_1412_; lean_object* v_snd_1413_; lean_object* v___x_1415_; uint8_t v_isShared_1416_; uint8_t v_isSharedCheck_1420_; 
v_fst_1412_ = lean_ctor_get(v___y_1410_, 0);
v_snd_1413_ = lean_ctor_get(v___y_1410_, 1);
v_isSharedCheck_1420_ = !lean_is_exclusive(v___y_1410_);
if (v_isSharedCheck_1420_ == 0)
{
v___x_1415_ = v___y_1410_;
v_isShared_1416_ = v_isSharedCheck_1420_;
goto v_resetjp_1414_;
}
else
{
lean_inc(v_snd_1413_);
lean_inc(v_fst_1412_);
lean_dec(v___y_1410_);
v___x_1415_ = lean_box(0);
v_isShared_1416_ = v_isSharedCheck_1420_;
goto v_resetjp_1414_;
}
v_resetjp_1414_:
{
lean_object* v___x_1418_; 
if (v_isShared_1416_ == 0)
{
v___x_1418_ = v___x_1415_;
goto v_reusejp_1417_;
}
else
{
lean_object* v_reuseFailAlloc_1419_; 
v_reuseFailAlloc_1419_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1419_, 0, v_fst_1412_);
lean_ctor_set(v_reuseFailAlloc_1419_, 1, v_snd_1413_);
v___x_1418_ = v_reuseFailAlloc_1419_;
goto v_reusejp_1417_;
}
v_reusejp_1417_:
{
v_a_1367_ = v___x_1418_;
goto v___jp_1366_;
}
}
}
else
{
uint8_t v_tag_1421_; 
lean_del_object(v___x_1358_);
lean_dec(v_cmd_1339_);
v_tag_1421_ = 1;
struct lean_results_1 _res = {v___y_1410_, v_tag_1421_};
return _res;
}
}
}
v___jp_1423_:
{
lean_object* v___x_1424_; lean_object* v___x_1425_; lean_object* v___x_1426_; lean_object* v___x_1427_; uint8_t v___x_1428_; 
lean_inc_ref(v___x_1390_);
v___x_1424_ = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_mkRangeStx(v___x_1390_);
v___x_1425_ = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectGoalsAndCtxFromMessage(v_data_1364_);
v___x_1426_ = lean_array_get_size(v___x_1425_);
v___x_1427_ = lean_unsigned_to_nat(0u);
v___x_1428_ = lean_nat_dec_eq(v___x_1426_, v___x_1427_);
if (v___x_1428_ == 0)
{
v___y_1402_ = v___x_1424_;
v___y_1403_ = v___x_1425_;
v___y_1404_ = v___y_1346_;
v___y_1405_ = v___y_1347_;
goto v___jp_1401_;
}
else
{
lean_object* v___x_1429_; lean_object* v___x_1430_; lean_object* v___x_1431_; lean_object* v___x_1432_; lean_object* v___x_1433_; lean_object* v_scopes_1434_; lean_object* v___x_1435_; lean_object* v_opts_1436_; uint8_t v_hasTrace_1437_; 
v___x_1429_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__0_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2_));
v___x_1430_ = l_Lean_inheritedTraceOptions;
v___x_1431_ = lean_st_ref_get(v___x_1430_);
v___x_1432_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_1433_ = lean_st_ref_get(v___y_1347_);
v_scopes_1434_ = lean_ctor_get(v___x_1433_, 2);
lean_inc(v_scopes_1434_);
lean_dec(v___x_1433_);
v___x_1435_ = l_List_head_x21___redArg(v___x_1432_, v_scopes_1434_);
lean_dec(v_scopes_1434_);
v_opts_1436_ = lean_ctor_get(v___x_1435_, 1);
lean_inc_ref(v_opts_1436_);
lean_dec(v___x_1435_);
v_hasTrace_1437_ = lean_ctor_get_uint8(v_opts_1436_, sizeof(void*)*1);
if (v_hasTrace_1437_ == 0)
{
lean_dec_ref(v_opts_1436_);
lean_dec(v___x_1431_);
v___y_1402_ = v___x_1424_;
v___y_1403_ = v___x_1425_;
v___y_1404_ = v___y_1346_;
v___y_1405_ = v___y_1347_;
goto v___jp_1401_;
}
else
{
lean_object* v___x_1438_; uint8_t v___x_1439_; 
v___x_1438_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__3);
v___x_1439_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___x_1431_, v_opts_1436_, v___x_1438_);
lean_dec_ref(v_opts_1436_);
lean_dec(v___x_1431_);
if (v___x_1439_ == 0)
{
v___y_1402_ = v___x_1424_;
v___y_1403_ = v___x_1425_;
v___y_1404_ = v___y_1346_;
v___y_1405_ = v___y_1347_;
goto v___jp_1401_;
}
else
{
lean_object* v___x_1440_; lean_object* v___y_1441_; uint8_t v___y_1442_; 
v___x_1440_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__5, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__5_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__5);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4(v___x_1429_, v___x_1440_, v___y_1346_, v___y_1347_);
v___y_1441_ = _res.v0;
v___y_1442_ = _res.v1;
}
if (v___y_1442_ == 0)
{
lean_dec(v___y_1441_);
v___y_1402_ = v___x_1424_;
v___y_1403_ = v___x_1425_;
v___y_1404_ = v___y_1346_;
v___y_1405_ = v___y_1347_;
goto v___jp_1401_;
}
else
{
uint8_t v_tag_1443_; 
lean_dec_ref(v___x_1425_);
lean_dec(v___x_1424_);
lean_del_object(v___x_1399_);
lean_dec(v_snd_1397_);
lean_dec(v_fst_1396_);
lean_dec_ref_known(v___x_1390_, 2);
lean_del_object(v___x_1358_);
lean_dec(v_snd_1356_);
lean_dec(v_fst_1355_);
lean_dec(v_cmd_1339_);
v_tag_1443_ = 1;
struct lean_results_1 _res = {v___y_1441_, v_tag_1443_};
return _res;
}
}
}
}
}
v___jp_1444_:
{
if (v_onUnsolved_1340_ == 0)
{
if (v___y_1341_ == 0)
{
lean_del_object(v___x_1399_);
lean_dec(v_snd_1397_);
lean_dec(v_fst_1396_);
lean_dec_ref_known(v___x_1390_, 2);
goto v___jp_1375_;
}
else
{
if (v___y_1445_ == 0)
{
lean_del_object(v___x_1399_);
lean_dec(v_snd_1397_);
lean_dec(v_fst_1396_);
lean_dec_ref_known(v___x_1390_, 2);
goto v___jp_1375_;
}
else
{
lean_del_object(v___x_1353_);
goto v___jp_1423_;
}
}
}
else
{
lean_del_object(v___x_1353_);
goto v___jp_1423_;
}
}
}
}
else
{
lean_object* v___x_1448_; lean_object* v___x_1449_; lean_object* v___x_1450_; lean_object* v___x_1451_; lean_object* v___x_1452_; lean_object* v_scopes_1453_; lean_object* v___x_1454_; lean_object* v_opts_1455_; uint8_t v_hasTrace_1456_; 
lean_dec(v___x_1394_);
lean_dec_ref_known(v___x_1390_, 2);
lean_del_object(v___x_1353_);
v___x_1448_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__0_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2_));
v___x_1449_ = l_Lean_inheritedTraceOptions;
v___x_1450_ = lean_st_ref_get(v___x_1449_);
v___x_1451_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_1452_ = lean_st_ref_get(v___y_1347_);
v_scopes_1453_ = lean_ctor_get(v___x_1452_, 2);
lean_inc(v_scopes_1453_);
lean_dec(v___x_1452_);
v___x_1454_ = l_List_head_x21___redArg(v___x_1451_, v_scopes_1453_);
lean_dec(v_scopes_1453_);
v_opts_1455_ = lean_ctor_get(v___x_1454_, 1);
lean_inc_ref(v_opts_1455_);
lean_dec(v___x_1454_);
v_hasTrace_1456_ = lean_ctor_get_uint8(v_opts_1455_, sizeof(void*)*1);
if (v_hasTrace_1456_ == 0)
{
lean_dec_ref(v_opts_1455_);
lean_dec(v___x_1450_);
lean_dec(v___x_1389_);
lean_dec(v___x_1388_);
lean_del_object(v___x_1386_);
goto v___jp_1379_;
}
else
{
lean_object* v___x_1457_; uint8_t v___x_1458_; 
v___x_1457_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__3);
v___x_1458_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___x_1450_, v_opts_1455_, v___x_1457_);
lean_dec_ref(v_opts_1455_);
lean_dec(v___x_1450_);
if (v___x_1458_ == 0)
{
lean_dec(v___x_1389_);
lean_dec(v___x_1388_);
lean_del_object(v___x_1386_);
goto v___jp_1379_;
}
else
{
lean_object* v___x_1459_; lean_object* v___x_1460_; lean_object* v___x_1462_; 
v___x_1459_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__7, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__7_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__7);
v___x_1460_ = l_Nat_reprFast(v___x_1388_);
lean_dec(v___x_1388_);
if (v_isShared_1387_ == 0)
{
lean_ctor_set_tag(v___x_1386_, 3);
lean_ctor_set(v___x_1386_, 0, v___x_1460_);
v___x_1462_ = v___x_1386_;
goto v_reusejp_1461_;
}
else
{
lean_object* v_reuseFailAlloc_1476_; 
v_reuseFailAlloc_1476_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1476_, 0, v___x_1460_);
v___x_1462_ = v_reuseFailAlloc_1476_;
goto v_reusejp_1461_;
}
v_reusejp_1461_:
{
lean_object* v___x_1463_; lean_object* v___x_1464_; lean_object* v___x_1465_; lean_object* v___x_1466_; lean_object* v___x_1467_; lean_object* v___x_1468_; lean_object* v___x_1469_; lean_object* v___x_1470_; lean_object* v___x_1471_; lean_object* v___x_1472_; lean_object* v___y_1473_; uint8_t v___y_1474_; 
v___x_1463_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1463_, 0, v___x_1462_);
v___x_1464_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1464_, 0, v___x_1459_);
lean_ctor_set(v___x_1464_, 1, v___x_1463_);
v___x_1465_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__9, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__9_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__9);
v___x_1466_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1466_, 0, v___x_1464_);
lean_ctor_set(v___x_1466_, 1, v___x_1465_);
v___x_1467_ = l_Nat_reprFast(v___x_1389_);
lean_dec(v___x_1389_);
v___x_1468_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1468_, 0, v___x_1467_);
v___x_1469_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1469_, 0, v___x_1468_);
v___x_1470_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1470_, 0, v___x_1466_);
lean_ctor_set(v___x_1470_, 1, v___x_1469_);
v___x_1471_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__11, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__11_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__11);
v___x_1472_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1472_, 0, v___x_1470_);
lean_ctor_set(v___x_1472_, 1, v___x_1471_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4(v___x_1448_, v___x_1472_, v___y_1346_, v___y_1347_);
v___y_1473_ = _res.v0;
v___y_1474_ = _res.v1;
}
if (v___y_1474_ == 0)
{
lean_dec(v___y_1473_);
goto v___jp_1379_;
}
else
{
uint8_t v_tag_1475_; 
lean_del_object(v___x_1358_);
lean_dec(v_snd_1356_);
lean_dec(v_fst_1355_);
lean_dec(v_cmd_1339_);
v_tag_1475_ = 1;
struct lean_results_1 _res = {v___y_1473_, v_tag_1475_};
return _res;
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
lean_object* v___x_1478_; 
lean_dec(v_endPos_1362_);
lean_del_object(v___x_1353_);
v___x_1478_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1478_, 0, v_fst_1355_);
lean_ctor_set(v___x_1478_, 1, v_snd_1356_);
v_a_1367_ = v___x_1478_;
goto v___jp_1366_;
}
}
}
else
{
lean_object* v___x_1479_; 
lean_dec(v_endPos_1362_);
lean_del_object(v___x_1353_);
v___x_1479_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1479_, 0, v_fst_1355_);
lean_ctor_set(v___x_1479_, 1, v_snd_1356_);
v_a_1367_ = v___x_1479_;
goto v___jp_1366_;
}
v___jp_1366_:
{
lean_object* v___x_1369_; 
if (v_isShared_1359_ == 0)
{
lean_ctor_set(v___x_1358_, 1, v_a_1367_);
lean_ctor_set(v___x_1358_, 0, v___x_1365_);
v___x_1369_ = v___x_1358_;
goto v_reusejp_1368_;
}
else
{
lean_object* v_reuseFailAlloc_1374_; 
v_reuseFailAlloc_1374_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1374_, 0, v___x_1365_);
lean_ctor_set(v_reuseFailAlloc_1374_, 1, v_a_1367_);
v___x_1369_ = v_reuseFailAlloc_1374_;
goto v_reusejp_1368_;
}
v_reusejp_1368_:
{
size_t v___x_1370_; size_t v___x_1371_; 
v___x_1370_ = ((size_t)1ULL);
v___x_1371_ = lean_usize_add(v_i_1344_, v___x_1370_);
v_i_1344_ = v___x_1371_;
v_b_1345_ = v___x_1369_;
goto _start;
}
}
v___jp_1375_:
{
lean_object* v___x_1377_; 
if (v_isShared_1354_ == 0)
{
lean_ctor_set(v___x_1353_, 1, v_snd_1356_);
lean_ctor_set(v___x_1353_, 0, v_fst_1355_);
v___x_1377_ = v___x_1353_;
goto v_reusejp_1376_;
}
else
{
lean_object* v_reuseFailAlloc_1378_; 
v_reuseFailAlloc_1378_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1378_, 0, v_fst_1355_);
lean_ctor_set(v_reuseFailAlloc_1378_, 1, v_snd_1356_);
v___x_1377_ = v_reuseFailAlloc_1378_;
goto v_reusejp_1376_;
}
v_reusejp_1376_:
{
v_a_1367_ = v___x_1377_;
goto v___jp_1366_;
}
}
v___jp_1379_:
{
lean_object* v___x_1380_; 
v___x_1380_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1380_, 0, v_fst_1355_);
lean_ctor_set(v___x_1380_, 1, v_snd_1356_);
v_a_1367_ = v___x_1380_;
goto v___jp_1366_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___boxed(lean_object* v___x_1483_, lean_object* v_val_1484_, lean_object* v_cmd_1485_, lean_object* v_onUnsolved_1486_, lean_object* v___y_1487_, lean_object* v_as_1488_, lean_object* v_sz_1489_, lean_object* v_i_1490_, lean_object* v_b_1491_, lean_object* v___y_1492_, lean_object* v___y_1493_, lean_object* v___y_1494_){
_start:
{
uint8_t v_onUnsolved_boxed_1495_; uint8_t v___y_10415__boxed_1496_; size_t v_sz_boxed_1497_; size_t v_i_boxed_1498_; lean_object* v_res_1499_; 
v_onUnsolved_boxed_1495_ = lean_unbox(v_onUnsolved_1486_);
v___y_10415__boxed_1496_ = lean_unbox(v___y_1487_);
v_sz_boxed_1497_ = lean_unbox_usize(v_sz_1489_);
lean_dec(v_sz_1489_);
v_i_boxed_1498_ = lean_unbox_usize(v_i_1490_);
lean_dec(v_i_1490_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13(v___x_1483_, v_val_1484_, v_cmd_1485_, v_onUnsolved_boxed_1495_, v___y_10415__boxed_1496_, v_as_1488_, v_sz_boxed_1497_, v_i_boxed_1498_, v_b_1491_, v___y_1492_, v___y_1493_);
v_res_1499_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1499_, 0, _res.v0);
}
lean_dec(v___y_1493_);
lean_dec_ref(v___y_1492_);
lean_dec_ref(v_as_1488_);
lean_dec_ref(v_val_1484_);
lean_dec_ref(v___x_1483_);
return v_res_1499_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9(lean_object* v___x_1500_, lean_object* v_val_1501_, lean_object* v_cmd_1502_, uint8_t v_onUnsolved_1503_, uint8_t v___y_1504_, lean_object* v_as_1505_, size_t v_sz_1506_, size_t v_i_1507_, lean_object* v_b_1508_, lean_object* v___y_1509_, lean_object* v___y_1510_){
_start:
{
uint8_t v___x_1512_; 
v___x_1512_ = lean_usize_dec_lt(v_i_1507_, v_sz_1506_);
if (v___x_1512_ == 0)
{
uint8_t v_tag_1513_; 
lean_dec(v_cmd_1502_);
v_tag_1513_ = 0;
struct lean_results_1 _res = {v_b_1508_, v_tag_1513_};
return _res;
}
else
{
lean_object* v_snd_1514_; lean_object* v___x_1516_; uint8_t v_isShared_1517_; uint8_t v_isSharedCheck_1644_; 
v_snd_1514_ = lean_ctor_get(v_b_1508_, 1);
v_isSharedCheck_1644_ = !lean_is_exclusive(v_b_1508_);
if (v_isSharedCheck_1644_ == 0)
{
lean_object* v_unused_1645_; 
v_unused_1645_ = lean_ctor_get(v_b_1508_, 0);
lean_dec(v_unused_1645_);
v___x_1516_ = v_b_1508_;
v_isShared_1517_ = v_isSharedCheck_1644_;
goto v_resetjp_1515_;
}
else
{
lean_inc(v_snd_1514_);
lean_dec(v_b_1508_);
v___x_1516_ = lean_box(0);
v_isShared_1517_ = v_isSharedCheck_1644_;
goto v_resetjp_1515_;
}
v_resetjp_1515_:
{
lean_object* v_fst_1518_; lean_object* v_snd_1519_; lean_object* v___x_1521_; uint8_t v_isShared_1522_; uint8_t v_isSharedCheck_1643_; 
v_fst_1518_ = lean_ctor_get(v_snd_1514_, 0);
v_snd_1519_ = lean_ctor_get(v_snd_1514_, 1);
v_isSharedCheck_1643_ = !lean_is_exclusive(v_snd_1514_);
if (v_isSharedCheck_1643_ == 0)
{
v___x_1521_ = v_snd_1514_;
v_isShared_1522_ = v_isSharedCheck_1643_;
goto v_resetjp_1520_;
}
else
{
lean_inc(v_snd_1519_);
lean_inc(v_fst_1518_);
lean_dec(v_snd_1514_);
v___x_1521_ = lean_box(0);
v_isShared_1522_ = v_isSharedCheck_1643_;
goto v_resetjp_1520_;
}
v_resetjp_1520_:
{
lean_object* v_a_1523_; lean_object* v_pos_1524_; lean_object* v_endPos_1525_; uint8_t v_severity_1526_; lean_object* v_data_1527_; lean_object* v___x_1528_; lean_object* v_a_1530_; 
v_a_1523_ = lean_array_uget_borrowed(v_as_1505_, v_i_1507_);
v_pos_1524_ = lean_ctor_get(v_a_1523_, 1);
v_endPos_1525_ = lean_ctor_get(v_a_1523_, 2);
lean_inc(v_endPos_1525_);
v_severity_1526_ = lean_ctor_get_uint8(v_a_1523_, sizeof(void*)*5 + 1);
v_data_1527_ = lean_ctor_get(v_a_1523_, 4);
v___x_1528_ = lean_box(0);
if (v_severity_1526_ == 2)
{
lean_object* v___f_1544_; uint8_t v___x_1545_; 
v___f_1544_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__0));
lean_inc(v_data_1527_);
v___x_1545_ = l_Lean_MessageData_hasTag(v___f_1544_, v_data_1527_);
if (v___x_1545_ == 0)
{
lean_object* v___x_1546_; 
lean_dec(v_endPos_1525_);
lean_del_object(v___x_1516_);
v___x_1546_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1546_, 0, v_fst_1518_);
lean_ctor_set(v___x_1546_, 1, v_snd_1519_);
v_a_1530_ = v___x_1546_;
goto v___jp_1529_;
}
else
{
if (lean_obj_tag(v_endPos_1525_) == 1)
{
lean_object* v_val_1547_; lean_object* v___x_1549_; uint8_t v_isShared_1550_; uint8_t v_isSharedCheck_1640_; 
v_val_1547_ = lean_ctor_get(v_endPos_1525_, 0);
v_isSharedCheck_1640_ = !lean_is_exclusive(v_endPos_1525_);
if (v_isSharedCheck_1640_ == 0)
{
v___x_1549_ = v_endPos_1525_;
v_isShared_1550_ = v_isSharedCheck_1640_;
goto v_resetjp_1548_;
}
else
{
lean_inc(v_val_1547_);
lean_dec(v_endPos_1525_);
v___x_1549_ = lean_box(0);
v_isShared_1550_ = v_isSharedCheck_1640_;
goto v_resetjp_1548_;
}
v_resetjp_1548_:
{
lean_object* v___x_1551_; lean_object* v___x_1552_; lean_object* v___x_1553_; uint8_t v___x_1554_; uint8_t v___x_1555_; 
lean_inc_ref(v_pos_1524_);
v___x_1551_ = l_Lean_FileMap_ofPosition(v___x_1500_, v_pos_1524_);
v___x_1552_ = l_Lean_FileMap_ofPosition(v___x_1500_, v_val_1547_);
lean_inc(v___x_1552_);
lean_inc(v___x_1551_);
v___x_1553_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1553_, 0, v___x_1551_);
lean_ctor_set(v___x_1553_, 1, v___x_1552_);
v___x_1554_ = 0;
v___x_1555_ = l_Lean_Syntax_Range_includes(v_val_1501_, v___x_1553_, v___x_1554_, v___x_1554_);
if (v___x_1555_ == 0)
{
lean_object* v___x_1556_; 
lean_dec_ref_known(v___x_1553_, 2);
lean_dec(v___x_1552_);
lean_dec(v___x_1551_);
lean_del_object(v___x_1549_);
lean_del_object(v___x_1516_);
v___x_1556_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1556_, 0, v_fst_1518_);
lean_ctor_set(v___x_1556_, 1, v_snd_1519_);
v_a_1530_ = v___x_1556_;
goto v___jp_1529_;
}
else
{
lean_object* v___x_1557_; 
lean_inc(v_cmd_1502_);
lean_inc_ref(v___x_1553_);
v___x_1557_ = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_findTacticSeqBody_walkAndFind(v___x_1553_, v_cmd_1502_);
if (lean_obj_tag(v___x_1557_) == 1)
{
lean_object* v_val_1558_; lean_object* v_fst_1559_; lean_object* v_snd_1560_; lean_object* v___x_1562_; uint8_t v_isShared_1563_; uint8_t v_isSharedCheck_1610_; 
lean_dec(v___x_1552_);
lean_dec(v___x_1551_);
lean_del_object(v___x_1549_);
v_val_1558_ = lean_ctor_get(v___x_1557_, 0);
lean_inc(v_val_1558_);
lean_dec_ref_known(v___x_1557_, 1);
v_fst_1559_ = lean_ctor_get(v_val_1558_, 0);
v_snd_1560_ = lean_ctor_get(v_val_1558_, 1);
v_isSharedCheck_1610_ = !lean_is_exclusive(v_val_1558_);
if (v_isSharedCheck_1610_ == 0)
{
v___x_1562_ = v_val_1558_;
v_isShared_1563_ = v_isSharedCheck_1610_;
goto v_resetjp_1561_;
}
else
{
lean_inc(v_snd_1560_);
lean_inc(v_fst_1559_);
lean_dec(v_val_1558_);
v___x_1562_ = lean_box(0);
v_isShared_1563_ = v_isSharedCheck_1610_;
goto v_resetjp_1561_;
}
v_resetjp_1561_:
{
lean_object* v___y_1565_; lean_object* v___y_1566_; lean_object* v___y_1567_; lean_object* v___y_1568_; uint8_t v___y_1608_; lean_object* v___x_1609_; 
v___x_1609_ = l_Lean_Syntax_getPos_x3f(v_fst_1559_, v___x_1554_);
if (!lean_is_scalar(v___x_1609_))
{
lean_dec_ref_known(v___x_1609_, 1);
v___y_1608_ = v___x_1554_;
goto v___jp_1607_;
}
else
{
v___y_1608_ = v___x_1555_;
goto v___jp_1607_;
}
v___jp_1564_:
{
lean_object* v___x_1570_; 
if (v_isShared_1563_ == 0)
{
lean_ctor_set(v___x_1562_, 1, v_snd_1519_);
lean_ctor_set(v___x_1562_, 0, v_fst_1518_);
v___x_1570_ = v___x_1562_;
goto v_reusejp_1569_;
}
else
{
lean_object* v_reuseFailAlloc_1585_; 
v_reuseFailAlloc_1585_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1585_, 0, v_fst_1518_);
lean_ctor_set(v_reuseFailAlloc_1585_, 1, v_snd_1519_);
v___x_1570_ = v_reuseFailAlloc_1585_;
goto v_reusejp_1569_;
}
v_reusejp_1569_:
{
size_t v_sz_1571_; size_t v___x_1572_; lean_object* v___y_1573_; uint8_t v___y_1574_; 
v_sz_1571_ = lean_array_size(v___y_1565_);
v___x_1572_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__3___redArg(v___x_1553_, v_fst_1559_, v_snd_1560_, v___y_1566_, v___y_1565_, v_sz_1571_, v___x_1572_, v___x_1570_);
v___y_1573_ = _res.v0;
v___y_1574_ = _res.v1;
}
lean_dec_ref(v___y_1565_);
if (v___y_1574_ == 0)
{
lean_object* v_fst_1575_; lean_object* v_snd_1576_; lean_object* v___x_1578_; uint8_t v_isShared_1579_; uint8_t v_isSharedCheck_1583_; 
v_fst_1575_ = lean_ctor_get(v___y_1573_, 0);
v_snd_1576_ = lean_ctor_get(v___y_1573_, 1);
v_isSharedCheck_1583_ = !lean_is_exclusive(v___y_1573_);
if (v_isSharedCheck_1583_ == 0)
{
v___x_1578_ = v___y_1573_;
v_isShared_1579_ = v_isSharedCheck_1583_;
goto v_resetjp_1577_;
}
else
{
lean_inc(v_snd_1576_);
lean_inc(v_fst_1575_);
lean_dec(v___y_1573_);
v___x_1578_ = lean_box(0);
v_isShared_1579_ = v_isSharedCheck_1583_;
goto v_resetjp_1577_;
}
v_resetjp_1577_:
{
lean_object* v___x_1581_; 
if (v_isShared_1579_ == 0)
{
v___x_1581_ = v___x_1578_;
goto v_reusejp_1580_;
}
else
{
lean_object* v_reuseFailAlloc_1582_; 
v_reuseFailAlloc_1582_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1582_, 0, v_fst_1575_);
lean_ctor_set(v_reuseFailAlloc_1582_, 1, v_snd_1576_);
v___x_1581_ = v_reuseFailAlloc_1582_;
goto v_reusejp_1580_;
}
v_reusejp_1580_:
{
v_a_1530_ = v___x_1581_;
goto v___jp_1529_;
}
}
}
else
{
uint8_t v_tag_1584_; 
lean_del_object(v___x_1521_);
lean_dec(v_cmd_1502_);
v_tag_1584_ = 1;
struct lean_results_1 _res = {v___y_1573_, v_tag_1584_};
return _res;
}
}
}
v___jp_1586_:
{
lean_object* v___x_1587_; lean_object* v___x_1588_; lean_object* v___x_1589_; lean_object* v___x_1590_; uint8_t v___x_1591_; 
lean_inc_ref(v___x_1553_);
v___x_1587_ = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_mkRangeStx(v___x_1553_);
v___x_1588_ = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectGoalsAndCtxFromMessage(v_data_1527_);
v___x_1589_ = lean_array_get_size(v___x_1588_);
v___x_1590_ = lean_unsigned_to_nat(0u);
v___x_1591_ = lean_nat_dec_eq(v___x_1589_, v___x_1590_);
if (v___x_1591_ == 0)
{
v___y_1565_ = v___x_1588_;
v___y_1566_ = v___x_1587_;
v___y_1567_ = v___y_1509_;
v___y_1568_ = v___y_1510_;
goto v___jp_1564_;
}
else
{
lean_object* v___x_1592_; lean_object* v___x_1593_; lean_object* v___x_1594_; lean_object* v___x_1595_; lean_object* v___x_1596_; lean_object* v_scopes_1597_; lean_object* v___x_1598_; lean_object* v_opts_1599_; uint8_t v_hasTrace_1600_; 
v___x_1592_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__0_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2_));
v___x_1593_ = l_Lean_inheritedTraceOptions;
v___x_1594_ = lean_st_ref_get(v___x_1593_);
v___x_1595_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_1596_ = lean_st_ref_get(v___y_1510_);
v_scopes_1597_ = lean_ctor_get(v___x_1596_, 2);
lean_inc(v_scopes_1597_);
lean_dec(v___x_1596_);
v___x_1598_ = l_List_head_x21___redArg(v___x_1595_, v_scopes_1597_);
lean_dec(v_scopes_1597_);
v_opts_1599_ = lean_ctor_get(v___x_1598_, 1);
lean_inc_ref(v_opts_1599_);
lean_dec(v___x_1598_);
v_hasTrace_1600_ = lean_ctor_get_uint8(v_opts_1599_, sizeof(void*)*1);
if (v_hasTrace_1600_ == 0)
{
lean_dec_ref(v_opts_1599_);
lean_dec(v___x_1594_);
v___y_1565_ = v___x_1588_;
v___y_1566_ = v___x_1587_;
v___y_1567_ = v___y_1509_;
v___y_1568_ = v___y_1510_;
goto v___jp_1564_;
}
else
{
lean_object* v___x_1601_; uint8_t v___x_1602_; 
v___x_1601_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__3);
v___x_1602_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___x_1594_, v_opts_1599_, v___x_1601_);
lean_dec_ref(v_opts_1599_);
lean_dec(v___x_1594_);
if (v___x_1602_ == 0)
{
v___y_1565_ = v___x_1588_;
v___y_1566_ = v___x_1587_;
v___y_1567_ = v___y_1509_;
v___y_1568_ = v___y_1510_;
goto v___jp_1564_;
}
else
{
lean_object* v___x_1603_; lean_object* v___y_1604_; uint8_t v___y_1605_; 
v___x_1603_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__5, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__5_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__5);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4(v___x_1592_, v___x_1603_, v___y_1509_, v___y_1510_);
v___y_1604_ = _res.v0;
v___y_1605_ = _res.v1;
}
if (v___y_1605_ == 0)
{
lean_dec(v___y_1604_);
v___y_1565_ = v___x_1588_;
v___y_1566_ = v___x_1587_;
v___y_1567_ = v___y_1509_;
v___y_1568_ = v___y_1510_;
goto v___jp_1564_;
}
else
{
uint8_t v_tag_1606_; 
lean_dec_ref(v___x_1588_);
lean_dec(v___x_1587_);
lean_del_object(v___x_1562_);
lean_dec(v_snd_1560_);
lean_dec(v_fst_1559_);
lean_dec_ref_known(v___x_1553_, 2);
lean_del_object(v___x_1521_);
lean_dec(v_snd_1519_);
lean_dec(v_fst_1518_);
lean_dec(v_cmd_1502_);
v_tag_1606_ = 1;
struct lean_results_1 _res = {v___y_1604_, v_tag_1606_};
return _res;
}
}
}
}
}
v___jp_1607_:
{
if (v_onUnsolved_1503_ == 0)
{
if (v___y_1504_ == 0)
{
lean_del_object(v___x_1562_);
lean_dec(v_snd_1560_);
lean_dec(v_fst_1559_);
lean_dec_ref_known(v___x_1553_, 2);
goto v___jp_1538_;
}
else
{
if (v___y_1608_ == 0)
{
lean_del_object(v___x_1562_);
lean_dec(v_snd_1560_);
lean_dec(v_fst_1559_);
lean_dec_ref_known(v___x_1553_, 2);
goto v___jp_1538_;
}
else
{
lean_del_object(v___x_1516_);
goto v___jp_1586_;
}
}
}
else
{
lean_del_object(v___x_1516_);
goto v___jp_1586_;
}
}
}
}
else
{
lean_object* v___x_1611_; lean_object* v___x_1612_; lean_object* v___x_1613_; lean_object* v___x_1614_; lean_object* v___x_1615_; lean_object* v_scopes_1616_; lean_object* v___x_1617_; lean_object* v_opts_1618_; uint8_t v_hasTrace_1619_; 
lean_dec(v___x_1557_);
lean_dec_ref_known(v___x_1553_, 2);
lean_del_object(v___x_1516_);
v___x_1611_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__0_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2_));
v___x_1612_ = l_Lean_inheritedTraceOptions;
v___x_1613_ = lean_st_ref_get(v___x_1612_);
v___x_1614_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_1615_ = lean_st_ref_get(v___y_1510_);
v_scopes_1616_ = lean_ctor_get(v___x_1615_, 2);
lean_inc(v_scopes_1616_);
lean_dec(v___x_1615_);
v___x_1617_ = l_List_head_x21___redArg(v___x_1614_, v_scopes_1616_);
lean_dec(v_scopes_1616_);
v_opts_1618_ = lean_ctor_get(v___x_1617_, 1);
lean_inc_ref(v_opts_1618_);
lean_dec(v___x_1617_);
v_hasTrace_1619_ = lean_ctor_get_uint8(v_opts_1618_, sizeof(void*)*1);
if (v_hasTrace_1619_ == 0)
{
lean_dec_ref(v_opts_1618_);
lean_dec(v___x_1613_);
lean_dec(v___x_1552_);
lean_dec(v___x_1551_);
lean_del_object(v___x_1549_);
goto v___jp_1542_;
}
else
{
lean_object* v___x_1620_; uint8_t v___x_1621_; 
v___x_1620_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__3);
v___x_1621_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___x_1613_, v_opts_1618_, v___x_1620_);
lean_dec_ref(v_opts_1618_);
lean_dec(v___x_1613_);
if (v___x_1621_ == 0)
{
lean_dec(v___x_1552_);
lean_dec(v___x_1551_);
lean_del_object(v___x_1549_);
goto v___jp_1542_;
}
else
{
lean_object* v___x_1622_; lean_object* v___x_1623_; lean_object* v___x_1625_; 
v___x_1622_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__7, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__7_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__7);
v___x_1623_ = l_Nat_reprFast(v___x_1551_);
lean_dec(v___x_1551_);
if (v_isShared_1550_ == 0)
{
lean_ctor_set_tag(v___x_1549_, 3);
lean_ctor_set(v___x_1549_, 0, v___x_1623_);
v___x_1625_ = v___x_1549_;
goto v_reusejp_1624_;
}
else
{
lean_object* v_reuseFailAlloc_1639_; 
v_reuseFailAlloc_1639_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1639_, 0, v___x_1623_);
v___x_1625_ = v_reuseFailAlloc_1639_;
goto v_reusejp_1624_;
}
v_reusejp_1624_:
{
lean_object* v___x_1626_; lean_object* v___x_1627_; lean_object* v___x_1628_; lean_object* v___x_1629_; lean_object* v___x_1630_; lean_object* v___x_1631_; lean_object* v___x_1632_; lean_object* v___x_1633_; lean_object* v___x_1634_; lean_object* v___x_1635_; lean_object* v___y_1636_; uint8_t v___y_1637_; 
v___x_1626_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1626_, 0, v___x_1625_);
v___x_1627_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1627_, 0, v___x_1622_);
lean_ctor_set(v___x_1627_, 1, v___x_1626_);
v___x_1628_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__9, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__9_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__9);
v___x_1629_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1629_, 0, v___x_1627_);
lean_ctor_set(v___x_1629_, 1, v___x_1628_);
v___x_1630_ = l_Nat_reprFast(v___x_1552_);
lean_dec(v___x_1552_);
v___x_1631_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1631_, 0, v___x_1630_);
v___x_1632_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1632_, 0, v___x_1631_);
v___x_1633_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1633_, 0, v___x_1629_);
lean_ctor_set(v___x_1633_, 1, v___x_1632_);
v___x_1634_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__11, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__11_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__11);
v___x_1635_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1635_, 0, v___x_1633_);
lean_ctor_set(v___x_1635_, 1, v___x_1634_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4(v___x_1611_, v___x_1635_, v___y_1509_, v___y_1510_);
v___y_1636_ = _res.v0;
v___y_1637_ = _res.v1;
}
if (v___y_1637_ == 0)
{
lean_dec(v___y_1636_);
goto v___jp_1542_;
}
else
{
uint8_t v_tag_1638_; 
lean_del_object(v___x_1521_);
lean_dec(v_snd_1519_);
lean_dec(v_fst_1518_);
lean_dec(v_cmd_1502_);
v_tag_1638_ = 1;
struct lean_results_1 _res = {v___y_1636_, v_tag_1638_};
return _res;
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
lean_object* v___x_1641_; 
lean_dec(v_endPos_1525_);
lean_del_object(v___x_1516_);
v___x_1641_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1641_, 0, v_fst_1518_);
lean_ctor_set(v___x_1641_, 1, v_snd_1519_);
v_a_1530_ = v___x_1641_;
goto v___jp_1529_;
}
}
}
else
{
lean_object* v___x_1642_; 
lean_dec(v_endPos_1525_);
lean_del_object(v___x_1516_);
v___x_1642_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1642_, 0, v_fst_1518_);
lean_ctor_set(v___x_1642_, 1, v_snd_1519_);
v_a_1530_ = v___x_1642_;
goto v___jp_1529_;
}
v___jp_1529_:
{
lean_object* v___x_1532_; 
if (v_isShared_1522_ == 0)
{
lean_ctor_set(v___x_1521_, 1, v_a_1530_);
lean_ctor_set(v___x_1521_, 0, v___x_1528_);
v___x_1532_ = v___x_1521_;
goto v_reusejp_1531_;
}
else
{
lean_object* v_reuseFailAlloc_1537_; 
v_reuseFailAlloc_1537_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1537_, 0, v___x_1528_);
lean_ctor_set(v_reuseFailAlloc_1537_, 1, v_a_1530_);
v___x_1532_ = v_reuseFailAlloc_1537_;
goto v_reusejp_1531_;
}
v_reusejp_1531_:
{
size_t v___x_1533_; size_t v___x_1534_; 
v___x_1533_ = ((size_t)1ULL);
v___x_1534_ = lean_usize_add(v_i_1507_, v___x_1533_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13(v___x_1500_, v_val_1501_, v_cmd_1502_, v_onUnsolved_1503_, v___y_1504_, v_as_1505_, v_sz_1506_, v___x_1534_, v___x_1532_, v___y_1509_, v___y_1510_);
}
}
v___jp_1538_:
{
lean_object* v___x_1540_; 
if (v_isShared_1517_ == 0)
{
lean_ctor_set(v___x_1516_, 1, v_snd_1519_);
lean_ctor_set(v___x_1516_, 0, v_fst_1518_);
v___x_1540_ = v___x_1516_;
goto v_reusejp_1539_;
}
else
{
lean_object* v_reuseFailAlloc_1541_; 
v_reuseFailAlloc_1541_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1541_, 0, v_fst_1518_);
lean_ctor_set(v_reuseFailAlloc_1541_, 1, v_snd_1519_);
v___x_1540_ = v_reuseFailAlloc_1541_;
goto v_reusejp_1539_;
}
v_reusejp_1539_:
{
v_a_1530_ = v___x_1540_;
goto v___jp_1529_;
}
}
v___jp_1542_:
{
lean_object* v___x_1543_; 
v___x_1543_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1543_, 0, v_fst_1518_);
lean_ctor_set(v___x_1543_, 1, v_snd_1519_);
v_a_1530_ = v___x_1543_;
goto v___jp_1529_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9___boxed(lean_object* v___x_1646_, lean_object* v_val_1647_, lean_object* v_cmd_1648_, lean_object* v_onUnsolved_1649_, lean_object* v___y_1650_, lean_object* v_as_1651_, lean_object* v_sz_1652_, lean_object* v_i_1653_, lean_object* v_b_1654_, lean_object* v___y_1655_, lean_object* v___y_1656_, lean_object* v___y_1657_){
_start:
{
uint8_t v_onUnsolved_boxed_1658_; uint8_t v___y_10730__boxed_1659_; size_t v_sz_boxed_1660_; size_t v_i_boxed_1661_; lean_object* v_res_1662_; 
v_onUnsolved_boxed_1658_ = lean_unbox(v_onUnsolved_1649_);
v___y_10730__boxed_1659_ = lean_unbox(v___y_1650_);
v_sz_boxed_1660_ = lean_unbox_usize(v_sz_1652_);
lean_dec(v_sz_1652_);
v_i_boxed_1661_ = lean_unbox_usize(v_i_1653_);
lean_dec(v_i_1653_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9(v___x_1646_, v_val_1647_, v_cmd_1648_, v_onUnsolved_boxed_1658_, v___y_10730__boxed_1659_, v_as_1651_, v_sz_boxed_1660_, v_i_boxed_1661_, v_b_1654_, v___y_1655_, v___y_1656_);
v_res_1662_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1662_, 0, _res.v0);
}
lean_dec(v___y_1656_);
lean_dec_ref(v___y_1655_);
lean_dec_ref(v_as_1651_);
lean_dec_ref(v_val_1647_);
lean_dec_ref(v___x_1646_);
return v_res_1662_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__8_spec__11_spec__13(lean_object* v___x_1663_, lean_object* v_val_1664_, lean_object* v_cmd_1665_, uint8_t v_onUnsolved_1666_, uint8_t v___y_1667_, lean_object* v_as_1668_, size_t v_sz_1669_, size_t v_i_1670_, lean_object* v_b_1671_, lean_object* v___y_1672_, lean_object* v___y_1673_){
_start:
{
uint8_t v___x_1675_; 
v___x_1675_ = lean_usize_dec_lt(v_i_1670_, v_sz_1669_);
if (v___x_1675_ == 0)
{
uint8_t v_tag_1676_; 
lean_dec(v_cmd_1665_);
v_tag_1676_ = 0;
struct lean_results_1 _res = {v_b_1671_, v_tag_1676_};
return _res;
}
else
{
lean_object* v_snd_1677_; lean_object* v___x_1679_; uint8_t v_isShared_1680_; uint8_t v_isSharedCheck_1807_; 
v_snd_1677_ = lean_ctor_get(v_b_1671_, 1);
v_isSharedCheck_1807_ = !lean_is_exclusive(v_b_1671_);
if (v_isSharedCheck_1807_ == 0)
{
lean_object* v_unused_1808_; 
v_unused_1808_ = lean_ctor_get(v_b_1671_, 0);
lean_dec(v_unused_1808_);
v___x_1679_ = v_b_1671_;
v_isShared_1680_ = v_isSharedCheck_1807_;
goto v_resetjp_1678_;
}
else
{
lean_inc(v_snd_1677_);
lean_dec(v_b_1671_);
v___x_1679_ = lean_box(0);
v_isShared_1680_ = v_isSharedCheck_1807_;
goto v_resetjp_1678_;
}
v_resetjp_1678_:
{
lean_object* v_fst_1681_; lean_object* v_snd_1682_; lean_object* v___x_1684_; uint8_t v_isShared_1685_; uint8_t v_isSharedCheck_1806_; 
v_fst_1681_ = lean_ctor_get(v_snd_1677_, 0);
v_snd_1682_ = lean_ctor_get(v_snd_1677_, 1);
v_isSharedCheck_1806_ = !lean_is_exclusive(v_snd_1677_);
if (v_isSharedCheck_1806_ == 0)
{
v___x_1684_ = v_snd_1677_;
v_isShared_1685_ = v_isSharedCheck_1806_;
goto v_resetjp_1683_;
}
else
{
lean_inc(v_snd_1682_);
lean_inc(v_fst_1681_);
lean_dec(v_snd_1677_);
v___x_1684_ = lean_box(0);
v_isShared_1685_ = v_isSharedCheck_1806_;
goto v_resetjp_1683_;
}
v_resetjp_1683_:
{
lean_object* v_a_1686_; lean_object* v_pos_1687_; lean_object* v_endPos_1688_; uint8_t v_severity_1689_; lean_object* v_data_1690_; lean_object* v___x_1691_; lean_object* v_a_1693_; 
v_a_1686_ = lean_array_uget_borrowed(v_as_1668_, v_i_1670_);
v_pos_1687_ = lean_ctor_get(v_a_1686_, 1);
v_endPos_1688_ = lean_ctor_get(v_a_1686_, 2);
lean_inc(v_endPos_1688_);
v_severity_1689_ = lean_ctor_get_uint8(v_a_1686_, sizeof(void*)*5 + 1);
v_data_1690_ = lean_ctor_get(v_a_1686_, 4);
v___x_1691_ = lean_box(0);
if (v_severity_1689_ == 2)
{
lean_object* v___f_1707_; uint8_t v___x_1708_; 
v___f_1707_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__0));
lean_inc(v_data_1690_);
v___x_1708_ = l_Lean_MessageData_hasTag(v___f_1707_, v_data_1690_);
if (v___x_1708_ == 0)
{
lean_object* v___x_1709_; 
lean_dec(v_endPos_1688_);
lean_del_object(v___x_1679_);
v___x_1709_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1709_, 0, v_fst_1681_);
lean_ctor_set(v___x_1709_, 1, v_snd_1682_);
v_a_1693_ = v___x_1709_;
goto v___jp_1692_;
}
else
{
if (lean_obj_tag(v_endPos_1688_) == 1)
{
lean_object* v_val_1710_; lean_object* v___x_1712_; uint8_t v_isShared_1713_; uint8_t v_isSharedCheck_1803_; 
v_val_1710_ = lean_ctor_get(v_endPos_1688_, 0);
v_isSharedCheck_1803_ = !lean_is_exclusive(v_endPos_1688_);
if (v_isSharedCheck_1803_ == 0)
{
v___x_1712_ = v_endPos_1688_;
v_isShared_1713_ = v_isSharedCheck_1803_;
goto v_resetjp_1711_;
}
else
{
lean_inc(v_val_1710_);
lean_dec(v_endPos_1688_);
v___x_1712_ = lean_box(0);
v_isShared_1713_ = v_isSharedCheck_1803_;
goto v_resetjp_1711_;
}
v_resetjp_1711_:
{
lean_object* v___x_1714_; lean_object* v___x_1715_; lean_object* v___x_1716_; uint8_t v___x_1717_; uint8_t v___x_1718_; 
lean_inc_ref(v_pos_1687_);
v___x_1714_ = l_Lean_FileMap_ofPosition(v___x_1663_, v_pos_1687_);
v___x_1715_ = l_Lean_FileMap_ofPosition(v___x_1663_, v_val_1710_);
lean_inc(v___x_1715_);
lean_inc(v___x_1714_);
v___x_1716_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1716_, 0, v___x_1714_);
lean_ctor_set(v___x_1716_, 1, v___x_1715_);
v___x_1717_ = 0;
v___x_1718_ = l_Lean_Syntax_Range_includes(v_val_1664_, v___x_1716_, v___x_1717_, v___x_1717_);
if (v___x_1718_ == 0)
{
lean_object* v___x_1719_; 
lean_dec_ref_known(v___x_1716_, 2);
lean_dec(v___x_1715_);
lean_dec(v___x_1714_);
lean_del_object(v___x_1712_);
lean_del_object(v___x_1679_);
v___x_1719_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1719_, 0, v_fst_1681_);
lean_ctor_set(v___x_1719_, 1, v_snd_1682_);
v_a_1693_ = v___x_1719_;
goto v___jp_1692_;
}
else
{
lean_object* v___x_1720_; 
lean_inc(v_cmd_1665_);
lean_inc_ref(v___x_1716_);
v___x_1720_ = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_findTacticSeqBody_walkAndFind(v___x_1716_, v_cmd_1665_);
if (lean_obj_tag(v___x_1720_) == 1)
{
lean_object* v_val_1721_; lean_object* v_fst_1722_; lean_object* v_snd_1723_; lean_object* v___x_1725_; uint8_t v_isShared_1726_; uint8_t v_isSharedCheck_1773_; 
lean_dec(v___x_1715_);
lean_dec(v___x_1714_);
lean_del_object(v___x_1712_);
v_val_1721_ = lean_ctor_get(v___x_1720_, 0);
lean_inc(v_val_1721_);
lean_dec_ref_known(v___x_1720_, 1);
v_fst_1722_ = lean_ctor_get(v_val_1721_, 0);
v_snd_1723_ = lean_ctor_get(v_val_1721_, 1);
v_isSharedCheck_1773_ = !lean_is_exclusive(v_val_1721_);
if (v_isSharedCheck_1773_ == 0)
{
v___x_1725_ = v_val_1721_;
v_isShared_1726_ = v_isSharedCheck_1773_;
goto v_resetjp_1724_;
}
else
{
lean_inc(v_snd_1723_);
lean_inc(v_fst_1722_);
lean_dec(v_val_1721_);
v___x_1725_ = lean_box(0);
v_isShared_1726_ = v_isSharedCheck_1773_;
goto v_resetjp_1724_;
}
v_resetjp_1724_:
{
lean_object* v___y_1728_; lean_object* v___y_1729_; lean_object* v___y_1730_; lean_object* v___y_1731_; uint8_t v___y_1771_; lean_object* v___x_1772_; 
v___x_1772_ = l_Lean_Syntax_getPos_x3f(v_fst_1722_, v___x_1717_);
if (!lean_is_scalar(v___x_1772_))
{
lean_dec_ref_known(v___x_1772_, 1);
v___y_1771_ = v___x_1717_;
goto v___jp_1770_;
}
else
{
v___y_1771_ = v___x_1718_;
goto v___jp_1770_;
}
v___jp_1727_:
{
lean_object* v___x_1733_; 
if (v_isShared_1726_ == 0)
{
lean_ctor_set(v___x_1725_, 1, v_snd_1682_);
lean_ctor_set(v___x_1725_, 0, v_fst_1681_);
v___x_1733_ = v___x_1725_;
goto v_reusejp_1732_;
}
else
{
lean_object* v_reuseFailAlloc_1748_; 
v_reuseFailAlloc_1748_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1748_, 0, v_fst_1681_);
lean_ctor_set(v_reuseFailAlloc_1748_, 1, v_snd_1682_);
v___x_1733_ = v_reuseFailAlloc_1748_;
goto v_reusejp_1732_;
}
v_reusejp_1732_:
{
size_t v_sz_1734_; size_t v___x_1735_; lean_object* v___y_1736_; uint8_t v___y_1737_; 
v_sz_1734_ = lean_array_size(v___y_1728_);
v___x_1735_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__3___redArg(v___x_1716_, v_fst_1722_, v_snd_1723_, v___y_1729_, v___y_1728_, v_sz_1734_, v___x_1735_, v___x_1733_);
v___y_1736_ = _res.v0;
v___y_1737_ = _res.v1;
}
lean_dec_ref(v___y_1728_);
if (v___y_1737_ == 0)
{
lean_object* v_fst_1738_; lean_object* v_snd_1739_; lean_object* v___x_1741_; uint8_t v_isShared_1742_; uint8_t v_isSharedCheck_1746_; 
v_fst_1738_ = lean_ctor_get(v___y_1736_, 0);
v_snd_1739_ = lean_ctor_get(v___y_1736_, 1);
v_isSharedCheck_1746_ = !lean_is_exclusive(v___y_1736_);
if (v_isSharedCheck_1746_ == 0)
{
v___x_1741_ = v___y_1736_;
v_isShared_1742_ = v_isSharedCheck_1746_;
goto v_resetjp_1740_;
}
else
{
lean_inc(v_snd_1739_);
lean_inc(v_fst_1738_);
lean_dec(v___y_1736_);
v___x_1741_ = lean_box(0);
v_isShared_1742_ = v_isSharedCheck_1746_;
goto v_resetjp_1740_;
}
v_resetjp_1740_:
{
lean_object* v___x_1744_; 
if (v_isShared_1742_ == 0)
{
v___x_1744_ = v___x_1741_;
goto v_reusejp_1743_;
}
else
{
lean_object* v_reuseFailAlloc_1745_; 
v_reuseFailAlloc_1745_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1745_, 0, v_fst_1738_);
lean_ctor_set(v_reuseFailAlloc_1745_, 1, v_snd_1739_);
v___x_1744_ = v_reuseFailAlloc_1745_;
goto v_reusejp_1743_;
}
v_reusejp_1743_:
{
v_a_1693_ = v___x_1744_;
goto v___jp_1692_;
}
}
}
else
{
uint8_t v_tag_1747_; 
lean_del_object(v___x_1684_);
lean_dec(v_cmd_1665_);
v_tag_1747_ = 1;
struct lean_results_1 _res = {v___y_1736_, v_tag_1747_};
return _res;
}
}
}
v___jp_1749_:
{
lean_object* v___x_1750_; lean_object* v___x_1751_; lean_object* v___x_1752_; lean_object* v___x_1753_; uint8_t v___x_1754_; 
lean_inc_ref(v___x_1716_);
v___x_1750_ = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_mkRangeStx(v___x_1716_);
v___x_1751_ = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectGoalsAndCtxFromMessage(v_data_1690_);
v___x_1752_ = lean_array_get_size(v___x_1751_);
v___x_1753_ = lean_unsigned_to_nat(0u);
v___x_1754_ = lean_nat_dec_eq(v___x_1752_, v___x_1753_);
if (v___x_1754_ == 0)
{
v___y_1728_ = v___x_1751_;
v___y_1729_ = v___x_1750_;
v___y_1730_ = v___y_1672_;
v___y_1731_ = v___y_1673_;
goto v___jp_1727_;
}
else
{
lean_object* v___x_1755_; lean_object* v___x_1756_; lean_object* v___x_1757_; lean_object* v___x_1758_; lean_object* v___x_1759_; lean_object* v_scopes_1760_; lean_object* v___x_1761_; lean_object* v_opts_1762_; uint8_t v_hasTrace_1763_; 
v___x_1755_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__0_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2_));
v___x_1756_ = l_Lean_inheritedTraceOptions;
v___x_1757_ = lean_st_ref_get(v___x_1756_);
v___x_1758_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_1759_ = lean_st_ref_get(v___y_1673_);
v_scopes_1760_ = lean_ctor_get(v___x_1759_, 2);
lean_inc(v_scopes_1760_);
lean_dec(v___x_1759_);
v___x_1761_ = l_List_head_x21___redArg(v___x_1758_, v_scopes_1760_);
lean_dec(v_scopes_1760_);
v_opts_1762_ = lean_ctor_get(v___x_1761_, 1);
lean_inc_ref(v_opts_1762_);
lean_dec(v___x_1761_);
v_hasTrace_1763_ = lean_ctor_get_uint8(v_opts_1762_, sizeof(void*)*1);
if (v_hasTrace_1763_ == 0)
{
lean_dec_ref(v_opts_1762_);
lean_dec(v___x_1757_);
v___y_1728_ = v___x_1751_;
v___y_1729_ = v___x_1750_;
v___y_1730_ = v___y_1672_;
v___y_1731_ = v___y_1673_;
goto v___jp_1727_;
}
else
{
lean_object* v___x_1764_; uint8_t v___x_1765_; 
v___x_1764_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__3);
v___x_1765_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___x_1757_, v_opts_1762_, v___x_1764_);
lean_dec_ref(v_opts_1762_);
lean_dec(v___x_1757_);
if (v___x_1765_ == 0)
{
v___y_1728_ = v___x_1751_;
v___y_1729_ = v___x_1750_;
v___y_1730_ = v___y_1672_;
v___y_1731_ = v___y_1673_;
goto v___jp_1727_;
}
else
{
lean_object* v___x_1766_; lean_object* v___y_1767_; uint8_t v___y_1768_; 
v___x_1766_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__5, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__5_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__5);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4(v___x_1755_, v___x_1766_, v___y_1672_, v___y_1673_);
v___y_1767_ = _res.v0;
v___y_1768_ = _res.v1;
}
if (v___y_1768_ == 0)
{
lean_dec(v___y_1767_);
v___y_1728_ = v___x_1751_;
v___y_1729_ = v___x_1750_;
v___y_1730_ = v___y_1672_;
v___y_1731_ = v___y_1673_;
goto v___jp_1727_;
}
else
{
uint8_t v_tag_1769_; 
lean_dec_ref(v___x_1751_);
lean_dec(v___x_1750_);
lean_del_object(v___x_1725_);
lean_dec(v_snd_1723_);
lean_dec(v_fst_1722_);
lean_dec_ref_known(v___x_1716_, 2);
lean_del_object(v___x_1684_);
lean_dec(v_snd_1682_);
lean_dec(v_fst_1681_);
lean_dec(v_cmd_1665_);
v_tag_1769_ = 1;
struct lean_results_1 _res = {v___y_1767_, v_tag_1769_};
return _res;
}
}
}
}
}
v___jp_1770_:
{
if (v_onUnsolved_1666_ == 0)
{
if (v___y_1667_ == 0)
{
lean_del_object(v___x_1725_);
lean_dec(v_snd_1723_);
lean_dec(v_fst_1722_);
lean_dec_ref_known(v___x_1716_, 2);
goto v___jp_1701_;
}
else
{
if (v___y_1771_ == 0)
{
lean_del_object(v___x_1725_);
lean_dec(v_snd_1723_);
lean_dec(v_fst_1722_);
lean_dec_ref_known(v___x_1716_, 2);
goto v___jp_1701_;
}
else
{
lean_del_object(v___x_1679_);
goto v___jp_1749_;
}
}
}
else
{
lean_del_object(v___x_1679_);
goto v___jp_1749_;
}
}
}
}
else
{
lean_object* v___x_1774_; lean_object* v___x_1775_; lean_object* v___x_1776_; lean_object* v___x_1777_; lean_object* v___x_1778_; lean_object* v_scopes_1779_; lean_object* v___x_1780_; lean_object* v_opts_1781_; uint8_t v_hasTrace_1782_; 
lean_dec(v___x_1720_);
lean_dec_ref_known(v___x_1716_, 2);
lean_del_object(v___x_1679_);
v___x_1774_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__0_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2_));
v___x_1775_ = l_Lean_inheritedTraceOptions;
v___x_1776_ = lean_st_ref_get(v___x_1775_);
v___x_1777_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_1778_ = lean_st_ref_get(v___y_1673_);
v_scopes_1779_ = lean_ctor_get(v___x_1778_, 2);
lean_inc(v_scopes_1779_);
lean_dec(v___x_1778_);
v___x_1780_ = l_List_head_x21___redArg(v___x_1777_, v_scopes_1779_);
lean_dec(v_scopes_1779_);
v_opts_1781_ = lean_ctor_get(v___x_1780_, 1);
lean_inc_ref(v_opts_1781_);
lean_dec(v___x_1780_);
v_hasTrace_1782_ = lean_ctor_get_uint8(v_opts_1781_, sizeof(void*)*1);
if (v_hasTrace_1782_ == 0)
{
lean_dec_ref(v_opts_1781_);
lean_dec(v___x_1776_);
lean_dec(v___x_1715_);
lean_dec(v___x_1714_);
lean_del_object(v___x_1712_);
goto v___jp_1705_;
}
else
{
lean_object* v___x_1783_; uint8_t v___x_1784_; 
v___x_1783_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__3);
v___x_1784_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___x_1776_, v_opts_1781_, v___x_1783_);
lean_dec_ref(v_opts_1781_);
lean_dec(v___x_1776_);
if (v___x_1784_ == 0)
{
lean_dec(v___x_1715_);
lean_dec(v___x_1714_);
lean_del_object(v___x_1712_);
goto v___jp_1705_;
}
else
{
lean_object* v___x_1785_; lean_object* v___x_1786_; lean_object* v___x_1788_; 
v___x_1785_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__7, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__7_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__7);
v___x_1786_ = l_Nat_reprFast(v___x_1714_);
lean_dec(v___x_1714_);
if (v_isShared_1713_ == 0)
{
lean_ctor_set_tag(v___x_1712_, 3);
lean_ctor_set(v___x_1712_, 0, v___x_1786_);
v___x_1788_ = v___x_1712_;
goto v_reusejp_1787_;
}
else
{
lean_object* v_reuseFailAlloc_1802_; 
v_reuseFailAlloc_1802_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1802_, 0, v___x_1786_);
v___x_1788_ = v_reuseFailAlloc_1802_;
goto v_reusejp_1787_;
}
v_reusejp_1787_:
{
lean_object* v___x_1789_; lean_object* v___x_1790_; lean_object* v___x_1791_; lean_object* v___x_1792_; lean_object* v___x_1793_; lean_object* v___x_1794_; lean_object* v___x_1795_; lean_object* v___x_1796_; lean_object* v___x_1797_; lean_object* v___x_1798_; lean_object* v___y_1799_; uint8_t v___y_1800_; 
v___x_1789_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1789_, 0, v___x_1788_);
v___x_1790_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1790_, 0, v___x_1785_);
lean_ctor_set(v___x_1790_, 1, v___x_1789_);
v___x_1791_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__9, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__9_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__9);
v___x_1792_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1792_, 0, v___x_1790_);
lean_ctor_set(v___x_1792_, 1, v___x_1791_);
v___x_1793_ = l_Nat_reprFast(v___x_1715_);
lean_dec(v___x_1715_);
v___x_1794_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1794_, 0, v___x_1793_);
v___x_1795_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1795_, 0, v___x_1794_);
v___x_1796_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1796_, 0, v___x_1792_);
lean_ctor_set(v___x_1796_, 1, v___x_1795_);
v___x_1797_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__11, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__11_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__11);
v___x_1798_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1798_, 0, v___x_1796_);
lean_ctor_set(v___x_1798_, 1, v___x_1797_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4(v___x_1774_, v___x_1798_, v___y_1672_, v___y_1673_);
v___y_1799_ = _res.v0;
v___y_1800_ = _res.v1;
}
if (v___y_1800_ == 0)
{
lean_dec(v___y_1799_);
goto v___jp_1705_;
}
else
{
uint8_t v_tag_1801_; 
lean_del_object(v___x_1684_);
lean_dec(v_snd_1682_);
lean_dec(v_fst_1681_);
lean_dec(v_cmd_1665_);
v_tag_1801_ = 1;
struct lean_results_1 _res = {v___y_1799_, v_tag_1801_};
return _res;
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
lean_object* v___x_1804_; 
lean_dec(v_endPos_1688_);
lean_del_object(v___x_1679_);
v___x_1804_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1804_, 0, v_fst_1681_);
lean_ctor_set(v___x_1804_, 1, v_snd_1682_);
v_a_1693_ = v___x_1804_;
goto v___jp_1692_;
}
}
}
else
{
lean_object* v___x_1805_; 
lean_dec(v_endPos_1688_);
lean_del_object(v___x_1679_);
v___x_1805_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1805_, 0, v_fst_1681_);
lean_ctor_set(v___x_1805_, 1, v_snd_1682_);
v_a_1693_ = v___x_1805_;
goto v___jp_1692_;
}
v___jp_1692_:
{
lean_object* v___x_1695_; 
if (v_isShared_1685_ == 0)
{
lean_ctor_set(v___x_1684_, 1, v_a_1693_);
lean_ctor_set(v___x_1684_, 0, v___x_1691_);
v___x_1695_ = v___x_1684_;
goto v_reusejp_1694_;
}
else
{
lean_object* v_reuseFailAlloc_1700_; 
v_reuseFailAlloc_1700_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1700_, 0, v___x_1691_);
lean_ctor_set(v_reuseFailAlloc_1700_, 1, v_a_1693_);
v___x_1695_ = v_reuseFailAlloc_1700_;
goto v_reusejp_1694_;
}
v_reusejp_1694_:
{
size_t v___x_1696_; size_t v___x_1697_; 
v___x_1696_ = ((size_t)1ULL);
v___x_1697_ = lean_usize_add(v_i_1670_, v___x_1696_);
v_i_1670_ = v___x_1697_;
v_b_1671_ = v___x_1695_;
goto _start;
}
}
v___jp_1701_:
{
lean_object* v___x_1703_; 
if (v_isShared_1680_ == 0)
{
lean_ctor_set(v___x_1679_, 1, v_snd_1682_);
lean_ctor_set(v___x_1679_, 0, v_fst_1681_);
v___x_1703_ = v___x_1679_;
goto v_reusejp_1702_;
}
else
{
lean_object* v_reuseFailAlloc_1704_; 
v_reuseFailAlloc_1704_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1704_, 0, v_fst_1681_);
lean_ctor_set(v_reuseFailAlloc_1704_, 1, v_snd_1682_);
v___x_1703_ = v_reuseFailAlloc_1704_;
goto v_reusejp_1702_;
}
v_reusejp_1702_:
{
v_a_1693_ = v___x_1703_;
goto v___jp_1692_;
}
}
v___jp_1705_:
{
lean_object* v___x_1706_; 
v___x_1706_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1706_, 0, v_fst_1681_);
lean_ctor_set(v___x_1706_, 1, v_snd_1682_);
v_a_1693_ = v___x_1706_;
goto v___jp_1692_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__8_spec__11_spec__13___boxed(lean_object* v___x_1809_, lean_object* v_val_1810_, lean_object* v_cmd_1811_, lean_object* v_onUnsolved_1812_, lean_object* v___y_1813_, lean_object* v_as_1814_, lean_object* v_sz_1815_, lean_object* v_i_1816_, lean_object* v_b_1817_, lean_object* v___y_1818_, lean_object* v___y_1819_, lean_object* v___y_1820_){
_start:
{
uint8_t v_onUnsolved_boxed_1821_; uint8_t v___y_11036__boxed_1822_; size_t v_sz_boxed_1823_; size_t v_i_boxed_1824_; lean_object* v_res_1825_; 
v_onUnsolved_boxed_1821_ = lean_unbox(v_onUnsolved_1812_);
v___y_11036__boxed_1822_ = lean_unbox(v___y_1813_);
v_sz_boxed_1823_ = lean_unbox_usize(v_sz_1815_);
lean_dec(v_sz_1815_);
v_i_boxed_1824_ = lean_unbox_usize(v_i_1816_);
lean_dec(v_i_1816_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__8_spec__11_spec__13(v___x_1809_, v_val_1810_, v_cmd_1811_, v_onUnsolved_boxed_1821_, v___y_11036__boxed_1822_, v_as_1814_, v_sz_boxed_1823_, v_i_boxed_1824_, v_b_1817_, v___y_1818_, v___y_1819_);
v_res_1825_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1825_, 0, _res.v0);
}
lean_dec(v___y_1819_);
lean_dec_ref(v___y_1818_);
lean_dec_ref(v_as_1814_);
lean_dec_ref(v_val_1810_);
lean_dec_ref(v___x_1809_);
return v_res_1825_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__8_spec__11(lean_object* v___x_1826_, lean_object* v_val_1827_, lean_object* v_cmd_1828_, uint8_t v_onUnsolved_1829_, uint8_t v___y_1830_, lean_object* v_as_1831_, size_t v_sz_1832_, size_t v_i_1833_, lean_object* v_b_1834_, lean_object* v___y_1835_, lean_object* v___y_1836_){
_start:
{
uint8_t v___x_1838_; 
v___x_1838_ = lean_usize_dec_lt(v_i_1833_, v_sz_1832_);
if (v___x_1838_ == 0)
{
uint8_t v_tag_1839_; 
lean_dec(v_cmd_1828_);
v_tag_1839_ = 0;
struct lean_results_1 _res = {v_b_1834_, v_tag_1839_};
return _res;
}
else
{
lean_object* v_snd_1840_; lean_object* v___x_1842_; uint8_t v_isShared_1843_; uint8_t v_isSharedCheck_1970_; 
v_snd_1840_ = lean_ctor_get(v_b_1834_, 1);
v_isSharedCheck_1970_ = !lean_is_exclusive(v_b_1834_);
if (v_isSharedCheck_1970_ == 0)
{
lean_object* v_unused_1971_; 
v_unused_1971_ = lean_ctor_get(v_b_1834_, 0);
lean_dec(v_unused_1971_);
v___x_1842_ = v_b_1834_;
v_isShared_1843_ = v_isSharedCheck_1970_;
goto v_resetjp_1841_;
}
else
{
lean_inc(v_snd_1840_);
lean_dec(v_b_1834_);
v___x_1842_ = lean_box(0);
v_isShared_1843_ = v_isSharedCheck_1970_;
goto v_resetjp_1841_;
}
v_resetjp_1841_:
{
lean_object* v_fst_1844_; lean_object* v_snd_1845_; lean_object* v___x_1847_; uint8_t v_isShared_1848_; uint8_t v_isSharedCheck_1969_; 
v_fst_1844_ = lean_ctor_get(v_snd_1840_, 0);
v_snd_1845_ = lean_ctor_get(v_snd_1840_, 1);
v_isSharedCheck_1969_ = !lean_is_exclusive(v_snd_1840_);
if (v_isSharedCheck_1969_ == 0)
{
v___x_1847_ = v_snd_1840_;
v_isShared_1848_ = v_isSharedCheck_1969_;
goto v_resetjp_1846_;
}
else
{
lean_inc(v_snd_1845_);
lean_inc(v_fst_1844_);
lean_dec(v_snd_1840_);
v___x_1847_ = lean_box(0);
v_isShared_1848_ = v_isSharedCheck_1969_;
goto v_resetjp_1846_;
}
v_resetjp_1846_:
{
lean_object* v_a_1849_; lean_object* v_pos_1850_; lean_object* v_endPos_1851_; uint8_t v_severity_1852_; lean_object* v_data_1853_; lean_object* v___x_1854_; lean_object* v_a_1856_; 
v_a_1849_ = lean_array_uget_borrowed(v_as_1831_, v_i_1833_);
v_pos_1850_ = lean_ctor_get(v_a_1849_, 1);
v_endPos_1851_ = lean_ctor_get(v_a_1849_, 2);
lean_inc(v_endPos_1851_);
v_severity_1852_ = lean_ctor_get_uint8(v_a_1849_, sizeof(void*)*5 + 1);
v_data_1853_ = lean_ctor_get(v_a_1849_, 4);
v___x_1854_ = lean_box(0);
if (v_severity_1852_ == 2)
{
lean_object* v___f_1870_; uint8_t v___x_1871_; 
v___f_1870_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__0));
lean_inc(v_data_1853_);
v___x_1871_ = l_Lean_MessageData_hasTag(v___f_1870_, v_data_1853_);
if (v___x_1871_ == 0)
{
lean_object* v___x_1872_; 
lean_dec(v_endPos_1851_);
lean_del_object(v___x_1842_);
v___x_1872_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1872_, 0, v_fst_1844_);
lean_ctor_set(v___x_1872_, 1, v_snd_1845_);
v_a_1856_ = v___x_1872_;
goto v___jp_1855_;
}
else
{
if (lean_obj_tag(v_endPos_1851_) == 1)
{
lean_object* v_val_1873_; lean_object* v___x_1875_; uint8_t v_isShared_1876_; uint8_t v_isSharedCheck_1966_; 
v_val_1873_ = lean_ctor_get(v_endPos_1851_, 0);
v_isSharedCheck_1966_ = !lean_is_exclusive(v_endPos_1851_);
if (v_isSharedCheck_1966_ == 0)
{
v___x_1875_ = v_endPos_1851_;
v_isShared_1876_ = v_isSharedCheck_1966_;
goto v_resetjp_1874_;
}
else
{
lean_inc(v_val_1873_);
lean_dec(v_endPos_1851_);
v___x_1875_ = lean_box(0);
v_isShared_1876_ = v_isSharedCheck_1966_;
goto v_resetjp_1874_;
}
v_resetjp_1874_:
{
lean_object* v___x_1877_; lean_object* v___x_1878_; lean_object* v___x_1879_; uint8_t v___x_1880_; uint8_t v___x_1881_; 
lean_inc_ref(v_pos_1850_);
v___x_1877_ = l_Lean_FileMap_ofPosition(v___x_1826_, v_pos_1850_);
v___x_1878_ = l_Lean_FileMap_ofPosition(v___x_1826_, v_val_1873_);
lean_inc(v___x_1878_);
lean_inc(v___x_1877_);
v___x_1879_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1879_, 0, v___x_1877_);
lean_ctor_set(v___x_1879_, 1, v___x_1878_);
v___x_1880_ = 0;
v___x_1881_ = l_Lean_Syntax_Range_includes(v_val_1827_, v___x_1879_, v___x_1880_, v___x_1880_);
if (v___x_1881_ == 0)
{
lean_object* v___x_1882_; 
lean_dec_ref_known(v___x_1879_, 2);
lean_dec(v___x_1878_);
lean_dec(v___x_1877_);
lean_del_object(v___x_1875_);
lean_del_object(v___x_1842_);
v___x_1882_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1882_, 0, v_fst_1844_);
lean_ctor_set(v___x_1882_, 1, v_snd_1845_);
v_a_1856_ = v___x_1882_;
goto v___jp_1855_;
}
else
{
lean_object* v___x_1883_; 
lean_inc(v_cmd_1828_);
lean_inc_ref(v___x_1879_);
v___x_1883_ = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_findTacticSeqBody_walkAndFind(v___x_1879_, v_cmd_1828_);
if (lean_obj_tag(v___x_1883_) == 1)
{
lean_object* v_val_1884_; lean_object* v_fst_1885_; lean_object* v_snd_1886_; lean_object* v___x_1888_; uint8_t v_isShared_1889_; uint8_t v_isSharedCheck_1936_; 
lean_dec(v___x_1878_);
lean_dec(v___x_1877_);
lean_del_object(v___x_1875_);
v_val_1884_ = lean_ctor_get(v___x_1883_, 0);
lean_inc(v_val_1884_);
lean_dec_ref_known(v___x_1883_, 1);
v_fst_1885_ = lean_ctor_get(v_val_1884_, 0);
v_snd_1886_ = lean_ctor_get(v_val_1884_, 1);
v_isSharedCheck_1936_ = !lean_is_exclusive(v_val_1884_);
if (v_isSharedCheck_1936_ == 0)
{
v___x_1888_ = v_val_1884_;
v_isShared_1889_ = v_isSharedCheck_1936_;
goto v_resetjp_1887_;
}
else
{
lean_inc(v_snd_1886_);
lean_inc(v_fst_1885_);
lean_dec(v_val_1884_);
v___x_1888_ = lean_box(0);
v_isShared_1889_ = v_isSharedCheck_1936_;
goto v_resetjp_1887_;
}
v_resetjp_1887_:
{
lean_object* v___y_1891_; lean_object* v___y_1892_; lean_object* v___y_1893_; lean_object* v___y_1894_; uint8_t v___y_1934_; lean_object* v___x_1935_; 
v___x_1935_ = l_Lean_Syntax_getPos_x3f(v_fst_1885_, v___x_1880_);
if (!lean_is_scalar(v___x_1935_))
{
lean_dec_ref_known(v___x_1935_, 1);
v___y_1934_ = v___x_1880_;
goto v___jp_1933_;
}
else
{
v___y_1934_ = v___x_1881_;
goto v___jp_1933_;
}
v___jp_1890_:
{
lean_object* v___x_1896_; 
if (v_isShared_1889_ == 0)
{
lean_ctor_set(v___x_1888_, 1, v_snd_1845_);
lean_ctor_set(v___x_1888_, 0, v_fst_1844_);
v___x_1896_ = v___x_1888_;
goto v_reusejp_1895_;
}
else
{
lean_object* v_reuseFailAlloc_1911_; 
v_reuseFailAlloc_1911_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1911_, 0, v_fst_1844_);
lean_ctor_set(v_reuseFailAlloc_1911_, 1, v_snd_1845_);
v___x_1896_ = v_reuseFailAlloc_1911_;
goto v_reusejp_1895_;
}
v_reusejp_1895_:
{
size_t v_sz_1897_; size_t v___x_1898_; lean_object* v___y_1899_; uint8_t v___y_1900_; 
v_sz_1897_ = lean_array_size(v___y_1891_);
v___x_1898_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__3___redArg(v___x_1879_, v_fst_1885_, v_snd_1886_, v___y_1892_, v___y_1891_, v_sz_1897_, v___x_1898_, v___x_1896_);
v___y_1899_ = _res.v0;
v___y_1900_ = _res.v1;
}
lean_dec_ref(v___y_1891_);
if (v___y_1900_ == 0)
{
lean_object* v_fst_1901_; lean_object* v_snd_1902_; lean_object* v___x_1904_; uint8_t v_isShared_1905_; uint8_t v_isSharedCheck_1909_; 
v_fst_1901_ = lean_ctor_get(v___y_1899_, 0);
v_snd_1902_ = lean_ctor_get(v___y_1899_, 1);
v_isSharedCheck_1909_ = !lean_is_exclusive(v___y_1899_);
if (v_isSharedCheck_1909_ == 0)
{
v___x_1904_ = v___y_1899_;
v_isShared_1905_ = v_isSharedCheck_1909_;
goto v_resetjp_1903_;
}
else
{
lean_inc(v_snd_1902_);
lean_inc(v_fst_1901_);
lean_dec(v___y_1899_);
v___x_1904_ = lean_box(0);
v_isShared_1905_ = v_isSharedCheck_1909_;
goto v_resetjp_1903_;
}
v_resetjp_1903_:
{
lean_object* v___x_1907_; 
if (v_isShared_1905_ == 0)
{
v___x_1907_ = v___x_1904_;
goto v_reusejp_1906_;
}
else
{
lean_object* v_reuseFailAlloc_1908_; 
v_reuseFailAlloc_1908_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1908_, 0, v_fst_1901_);
lean_ctor_set(v_reuseFailAlloc_1908_, 1, v_snd_1902_);
v___x_1907_ = v_reuseFailAlloc_1908_;
goto v_reusejp_1906_;
}
v_reusejp_1906_:
{
v_a_1856_ = v___x_1907_;
goto v___jp_1855_;
}
}
}
else
{
uint8_t v_tag_1910_; 
lean_del_object(v___x_1847_);
lean_dec(v_cmd_1828_);
v_tag_1910_ = 1;
struct lean_results_1 _res = {v___y_1899_, v_tag_1910_};
return _res;
}
}
}
v___jp_1912_:
{
lean_object* v___x_1913_; lean_object* v___x_1914_; lean_object* v___x_1915_; lean_object* v___x_1916_; uint8_t v___x_1917_; 
lean_inc_ref(v___x_1879_);
v___x_1913_ = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_mkRangeStx(v___x_1879_);
v___x_1914_ = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectGoalsAndCtxFromMessage(v_data_1853_);
v___x_1915_ = lean_array_get_size(v___x_1914_);
v___x_1916_ = lean_unsigned_to_nat(0u);
v___x_1917_ = lean_nat_dec_eq(v___x_1915_, v___x_1916_);
if (v___x_1917_ == 0)
{
v___y_1891_ = v___x_1914_;
v___y_1892_ = v___x_1913_;
v___y_1893_ = v___y_1835_;
v___y_1894_ = v___y_1836_;
goto v___jp_1890_;
}
else
{
lean_object* v___x_1918_; lean_object* v___x_1919_; lean_object* v___x_1920_; lean_object* v___x_1921_; lean_object* v___x_1922_; lean_object* v_scopes_1923_; lean_object* v___x_1924_; lean_object* v_opts_1925_; uint8_t v_hasTrace_1926_; 
v___x_1918_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__0_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2_));
v___x_1919_ = l_Lean_inheritedTraceOptions;
v___x_1920_ = lean_st_ref_get(v___x_1919_);
v___x_1921_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_1922_ = lean_st_ref_get(v___y_1836_);
v_scopes_1923_ = lean_ctor_get(v___x_1922_, 2);
lean_inc(v_scopes_1923_);
lean_dec(v___x_1922_);
v___x_1924_ = l_List_head_x21___redArg(v___x_1921_, v_scopes_1923_);
lean_dec(v_scopes_1923_);
v_opts_1925_ = lean_ctor_get(v___x_1924_, 1);
lean_inc_ref(v_opts_1925_);
lean_dec(v___x_1924_);
v_hasTrace_1926_ = lean_ctor_get_uint8(v_opts_1925_, sizeof(void*)*1);
if (v_hasTrace_1926_ == 0)
{
lean_dec_ref(v_opts_1925_);
lean_dec(v___x_1920_);
v___y_1891_ = v___x_1914_;
v___y_1892_ = v___x_1913_;
v___y_1893_ = v___y_1835_;
v___y_1894_ = v___y_1836_;
goto v___jp_1890_;
}
else
{
lean_object* v___x_1927_; uint8_t v___x_1928_; 
v___x_1927_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__3);
v___x_1928_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___x_1920_, v_opts_1925_, v___x_1927_);
lean_dec_ref(v_opts_1925_);
lean_dec(v___x_1920_);
if (v___x_1928_ == 0)
{
v___y_1891_ = v___x_1914_;
v___y_1892_ = v___x_1913_;
v___y_1893_ = v___y_1835_;
v___y_1894_ = v___y_1836_;
goto v___jp_1890_;
}
else
{
lean_object* v___x_1929_; lean_object* v___y_1930_; uint8_t v___y_1931_; 
v___x_1929_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__5, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__5_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__5);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4(v___x_1918_, v___x_1929_, v___y_1835_, v___y_1836_);
v___y_1930_ = _res.v0;
v___y_1931_ = _res.v1;
}
if (v___y_1931_ == 0)
{
lean_dec(v___y_1930_);
v___y_1891_ = v___x_1914_;
v___y_1892_ = v___x_1913_;
v___y_1893_ = v___y_1835_;
v___y_1894_ = v___y_1836_;
goto v___jp_1890_;
}
else
{
uint8_t v_tag_1932_; 
lean_dec_ref(v___x_1914_);
lean_dec(v___x_1913_);
lean_del_object(v___x_1888_);
lean_dec(v_snd_1886_);
lean_dec(v_fst_1885_);
lean_dec_ref_known(v___x_1879_, 2);
lean_del_object(v___x_1847_);
lean_dec(v_snd_1845_);
lean_dec(v_fst_1844_);
lean_dec(v_cmd_1828_);
v_tag_1932_ = 1;
struct lean_results_1 _res = {v___y_1930_, v_tag_1932_};
return _res;
}
}
}
}
}
v___jp_1933_:
{
if (v_onUnsolved_1829_ == 0)
{
if (v___y_1830_ == 0)
{
lean_del_object(v___x_1888_);
lean_dec(v_snd_1886_);
lean_dec(v_fst_1885_);
lean_dec_ref_known(v___x_1879_, 2);
goto v___jp_1864_;
}
else
{
if (v___y_1934_ == 0)
{
lean_del_object(v___x_1888_);
lean_dec(v_snd_1886_);
lean_dec(v_fst_1885_);
lean_dec_ref_known(v___x_1879_, 2);
goto v___jp_1864_;
}
else
{
lean_del_object(v___x_1842_);
goto v___jp_1912_;
}
}
}
else
{
lean_del_object(v___x_1842_);
goto v___jp_1912_;
}
}
}
}
else
{
lean_object* v___x_1937_; lean_object* v___x_1938_; lean_object* v___x_1939_; lean_object* v___x_1940_; lean_object* v___x_1941_; lean_object* v_scopes_1942_; lean_object* v___x_1943_; lean_object* v_opts_1944_; uint8_t v_hasTrace_1945_; 
lean_dec(v___x_1883_);
lean_dec_ref_known(v___x_1879_, 2);
lean_del_object(v___x_1842_);
v___x_1937_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__0_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2_));
v___x_1938_ = l_Lean_inheritedTraceOptions;
v___x_1939_ = lean_st_ref_get(v___x_1938_);
v___x_1940_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_1941_ = lean_st_ref_get(v___y_1836_);
v_scopes_1942_ = lean_ctor_get(v___x_1941_, 2);
lean_inc(v_scopes_1942_);
lean_dec(v___x_1941_);
v___x_1943_ = l_List_head_x21___redArg(v___x_1940_, v_scopes_1942_);
lean_dec(v_scopes_1942_);
v_opts_1944_ = lean_ctor_get(v___x_1943_, 1);
lean_inc_ref(v_opts_1944_);
lean_dec(v___x_1943_);
v_hasTrace_1945_ = lean_ctor_get_uint8(v_opts_1944_, sizeof(void*)*1);
if (v_hasTrace_1945_ == 0)
{
lean_dec_ref(v_opts_1944_);
lean_dec(v___x_1939_);
lean_dec(v___x_1878_);
lean_dec(v___x_1877_);
lean_del_object(v___x_1875_);
goto v___jp_1868_;
}
else
{
lean_object* v___x_1946_; uint8_t v___x_1947_; 
v___x_1946_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__3);
v___x_1947_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___x_1939_, v_opts_1944_, v___x_1946_);
lean_dec_ref(v_opts_1944_);
lean_dec(v___x_1939_);
if (v___x_1947_ == 0)
{
lean_dec(v___x_1878_);
lean_dec(v___x_1877_);
lean_del_object(v___x_1875_);
goto v___jp_1868_;
}
else
{
lean_object* v___x_1948_; lean_object* v___x_1949_; lean_object* v___x_1951_; 
v___x_1948_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__7, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__7_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__7);
v___x_1949_ = l_Nat_reprFast(v___x_1877_);
lean_dec(v___x_1877_);
if (v_isShared_1876_ == 0)
{
lean_ctor_set_tag(v___x_1875_, 3);
lean_ctor_set(v___x_1875_, 0, v___x_1949_);
v___x_1951_ = v___x_1875_;
goto v_reusejp_1950_;
}
else
{
lean_object* v_reuseFailAlloc_1965_; 
v_reuseFailAlloc_1965_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1965_, 0, v___x_1949_);
v___x_1951_ = v_reuseFailAlloc_1965_;
goto v_reusejp_1950_;
}
v_reusejp_1950_:
{
lean_object* v___x_1952_; lean_object* v___x_1953_; lean_object* v___x_1954_; lean_object* v___x_1955_; lean_object* v___x_1956_; lean_object* v___x_1957_; lean_object* v___x_1958_; lean_object* v___x_1959_; lean_object* v___x_1960_; lean_object* v___x_1961_; lean_object* v___y_1962_; uint8_t v___y_1963_; 
v___x_1952_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1952_, 0, v___x_1951_);
v___x_1953_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1953_, 0, v___x_1948_);
lean_ctor_set(v___x_1953_, 1, v___x_1952_);
v___x_1954_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__9, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__9_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__9);
v___x_1955_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1955_, 0, v___x_1953_);
lean_ctor_set(v___x_1955_, 1, v___x_1954_);
v___x_1956_ = l_Nat_reprFast(v___x_1878_);
lean_dec(v___x_1878_);
v___x_1957_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1957_, 0, v___x_1956_);
v___x_1958_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1958_, 0, v___x_1957_);
v___x_1959_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1959_, 0, v___x_1955_);
lean_ctor_set(v___x_1959_, 1, v___x_1958_);
v___x_1960_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__11, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__11_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__11);
v___x_1961_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1961_, 0, v___x_1959_);
lean_ctor_set(v___x_1961_, 1, v___x_1960_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4(v___x_1937_, v___x_1961_, v___y_1835_, v___y_1836_);
v___y_1962_ = _res.v0;
v___y_1963_ = _res.v1;
}
if (v___y_1963_ == 0)
{
lean_dec(v___y_1962_);
goto v___jp_1868_;
}
else
{
uint8_t v_tag_1964_; 
lean_del_object(v___x_1847_);
lean_dec(v_snd_1845_);
lean_dec(v_fst_1844_);
lean_dec(v_cmd_1828_);
v_tag_1964_ = 1;
struct lean_results_1 _res = {v___y_1962_, v_tag_1964_};
return _res;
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
lean_object* v___x_1967_; 
lean_dec(v_endPos_1851_);
lean_del_object(v___x_1842_);
v___x_1967_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1967_, 0, v_fst_1844_);
lean_ctor_set(v___x_1967_, 1, v_snd_1845_);
v_a_1856_ = v___x_1967_;
goto v___jp_1855_;
}
}
}
else
{
lean_object* v___x_1968_; 
lean_dec(v_endPos_1851_);
lean_del_object(v___x_1842_);
v___x_1968_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1968_, 0, v_fst_1844_);
lean_ctor_set(v___x_1968_, 1, v_snd_1845_);
v_a_1856_ = v___x_1968_;
goto v___jp_1855_;
}
v___jp_1855_:
{
lean_object* v___x_1858_; 
if (v_isShared_1848_ == 0)
{
lean_ctor_set(v___x_1847_, 1, v_a_1856_);
lean_ctor_set(v___x_1847_, 0, v___x_1854_);
v___x_1858_ = v___x_1847_;
goto v_reusejp_1857_;
}
else
{
lean_object* v_reuseFailAlloc_1863_; 
v_reuseFailAlloc_1863_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1863_, 0, v___x_1854_);
lean_ctor_set(v_reuseFailAlloc_1863_, 1, v_a_1856_);
v___x_1858_ = v_reuseFailAlloc_1863_;
goto v_reusejp_1857_;
}
v_reusejp_1857_:
{
size_t v___x_1859_; size_t v___x_1860_; 
v___x_1859_ = ((size_t)1ULL);
v___x_1860_ = lean_usize_add(v_i_1833_, v___x_1859_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__8_spec__11_spec__13(v___x_1826_, v_val_1827_, v_cmd_1828_, v_onUnsolved_1829_, v___y_1830_, v_as_1831_, v_sz_1832_, v___x_1860_, v___x_1858_, v___y_1835_, v___y_1836_);
}
}
v___jp_1864_:
{
lean_object* v___x_1866_; 
if (v_isShared_1843_ == 0)
{
lean_ctor_set(v___x_1842_, 1, v_snd_1845_);
lean_ctor_set(v___x_1842_, 0, v_fst_1844_);
v___x_1866_ = v___x_1842_;
goto v_reusejp_1865_;
}
else
{
lean_object* v_reuseFailAlloc_1867_; 
v_reuseFailAlloc_1867_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1867_, 0, v_fst_1844_);
lean_ctor_set(v_reuseFailAlloc_1867_, 1, v_snd_1845_);
v___x_1866_ = v_reuseFailAlloc_1867_;
goto v_reusejp_1865_;
}
v_reusejp_1865_:
{
v_a_1856_ = v___x_1866_;
goto v___jp_1855_;
}
}
v___jp_1868_:
{
lean_object* v___x_1869_; 
v___x_1869_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1869_, 0, v_fst_1844_);
lean_ctor_set(v___x_1869_, 1, v_snd_1845_);
v_a_1856_ = v___x_1869_;
goto v___jp_1855_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__8_spec__11___boxed(lean_object* v___x_1972_, lean_object* v_val_1973_, lean_object* v_cmd_1974_, lean_object* v_onUnsolved_1975_, lean_object* v___y_1976_, lean_object* v_as_1977_, lean_object* v_sz_1978_, lean_object* v_i_1979_, lean_object* v_b_1980_, lean_object* v___y_1981_, lean_object* v___y_1982_, lean_object* v___y_1983_){
_start:
{
uint8_t v_onUnsolved_boxed_1984_; uint8_t v___y_11342__boxed_1985_; size_t v_sz_boxed_1986_; size_t v_i_boxed_1987_; lean_object* v_res_1988_; 
v_onUnsolved_boxed_1984_ = lean_unbox(v_onUnsolved_1975_);
v___y_11342__boxed_1985_ = lean_unbox(v___y_1976_);
v_sz_boxed_1986_ = lean_unbox_usize(v_sz_1978_);
lean_dec(v_sz_1978_);
v_i_boxed_1987_ = lean_unbox_usize(v_i_1979_);
lean_dec(v_i_1979_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__8_spec__11(v___x_1972_, v_val_1973_, v_cmd_1974_, v_onUnsolved_boxed_1984_, v___y_11342__boxed_1985_, v_as_1977_, v_sz_boxed_1986_, v_i_boxed_1987_, v_b_1980_, v___y_1981_, v___y_1982_);
v_res_1988_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1988_, 0, _res.v0);
}
lean_dec(v___y_1982_);
lean_dec_ref(v___y_1981_);
lean_dec_ref(v_as_1977_);
lean_dec_ref(v_val_1973_);
lean_dec_ref(v___x_1972_);
return v_res_1988_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__8(lean_object* v_init_1989_, lean_object* v___x_1990_, lean_object* v_val_1991_, lean_object* v_cmd_1992_, uint8_t v_onUnsolved_1993_, uint8_t v___y_1994_, lean_object* v_n_1995_, lean_object* v_b_1996_, lean_object* v___y_1997_, lean_object* v___y_1998_){
_start:
{
if (lean_ptr_tag(v_n_1995_) == 0)
{
lean_object* v_cs_2000_; lean_object* v___x_2001_; lean_object* v___x_2002_; size_t v_sz_2003_; size_t v___x_2004_; lean_object* v___y_2005_; uint8_t v___y_2006_; 
v_cs_2000_ = lean_ctor_get(v_n_1995_, 0);
v___x_2001_ = lean_box(0);
v___x_2002_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2002_, 0, v___x_2001_);
lean_ctor_set(v___x_2002_, 1, v_b_1996_);
v_sz_2003_ = lean_array_size(v_cs_2000_);
v___x_2004_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__8_spec__10(v_init_1989_, v___x_1990_, v_val_1991_, v_cmd_1992_, v_onUnsolved_1993_, v___y_1994_, v_cs_2000_, v_sz_2003_, v___x_2004_, v___x_2002_, v___y_1997_, v___y_1998_);
v___y_2005_ = _res.v0;
v___y_2006_ = _res.v1;
}
if (v___y_2006_ == 0)
{
lean_object* v_fst_2007_; 
v_fst_2007_ = lean_ctor_get(v___y_2005_, 0);
if (!lean_is_scalar(v_fst_2007_))
{
lean_object* v_val_2011_; uint8_t v_tag_2012_; 
lean_inc_ref(v_fst_2007_);
lean_dec(v___y_2005_);
v_val_2011_ = lean_ctor_get(v_fst_2007_, 0);
lean_inc(v_val_2011_);
lean_dec_ref_known(v_fst_2007_, 1);
v_tag_2012_ = 0;
struct lean_results_1 _res = {v_val_2011_, v_tag_2012_};
return _res;
}
else
{
lean_object* v_snd_2008_; lean_object* v___x_2009_; uint8_t v_tag_2010_; 
v_snd_2008_ = lean_ctor_get(v___y_2005_, 1);
lean_inc(v_snd_2008_);
lean_dec(v___y_2005_);
v___x_2009_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2009_, 0, v_snd_2008_);
v_tag_2010_ = 0;
struct lean_results_1 _res = {v___x_2009_, v_tag_2010_};
return _res;
}
}
else
{
uint8_t v_tag_2013_; 
v_tag_2013_ = 1;
struct lean_results_1 _res = {v___y_2005_, v_tag_2013_};
return _res;
}
}
else
{
lean_object* v_vs_2014_; lean_object* v___x_2015_; lean_object* v___x_2016_; size_t v_sz_2017_; size_t v___x_2018_; lean_object* v___y_2019_; uint8_t v___y_2020_; 
v_vs_2014_ = lean_ctor_get(v_n_1995_, 0);
v___x_2015_ = lean_box(0);
v___x_2016_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2016_, 0, v___x_2015_);
lean_ctor_set(v___x_2016_, 1, v_b_1996_);
v_sz_2017_ = lean_array_size(v_vs_2014_);
v___x_2018_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__8_spec__11(v___x_1990_, v_val_1991_, v_cmd_1992_, v_onUnsolved_1993_, v___y_1994_, v_vs_2014_, v_sz_2017_, v___x_2018_, v___x_2016_, v___y_1997_, v___y_1998_);
v___y_2019_ = _res.v0;
v___y_2020_ = _res.v1;
}
if (v___y_2020_ == 0)
{
lean_object* v_fst_2021_; 
v_fst_2021_ = lean_ctor_get(v___y_2019_, 0);
if (!lean_is_scalar(v_fst_2021_))
{
lean_object* v_val_2025_; uint8_t v_tag_2026_; 
lean_inc_ref(v_fst_2021_);
lean_dec(v___y_2019_);
v_val_2025_ = lean_ctor_get(v_fst_2021_, 0);
lean_inc(v_val_2025_);
lean_dec_ref_known(v_fst_2021_, 1);
v_tag_2026_ = 0;
struct lean_results_1 _res = {v_val_2025_, v_tag_2026_};
return _res;
}
else
{
lean_object* v_snd_2022_; lean_object* v___x_2023_; uint8_t v_tag_2024_; 
v_snd_2022_ = lean_ctor_get(v___y_2019_, 1);
lean_inc(v_snd_2022_);
lean_dec(v___y_2019_);
v___x_2023_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2023_, 0, v_snd_2022_);
v_tag_2024_ = 0;
struct lean_results_1 _res = {v___x_2023_, v_tag_2024_};
return _res;
}
}
else
{
uint8_t v_tag_2027_; 
v_tag_2027_ = 1;
struct lean_results_1 _res = {v___y_2019_, v_tag_2027_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__8_spec__10(lean_object* v_init_2028_, lean_object* v___x_2029_, lean_object* v_val_2030_, lean_object* v_cmd_2031_, uint8_t v_onUnsolved_2032_, uint8_t v___y_2033_, lean_object* v_as_2034_, size_t v_sz_2035_, size_t v_i_2036_, lean_object* v_b_2037_, lean_object* v___y_2038_, lean_object* v___y_2039_){
_start:
{
uint8_t v___x_2041_; 
v___x_2041_ = lean_usize_dec_lt(v_i_2036_, v_sz_2035_);
if (v___x_2041_ == 0)
{
uint8_t v_tag_2042_; 
lean_dec(v_cmd_2031_);
v_tag_2042_ = 0;
struct lean_results_1 _res = {v_b_2037_, v_tag_2042_};
return _res;
}
else
{
lean_object* v_snd_2043_; lean_object* v___x_2045_; uint8_t v_isShared_2046_; uint8_t v_isSharedCheck_2065_; 
v_snd_2043_ = lean_ctor_get(v_b_2037_, 1);
v_isSharedCheck_2065_ = !lean_is_exclusive(v_b_2037_);
if (v_isSharedCheck_2065_ == 0)
{
lean_object* v_unused_2066_; 
v_unused_2066_ = lean_ctor_get(v_b_2037_, 0);
lean_dec(v_unused_2066_);
v___x_2045_ = v_b_2037_;
v_isShared_2046_ = v_isSharedCheck_2065_;
goto v_resetjp_2044_;
}
else
{
lean_inc(v_snd_2043_);
lean_dec(v_b_2037_);
v___x_2045_ = lean_box(0);
v_isShared_2046_ = v_isSharedCheck_2065_;
goto v_resetjp_2044_;
}
v_resetjp_2044_:
{
lean_object* v___x_2047_; lean_object* v_a_2048_; lean_object* v___y_2049_; uint8_t v___y_2050_; 
v___x_2047_ = lean_box(0);
v_a_2048_ = lean_array_uget_borrowed(v_as_2034_, v_i_2036_);
lean_inc(v_snd_2043_);
lean_inc(v_cmd_2031_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__8(v_init_2028_, v___x_2029_, v_val_2030_, v_cmd_2031_, v_onUnsolved_2032_, v___y_2033_, v_a_2048_, v_snd_2043_, v___y_2038_, v___y_2039_);
v___y_2049_ = _res.v0;
v___y_2050_ = _res.v1;
}
if (v___y_2050_ == 0)
{
if (lean_obj_tag(v___y_2049_) == 0)
{
lean_object* v___x_2051_; lean_object* v___x_2053_; 
lean_dec(v_cmd_2031_);
v___x_2051_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2051_, 0, v___y_2049_);
if (v_isShared_2046_ == 0)
{
lean_ctor_set(v___x_2045_, 0, v___x_2051_);
v___x_2053_ = v___x_2045_;
goto v_reusejp_2052_;
}
else
{
lean_object* v_reuseFailAlloc_2055_; 
v_reuseFailAlloc_2055_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2055_, 0, v___x_2051_);
lean_ctor_set(v_reuseFailAlloc_2055_, 1, v_snd_2043_);
v___x_2053_ = v_reuseFailAlloc_2055_;
goto v_reusejp_2052_;
}
v_reusejp_2052_:
{
uint8_t v_tag_2054_; 
v_tag_2054_ = 0;
struct lean_results_1 _res = {v___x_2053_, v_tag_2054_};
return _res;
}
}
else
{
lean_object* v_a_2056_; lean_object* v___x_2058_; 
lean_dec(v_snd_2043_);
v_a_2056_ = lean_ctor_get(v___y_2049_, 0);
lean_inc(v_a_2056_);
lean_dec_ref_known(v___y_2049_, 1);
if (v_isShared_2046_ == 0)
{
lean_ctor_set(v___x_2045_, 1, v_a_2056_);
lean_ctor_set(v___x_2045_, 0, v___x_2047_);
v___x_2058_ = v___x_2045_;
goto v_reusejp_2057_;
}
else
{
lean_object* v_reuseFailAlloc_2063_; 
v_reuseFailAlloc_2063_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2063_, 0, v___x_2047_);
lean_ctor_set(v_reuseFailAlloc_2063_, 1, v_a_2056_);
v___x_2058_ = v_reuseFailAlloc_2063_;
goto v_reusejp_2057_;
}
v_reusejp_2057_:
{
size_t v___x_2059_; size_t v___x_2060_; 
v___x_2059_ = ((size_t)1ULL);
v___x_2060_ = lean_usize_add(v_i_2036_, v___x_2059_);
v_i_2036_ = v___x_2060_;
v_b_2037_ = v___x_2058_;
goto _start;
}
}
}
else
{
uint8_t v_tag_2064_; 
lean_del_object(v___x_2045_);
lean_dec(v_snd_2043_);
lean_dec(v_cmd_2031_);
v_tag_2064_ = 1;
struct lean_results_1 _res = {v___y_2049_, v_tag_2064_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__8_spec__10___boxed(lean_object* v_init_2067_, lean_object* v___x_2068_, lean_object* v_val_2069_, lean_object* v_cmd_2070_, lean_object* v_onUnsolved_2071_, lean_object* v___y_2072_, lean_object* v_as_2073_, lean_object* v_sz_2074_, lean_object* v_i_2075_, lean_object* v_b_2076_, lean_object* v___y_2077_, lean_object* v___y_2078_, lean_object* v___y_2079_){
_start:
{
uint8_t v_onUnsolved_boxed_2080_; uint8_t v___y_11622__boxed_2081_; size_t v_sz_boxed_2082_; size_t v_i_boxed_2083_; lean_object* v_res_2084_; 
v_onUnsolved_boxed_2080_ = lean_unbox(v_onUnsolved_2071_);
v___y_11622__boxed_2081_ = lean_unbox(v___y_2072_);
v_sz_boxed_2082_ = lean_unbox_usize(v_sz_2074_);
lean_dec(v_sz_2074_);
v_i_boxed_2083_ = lean_unbox_usize(v_i_2075_);
lean_dec(v_i_2075_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__8_spec__10(v_init_2067_, v___x_2068_, v_val_2069_, v_cmd_2070_, v_onUnsolved_boxed_2080_, v___y_11622__boxed_2081_, v_as_2073_, v_sz_boxed_2082_, v_i_boxed_2083_, v_b_2076_, v___y_2077_, v___y_2078_);
v_res_2084_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2084_, 0, _res.v0);
}
lean_dec(v___y_2078_);
lean_dec_ref(v___y_2077_);
lean_dec_ref(v_as_2073_);
lean_dec_ref(v_val_2069_);
lean_dec_ref(v___x_2068_);
lean_dec_ref(v_init_2067_);
return v_res_2084_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__8___boxed(lean_object* v_init_2085_, lean_object* v___x_2086_, lean_object* v_val_2087_, lean_object* v_cmd_2088_, lean_object* v_onUnsolved_2089_, lean_object* v___y_2090_, lean_object* v_n_2091_, lean_object* v_b_2092_, lean_object* v___y_2093_, lean_object* v___y_2094_, lean_object* v___y_2095_){
_start:
{
uint8_t v_onUnsolved_boxed_2096_; uint8_t v___y_11644__boxed_2097_; lean_object* v_res_2098_; 
v_onUnsolved_boxed_2096_ = lean_unbox(v_onUnsolved_2089_);
v___y_11644__boxed_2097_ = lean_unbox(v___y_2090_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__8(v_init_2085_, v___x_2086_, v_val_2087_, v_cmd_2088_, v_onUnsolved_boxed_2096_, v___y_11644__boxed_2097_, v_n_2091_, v_b_2092_, v___y_2093_, v___y_2094_);
v_res_2098_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2098_, 0, _res.v0);
}
lean_dec(v___y_2094_);
lean_dec_ref(v___y_2093_);
lean_dec_ref(v_n_2091_);
lean_dec_ref(v_val_2087_);
lean_dec_ref(v___x_2086_);
lean_dec_ref(v_init_2085_);
return v_res_2098_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5(lean_object* v___x_2099_, lean_object* v_val_2100_, lean_object* v_cmd_2101_, uint8_t v_onUnsolved_2102_, uint8_t v___y_2103_, lean_object* v_t_2104_, lean_object* v_init_2105_, lean_object* v___y_2106_, lean_object* v___y_2107_){
_start:
{
lean_object* v_root_2109_; lean_object* v_tail_2110_; lean_object* v___y_2111_; uint8_t v___y_2112_; 
v_root_2109_ = lean_ctor_get(v_t_2104_, 0);
v_tail_2110_ = lean_ctor_get(v_t_2104_, 1);
lean_inc(v_cmd_2101_);
lean_inc_ref(v_init_2105_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__8(v_init_2105_, v___x_2099_, v_val_2100_, v_cmd_2101_, v_onUnsolved_2102_, v___y_2103_, v_root_2109_, v_init_2105_, v___y_2106_, v___y_2107_);
v___y_2111_ = _res.v0;
v___y_2112_ = _res.v1;
}
lean_dec_ref(v_init_2105_);
if (v___y_2112_ == 0)
{
if (lean_obj_tag(v___y_2111_) == 0)
{
lean_object* v_a_2113_; uint8_t v_tag_2114_; 
lean_dec(v_cmd_2101_);
v_a_2113_ = lean_ctor_get(v___y_2111_, 0);
lean_inc(v_a_2113_);
lean_dec_ref_known(v___y_2111_, 1);
v_tag_2114_ = 0;
struct lean_results_1 _res = {v_a_2113_, v_tag_2114_};
return _res;
}
else
{
lean_object* v_a_2115_; lean_object* v___x_2116_; lean_object* v___x_2117_; size_t v_sz_2118_; size_t v___x_2119_; lean_object* v___y_2120_; uint8_t v___y_2121_; 
v_a_2115_ = lean_ctor_get(v___y_2111_, 0);
lean_inc(v_a_2115_);
lean_dec_ref_known(v___y_2111_, 1);
v___x_2116_ = lean_box(0);
v___x_2117_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2117_, 0, v___x_2116_);
lean_ctor_set(v___x_2117_, 1, v_a_2115_);
v_sz_2118_ = lean_array_size(v_tail_2110_);
v___x_2119_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9(v___x_2099_, v_val_2100_, v_cmd_2101_, v_onUnsolved_2102_, v___y_2103_, v_tail_2110_, v_sz_2118_, v___x_2119_, v___x_2117_, v___y_2106_, v___y_2107_);
v___y_2120_ = _res.v0;
v___y_2121_ = _res.v1;
}
if (v___y_2121_ == 0)
{
lean_object* v_fst_2122_; 
v_fst_2122_ = lean_ctor_get(v___y_2120_, 0);
if (!lean_is_scalar(v_fst_2122_))
{
lean_object* v_val_2125_; uint8_t v_tag_2126_; 
lean_inc_ref(v_fst_2122_);
lean_dec(v___y_2120_);
v_val_2125_ = lean_ctor_get(v_fst_2122_, 0);
lean_inc(v_val_2125_);
lean_dec_ref_known(v_fst_2122_, 1);
v_tag_2126_ = 0;
struct lean_results_1 _res = {v_val_2125_, v_tag_2126_};
return _res;
}
else
{
lean_object* v_snd_2123_; uint8_t v_tag_2124_; 
v_snd_2123_ = lean_ctor_get(v___y_2120_, 1);
lean_inc(v_snd_2123_);
lean_dec(v___y_2120_);
v_tag_2124_ = 0;
struct lean_results_1 _res = {v_snd_2123_, v_tag_2124_};
return _res;
}
}
else
{
uint8_t v_tag_2127_; 
v_tag_2127_ = 1;
struct lean_results_1 _res = {v___y_2120_, v_tag_2127_};
return _res;
}
}
}
else
{
uint8_t v_tag_2128_; 
lean_dec(v_cmd_2101_);
v_tag_2128_ = 1;
struct lean_results_1 _res = {v___y_2111_, v_tag_2128_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5___boxed(lean_object* v___x_2129_, lean_object* v_val_2130_, lean_object* v_cmd_2131_, lean_object* v_onUnsolved_2132_, lean_object* v___y_2133_, lean_object* v_t_2134_, lean_object* v_init_2135_, lean_object* v___y_2136_, lean_object* v___y_2137_, lean_object* v___y_2138_){
_start:
{
uint8_t v_onUnsolved_boxed_2139_; uint8_t v___y_11760__boxed_2140_; lean_object* v_res_2141_; 
v_onUnsolved_boxed_2139_ = lean_unbox(v_onUnsolved_2132_);
v___y_11760__boxed_2140_ = lean_unbox(v___y_2133_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5(v___x_2129_, v_val_2130_, v_cmd_2131_, v_onUnsolved_boxed_2139_, v___y_11760__boxed_2140_, v_t_2134_, v_init_2135_, v___y_2136_, v___y_2137_);
v_res_2141_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2141_, 0, _res.v0);
}
lean_dec(v___y_2137_);
lean_dec_ref(v___y_2136_);
lean_dec_ref(v_t_2134_);
lean_dec_ref(v_val_2130_);
lean_dec_ref(v___x_2129_);
return v_res_2141_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints___closed__0(void){
_start:
{
lean_object* v___x_2142_; lean_object* v___x_2143_; lean_object* v___x_2144_; 
v___x_2142_ = lean_box(0);
v___x_2143_ = lean_unsigned_to_nat(16u);
v___x_2144_ = lean_mk_array(v___x_2143_, v___x_2142_);
return v___x_2144_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints___closed__1(void){
_start:
{
lean_object* v___x_2145_; lean_object* v___x_2146_; lean_object* v___x_2147_; 
v___x_2145_ = lean_obj_once(&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints___closed__0, &l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints___closed__0_once, _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints___closed__0);
v___x_2146_ = lean_unsigned_to_nat(0u);
v___x_2147_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2147_, 0, v___x_2146_);
lean_ctor_set(v___x_2147_, 1, v___x_2145_);
return v___x_2147_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints(lean_object* v_cmd_2151_, lean_object* v_opts_2152_, lean_object* v_tree_2153_, lean_object* v_msgs_2154_, lean_object* v_a_2155_, lean_object* v_a_2156_){
_start:
{
uint8_t v___y_2159_; uint8_t v___y_2160_; lean_object* v___y_2161_; lean_object* v___y_2162_; lean_object* v___y_2163_; uint8_t v___y_2177_; uint8_t v___y_2178_; lean_object* v_acc_2179_; lean_object* v___y_2180_; lean_object* v___y_2181_; lean_object* v___f_2183_; uint8_t v___y_2185_; lean_object* v___x_2192_; uint8_t v___x_2193_; 
v___f_2183_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints___closed__2));
v___x_2192_ = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTry_onEmptyProof;
v___x_2193_ = l_Lean_Option_get___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__0(v_opts_2152_, v___x_2192_);
if (v___x_2193_ == 0)
{
lean_object* v___x_2194_; uint8_t v___x_2195_; 
v___x_2194_ = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_tactic_tryOnEmptyBy;
v___x_2195_ = l_Lean_Option_get___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__0(v_opts_2152_, v___x_2194_);
v___y_2185_ = v___x_2195_;
goto v___jp_2184_;
}
else
{
v___y_2185_ = v___x_2193_;
goto v___jp_2184_;
}
v___jp_2158_:
{
uint8_t v___x_2164_; lean_object* v___x_2165_; 
v___x_2164_ = 1;
v___x_2165_ = l_Lean_Syntax_getRange_x3f(v_cmd_2151_, v___x_2164_);
if (lean_obj_tag(v___x_2165_) == 1)
{
lean_object* v_val_2166_; lean_object* v_fileMap_2167_; lean_object* v___x_2168_; lean_object* v___x_2169_; lean_object* v___y_2170_; uint8_t v___y_2171_; 
v_val_2166_ = lean_ctor_get(v___x_2165_, 0);
lean_inc(v_val_2166_);
lean_dec_ref_known(v___x_2165_, 1);
v_fileMap_2167_ = lean_ctor_get(v___y_2162_, 1);
v___x_2168_ = lean_obj_once(&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints___closed__1, &l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints___closed__1_once, _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints___closed__1);
v___x_2169_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2169_, 0, v___y_2161_);
lean_ctor_set(v___x_2169_, 1, v___x_2168_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5(v_fileMap_2167_, v_val_2166_, v_cmd_2151_, v___y_2160_, v___y_2159_, v_msgs_2154_, v___x_2169_, v___y_2162_, v___y_2163_);
v___y_2170_ = _res.v0;
v___y_2171_ = _res.v1;
}
lean_dec(v_val_2166_);
if (v___y_2171_ == 0)
{
lean_object* v_fst_2172_; uint8_t v_tag_2173_; 
v_fst_2172_ = lean_ctor_get(v___y_2170_, 0);
lean_inc(v_fst_2172_);
lean_dec(v___y_2170_);
v_tag_2173_ = 0;
struct lean_results_1 _res = {v_fst_2172_, v_tag_2173_};
return _res;
}
else
{
uint8_t v_tag_2174_; 
v_tag_2174_ = 1;
struct lean_results_1 _res = {v___y_2170_, v_tag_2174_};
return _res;
}
}
else
{
uint8_t v_tag_2175_; 
lean_dec(v___x_2165_);
lean_dec(v_cmd_2151_);
v_tag_2175_ = 0;
struct lean_results_1 _res = {v___y_2161_, v_tag_2175_};
return _res;
}
}
v___jp_2176_:
{
if (v___y_2177_ == 0)
{
if (v___y_2178_ == 0)
{
uint8_t v_tag_2182_; 
lean_dec(v_cmd_2151_);
v_tag_2182_ = 0;
struct lean_results_1 _res = {v_acc_2179_, v_tag_2182_};
return _res;
}
else
{
v___y_2159_ = v___y_2178_;
v___y_2160_ = v___y_2177_;
v___y_2161_ = v_acc_2179_;
v___y_2162_ = v___y_2180_;
v___y_2163_ = v___y_2181_;
goto v___jp_2158_;
}
}
else
{
v___y_2159_ = v___y_2178_;
v___y_2160_ = v___y_2177_;
v___y_2161_ = v_acc_2179_;
v___y_2162_ = v___y_2180_;
v___y_2163_ = v___y_2181_;
goto v___jp_2158_;
}
}
v___jp_2184_:
{
lean_object* v___x_2186_; uint8_t v_onUnsolved_2187_; lean_object* v___x_2188_; uint8_t v_onSorry_2189_; lean_object* v_acc_2190_; 
v___x_2186_ = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTry_onUnsolvedGoal;
v_onUnsolved_2187_ = l_Lean_Option_get___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__0(v_opts_2152_, v___x_2186_);
v___x_2188_ = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTry_onSorry;
v_onSorry_2189_ = l_Lean_Option_get___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__0(v_opts_2152_, v___x_2188_);
v_acc_2190_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints___closed__3));
if (v_onSorry_2189_ == 0)
{
lean_dec_ref(v_tree_2153_);
v___y_2177_ = v_onUnsolved_2187_;
v___y_2178_ = v___y_2185_;
v_acc_2179_ = v_acc_2190_;
v___y_2180_ = v_a_2155_;
v___y_2181_ = v_a_2156_;
goto v___jp_2176_;
}
else
{
lean_object* v_acc_2191_; 
v_acc_2191_ = l_Lean_Elab_InfoTree_foldInfo___redArg(v___f_2183_, v_acc_2190_, v_tree_2153_);
v___y_2177_ = v_onUnsolved_2187_;
v___y_2178_ = v___y_2185_;
v_acc_2179_ = v_acc_2191_;
v___y_2180_ = v_a_2155_;
v___y_2181_ = v_a_2156_;
goto v___jp_2176_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints___boxed(lean_object* v_cmd_2196_, lean_object* v_opts_2197_, lean_object* v_tree_2198_, lean_object* v_msgs_2199_, lean_object* v_a_2200_, lean_object* v_a_2201_, lean_object* v_a_2202_){
_start:
{
lean_object* v_res_2203_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints(v_cmd_2196_, v_opts_2197_, v_tree_2198_, v_msgs_2199_, v_a_2200_, v_a_2201_);
v_res_2203_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2203_, 0, _res.v0);
}
lean_dec(v_a_2201_);
lean_dec_ref(v_a_2200_);
lean_dec_ref(v_msgs_2199_);
lean_dec_ref(v_opts_2197_);
return v_res_2203_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__1(lean_object* v_00_u03b2_2204_, lean_object* v_m_2205_, lean_object* v_a_2206_){
_start:
{
uint8_t v___x_2207_; 
v___x_2207_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__1___redArg(v_m_2205_, v_a_2206_);
return v___x_2207_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__1___boxed(lean_object* v_00_u03b2_2208_, lean_object* v_m_2209_, lean_object* v_a_2210_){
_start:
{
uint8_t v_res_2211_; lean_object* v_r_2212_; 
v_res_2211_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__1(v_00_u03b2_2208_, v_m_2209_, v_a_2210_);
lean_dec_ref(v_a_2210_);
lean_dec_ref(v_m_2209_);
v_r_2212_ = lean_box(v_res_2211_);
return v_r_2212_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__2(lean_object* v_00_u03b2_2213_, lean_object* v_m_2214_, lean_object* v_a_2215_, lean_object* v_b_2216_){
_start:
{
lean_object* v___x_2217_; 
v___x_2217_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__2___redArg(v_m_2214_, v_a_2215_, v_b_2216_);
return v___x_2217_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__3(lean_object* v___x_2218_, lean_object* v_fst_2219_, lean_object* v_snd_2220_, lean_object* v___x_2221_, lean_object* v_as_2222_, size_t v_sz_2223_, size_t v_i_2224_, lean_object* v_b_2225_, lean_object* v___y_2226_, lean_object* v___y_2227_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__3___redArg(v___x_2218_, v_fst_2219_, v_snd_2220_, v___x_2221_, v_as_2222_, v_sz_2223_, v_i_2224_, v_b_2225_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__3___boxed(lean_object* v___x_2231_, lean_object* v_fst_2232_, lean_object* v_snd_2233_, lean_object* v___x_2234_, lean_object* v_as_2235_, lean_object* v_sz_2236_, lean_object* v_i_2237_, lean_object* v_b_2238_, lean_object* v___y_2239_, lean_object* v___y_2240_, lean_object* v___y_2241_){
_start:
{
size_t v_sz_boxed_2242_; size_t v_i_boxed_2243_; lean_object* v_res_2244_; 
v_sz_boxed_2242_ = lean_unbox_usize(v_sz_2236_);
lean_dec(v_sz_2236_);
v_i_boxed_2243_ = lean_unbox_usize(v_i_2237_);
lean_dec(v_i_2237_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__3(v___x_2231_, v_fst_2232_, v_snd_2233_, v___x_2234_, v_as_2235_, v_sz_boxed_2242_, v_i_boxed_2243_, v_b_2238_, v___y_2239_, v___y_2240_);
v_res_2244_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2244_, 0, _res.v0);
}
lean_dec(v___y_2240_);
lean_dec_ref(v___y_2239_);
lean_dec_ref(v_as_2235_);
return v_res_2244_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4_spec__6(lean_object* v_msgData_2245_, lean_object* v___y_2246_, lean_object* v___y_2247_){
_start:
{
return l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4_spec__6___redArg(v_msgData_2245_, v___y_2247_);
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4_spec__6___boxed(lean_object* v_msgData_2251_, lean_object* v___y_2252_, lean_object* v___y_2253_, lean_object* v___y_2254_){
_start:
{
lean_object* v_res_2255_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4_spec__6(v_msgData_2251_, v___y_2252_, v___y_2253_);
v_res_2255_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2255_, 0, _res.v0);
}
lean_dec(v___y_2253_);
lean_dec_ref(v___y_2252_);
return v_res_2255_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__1_spec__1(lean_object* v_00_u03b2_2256_, lean_object* v_a_2257_, lean_object* v_x_2258_){
_start:
{
uint8_t v___x_2259_; 
v___x_2259_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__1_spec__1___redArg(v_a_2257_, v_x_2258_);
return v___x_2259_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__1_spec__1___boxed(lean_object* v_00_u03b2_2260_, lean_object* v_a_2261_, lean_object* v_x_2262_){
_start:
{
uint8_t v_res_2263_; lean_object* v_r_2264_; 
v_res_2263_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__1_spec__1(v_00_u03b2_2260_, v_a_2261_, v_x_2262_);
lean_dec(v_x_2262_);
lean_dec_ref(v_a_2261_);
v_r_2264_ = lean_box(v_res_2263_);
return v_r_2264_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__2_spec__3(lean_object* v_00_u03b2_2265_, lean_object* v_data_2266_){
_start:
{
lean_object* v___x_2267_; 
v___x_2267_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__2_spec__3___redArg(v_data_2266_);
return v___x_2267_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__2_spec__3_spec__4(lean_object* v_00_u03b2_2268_, lean_object* v_i_2269_, lean_object* v_source_2270_, lean_object* v_target_2271_){
_start:
{
lean_object* v___x_2272_; 
v___x_2272_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__2_spec__3_spec__4___redArg(v_i_2269_, v_source_2270_, v_target_2271_);
return v___x_2272_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__2_spec__3_spec__4_spec__9(lean_object* v_00_u03b2_2273_, lean_object* v_x_2274_, lean_object* v_x_2275_){
_start:
{
lean_object* v___x_2276_; 
v___x_2276_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__2_spec__3_spec__4_spec__9___redArg(v_x_2274_, v_x_2275_);
return v___x_2276_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__2___redArg___lam__0(lean_object* v_x_2277_, lean_object* v___y_2278_, lean_object* v___y_2279_, lean_object* v___y_2280_, lean_object* v___y_2281_, lean_object* v___y_2282_, lean_object* v___y_2283_){
_start:
{
lean_object* v___x_2285_; 
lean_inc(v___y_2279_);
lean_inc_ref(v___y_2278_);
v___x_2285_ = lean_apply_7(v_x_2277_, v___y_2278_, v___y_2279_, v___y_2280_, v___y_2281_, v___y_2282_, v___y_2283_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2285_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2285_);
lean_dec_ref(v___x_2285_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__2___redArg___lam__0___boxed(lean_object* v_x_2286_, lean_object* v___y_2287_, lean_object* v___y_2288_, lean_object* v___y_2289_, lean_object* v___y_2290_, lean_object* v___y_2291_, lean_object* v___y_2292_, lean_object* v___y_2293_){
_start:
{
lean_object* v_res_2294_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__2___redArg___lam__0(v_x_2286_, v___y_2287_, v___y_2288_, v___y_2289_, v___y_2290_, v___y_2291_, v___y_2292_);
v_res_2294_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2294_, 0, _res.v0);
}
lean_dec(v___y_2288_);
lean_dec_ref(v___y_2287_);
return v_res_2294_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__2___redArg(lean_object* v_mvarId_2295_, lean_object* v_x_2296_, lean_object* v___y_2297_, lean_object* v___y_2298_, lean_object* v___y_2299_, lean_object* v___y_2300_, lean_object* v___y_2301_, lean_object* v___y_2302_){
_start:
{
lean_object* v___f_2304_; lean_object* v___y_2305_; uint8_t v___y_2306_; 
lean_inc(v___y_2298_);
lean_inc_ref(v___y_2297_);
v___f_2304_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__2___redArg___lam__0___boxed), 8, 3);
lean_closure_set(v___f_2304_, 0, v_x_2296_);
lean_closure_set(v___f_2304_, 1, v___y_2297_);
lean_closure_set(v___f_2304_, 2, v___y_2298_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_2295_, v___f_2304_, v___y_2299_, v___y_2300_, v___y_2301_, v___y_2302_);
v___y_2305_ = _res.v0;
v___y_2306_ = _res.v1;
}
if (v___y_2306_ == 0)
{
struct lean_results_1 _res = {v___y_2305_, v___y_2306_};
return _res;
}
else
{
uint8_t v_tag_2307_; 
v_tag_2307_ = 1;
struct lean_results_1 _res = {v___y_2305_, v_tag_2307_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__2___redArg___boxed(lean_object* v_mvarId_2308_, lean_object* v_x_2309_, lean_object* v___y_2310_, lean_object* v___y_2311_, lean_object* v___y_2312_, lean_object* v___y_2313_, lean_object* v___y_2314_, lean_object* v___y_2315_, lean_object* v___y_2316_){
_start:
{
lean_object* v_res_2317_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__2___redArg(v_mvarId_2308_, v_x_2309_, v___y_2310_, v___y_2311_, v___y_2312_, v___y_2313_, v___y_2314_, v___y_2315_);
v_res_2317_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2317_, 0, _res.v0);
}
lean_dec(v___y_2315_);
lean_dec_ref(v___y_2314_);
lean_dec(v___y_2313_);
lean_dec_ref(v___y_2312_);
lean_dec(v___y_2311_);
lean_dec_ref(v___y_2310_);
return v_res_2317_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__2(lean_object* v_00_u03b1_2318_, lean_object* v_mvarId_2319_, lean_object* v_x_2320_, lean_object* v___y_2321_, lean_object* v___y_2322_, lean_object* v___y_2323_, lean_object* v___y_2324_, lean_object* v___y_2325_, lean_object* v___y_2326_){
_start:
{
return l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__2___redArg(v_mvarId_2319_, v_x_2320_, v___y_2321_, v___y_2322_, v___y_2323_, v___y_2324_, v___y_2325_, v___y_2326_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__2___boxed(lean_object* v_00_u03b1_2330_, lean_object* v_mvarId_2331_, lean_object* v_x_2332_, lean_object* v___y_2333_, lean_object* v___y_2334_, lean_object* v___y_2335_, lean_object* v___y_2336_, lean_object* v___y_2337_, lean_object* v___y_2338_, lean_object* v___y_2339_){
_start:
{
lean_object* v_res_2340_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__2(v_00_u03b1_2330_, v_mvarId_2331_, v_x_2332_, v___y_2333_, v___y_2334_, v___y_2335_, v___y_2336_, v___y_2337_, v___y_2338_);
v_res_2340_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2340_, 0, _res.v0);
}
lean_dec(v___y_2338_);
lean_dec_ref(v___y_2337_);
lean_dec(v___y_2336_);
lean_dec_ref(v___y_2335_);
lean_dec(v___y_2334_);
lean_dec_ref(v___y_2333_);
return v_res_2340_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__0(lean_object* v_____r_2345_, lean_object* v___y_2346_, lean_object* v___y_2347_, lean_object* v___y_2348_, lean_object* v___y_2349_, lean_object* v___y_2350_, lean_object* v___y_2351_, lean_object* v___y_2352_, lean_object* v___y_2353_){
_start:
{
lean_object* v___x_2355_; uint8_t v_tag_2356_; 
v___x_2355_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__0___closed__1));
v_tag_2356_ = 0;
struct lean_results_1 _res = {v___x_2355_, v_tag_2356_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__0___boxed(lean_object* v_____r_2357_, lean_object* v___y_2358_, lean_object* v___y_2359_, lean_object* v___y_2360_, lean_object* v___y_2361_, lean_object* v___y_2362_, lean_object* v___y_2363_, lean_object* v___y_2364_, lean_object* v___y_2365_, lean_object* v___y_2366_){
_start:
{
lean_object* v_res_2367_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__0(v_____r_2357_, v___y_2358_, v___y_2359_, v___y_2360_, v___y_2361_, v___y_2362_, v___y_2363_, v___y_2364_, v___y_2365_);
v_res_2367_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2367_, 0, _res.v0);
}
lean_dec(v___y_2365_);
lean_dec_ref(v___y_2364_);
lean_dec(v___y_2363_);
lean_dec_ref(v___y_2362_);
lean_dec(v___y_2361_);
lean_dec_ref(v___y_2360_);
lean_dec(v___y_2359_);
lean_dec_ref(v___y_2358_);
return v_res_2367_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__1(lean_object* v_____r_2368_, lean_object* v___y_2369_, lean_object* v___y_2370_, lean_object* v___y_2371_, lean_object* v___y_2372_){
_start:
{
lean_object* v___x_2374_; uint8_t v_tag_2375_; 
v___x_2374_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__0___closed__1));
v_tag_2375_ = 0;
struct lean_results_1 _res = {v___x_2374_, v_tag_2375_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__1___boxed(lean_object* v_____r_2376_, lean_object* v___y_2377_, lean_object* v___y_2378_, lean_object* v___y_2379_, lean_object* v___y_2380_, lean_object* v___y_2381_){
_start:
{
lean_object* v_res_2382_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__1(v_____r_2376_, v___y_2377_, v___y_2378_, v___y_2379_, v___y_2380_);
v_res_2382_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2382_, 0, _res.v0);
}
lean_dec(v___y_2380_);
lean_dec_ref(v___y_2379_);
lean_dec(v___y_2378_);
lean_dec_ref(v___y_2377_);
return v_res_2382_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__2(uint8_t v___x_2383_, lean_object* v_x_2384_){
_start:
{
return v___x_2383_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__2___boxed(lean_object* v___x_2385_, lean_object* v_x_2386_){
_start:
{
uint8_t v___x_9350__boxed_2387_; uint8_t v_res_2388_; lean_object* v_r_2389_; 
v___x_9350__boxed_2387_ = lean_unbox(v___x_2385_);
v_res_2388_ = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__2(v___x_9350__boxed_2387_, v_x_2386_);
lean_dec(v_x_2386_);
v_r_2389_ = lean_box(v_res_2388_);
return v_r_2389_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__1_spec__2(lean_object* v_msgData_2390_, lean_object* v___y_2391_, lean_object* v___y_2392_, lean_object* v___y_2393_, lean_object* v___y_2394_){
_start:
{
lean_object* v___x_2396_; lean_object* v_env_2397_; uint8_t v___x_2398_; lean_object* v_env_2399_; lean_object* v___x_2400_; lean_object* v_toCold_2401_; lean_object* v_mctx_2402_; lean_object* v_lctx_2403_; lean_object* v_options_2404_; lean_object* v___x_2405_; lean_object* v___x_2406_; uint8_t v_tag_2407_; 
v___x_2396_ = lean_st_ref_get(v___y_2394_);
v_env_2397_ = lean_ctor_get(v___x_2396_, 0);
lean_inc_ref(v_env_2397_);
lean_dec(v___x_2396_);
v___x_2398_ = 0;
v_env_2399_ = l_Lean_Environment_setRecordingDeps(v_env_2397_, v___x_2398_);
v___x_2400_ = lean_st_ref_get(v___y_2392_);
v_toCold_2401_ = lean_ctor_get(v___y_2393_, 0);
v_mctx_2402_ = lean_ctor_get(v___x_2400_, 0);
lean_inc_ref(v_mctx_2402_);
lean_dec(v___x_2400_);
v_lctx_2403_ = lean_ctor_get(v___y_2391_, 2);
v_options_2404_ = lean_ctor_get(v_toCold_2401_, 2);
lean_inc_ref(v_options_2404_);
lean_inc_ref(v_lctx_2403_);
v___x_2405_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2405_, 0, v_env_2399_);
lean_ctor_set(v___x_2405_, 1, v_mctx_2402_);
lean_ctor_set(v___x_2405_, 2, v_lctx_2403_);
lean_ctor_set(v___x_2405_, 3, v_options_2404_);
v___x_2406_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2406_, 0, v___x_2405_);
lean_ctor_set(v___x_2406_, 1, v_msgData_2390_);
v_tag_2407_ = 0;
struct lean_results_1 _res = {v___x_2406_, v_tag_2407_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__1_spec__2___boxed(lean_object* v_msgData_2408_, lean_object* v___y_2409_, lean_object* v___y_2410_, lean_object* v___y_2411_, lean_object* v___y_2412_, lean_object* v___y_2413_){
_start:
{
lean_object* v_res_2414_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__1_spec__2(v_msgData_2408_, v___y_2409_, v___y_2410_, v___y_2411_, v___y_2412_);
v_res_2414_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2414_, 0, _res.v0);
}
lean_dec(v___y_2412_);
lean_dec_ref(v___y_2411_);
lean_dec(v___y_2410_);
lean_dec_ref(v___y_2409_);
return v_res_2414_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__1___redArg(lean_object* v_cls_2415_, lean_object* v_msg_2416_, lean_object* v___y_2417_, lean_object* v___y_2418_, lean_object* v___y_2419_, lean_object* v___y_2420_){
_start:
{
lean_object* v_ref_2422_; lean_object* v___y_2423_; uint8_t v___y_2424_; lean_object* v___x_2425_; lean_object* v_traceState_2426_; lean_object* v_env_2427_; lean_object* v_nextMacroScope_2428_; lean_object* v_ngen_2429_; lean_object* v_auxDeclNGen_2430_; lean_object* v_cache_2431_; lean_object* v_recordedDeps_2432_; lean_object* v_messages_2433_; lean_object* v_infoState_2434_; lean_object* v_snapshotTasks_2435_; lean_object* v___x_2437_; uint8_t v_isShared_2438_; uint8_t v_isSharedCheck_2463_; 
v_ref_2422_ = lean_ctor_get(v___y_2419_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__1_spec__2(v_msg_2416_, v___y_2417_, v___y_2418_, v___y_2419_, v___y_2420_);
v___y_2423_ = _res.v0;
v___y_2424_ = _res.v1;
}
v___x_2425_ = lean_st_ref_take(v___y_2420_);
v_traceState_2426_ = lean_ctor_get(v___x_2425_, 4);
v_env_2427_ = lean_ctor_get(v___x_2425_, 0);
v_nextMacroScope_2428_ = lean_ctor_get(v___x_2425_, 1);
v_ngen_2429_ = lean_ctor_get(v___x_2425_, 2);
v_auxDeclNGen_2430_ = lean_ctor_get(v___x_2425_, 3);
v_cache_2431_ = lean_ctor_get(v___x_2425_, 5);
v_recordedDeps_2432_ = lean_ctor_get(v___x_2425_, 6);
v_messages_2433_ = lean_ctor_get(v___x_2425_, 7);
v_infoState_2434_ = lean_ctor_get(v___x_2425_, 8);
v_snapshotTasks_2435_ = lean_ctor_get(v___x_2425_, 9);
v_isSharedCheck_2463_ = !lean_is_exclusive(v___x_2425_);
if (v_isSharedCheck_2463_ == 0)
{
v___x_2437_ = v___x_2425_;
v_isShared_2438_ = v_isSharedCheck_2463_;
goto v_resetjp_2436_;
}
else
{
lean_inc(v_snapshotTasks_2435_);
lean_inc(v_infoState_2434_);
lean_inc(v_messages_2433_);
lean_inc(v_recordedDeps_2432_);
lean_inc(v_cache_2431_);
lean_inc(v_traceState_2426_);
lean_inc(v_auxDeclNGen_2430_);
lean_inc(v_ngen_2429_);
lean_inc(v_nextMacroScope_2428_);
lean_inc(v_env_2427_);
lean_dec(v___x_2425_);
v___x_2437_ = lean_box(0);
v_isShared_2438_ = v_isSharedCheck_2463_;
goto v_resetjp_2436_;
}
v_resetjp_2436_:
{
uint64_t v_tid_2439_; lean_object* v_traces_2440_; lean_object* v___x_2442_; uint8_t v_isShared_2443_; uint8_t v_isSharedCheck_2462_; 
v_tid_2439_ = lean_ctor_get_uint64(v_traceState_2426_, sizeof(void*)*1);
v_traces_2440_ = lean_ctor_get(v_traceState_2426_, 0);
v_isSharedCheck_2462_ = !lean_is_exclusive(v_traceState_2426_);
if (v_isSharedCheck_2462_ == 0)
{
v___x_2442_ = v_traceState_2426_;
v_isShared_2443_ = v_isSharedCheck_2462_;
goto v_resetjp_2441_;
}
else
{
lean_inc(v_traces_2440_);
lean_dec(v_traceState_2426_);
v___x_2442_ = lean_box(0);
v_isShared_2443_ = v_isSharedCheck_2462_;
goto v_resetjp_2441_;
}
v_resetjp_2441_:
{
lean_object* v___x_2444_; lean_object* v___x_2445_; double v___x_2446_; uint8_t v___x_2447_; lean_object* v___x_2448_; lean_object* v___x_2449_; lean_object* v___x_2450_; lean_object* v___x_2451_; lean_object* v___x_2452_; lean_object* v___x_2453_; lean_object* v___x_2455_; 
v___x_2444_ = lean_box(0);
v___x_2445_ = lean_box(0);
v___x_2446_ = lean_float_of_bits(0ULL);
v___x_2447_ = 0;
v___x_2448_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_mkEmptyRangeStx___closed__0));
v___x_2449_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_2449_, 0, v_cls_2415_);
lean_ctor_set(v___x_2449_, 1, v___x_2445_);
lean_ctor_set(v___x_2449_, 2, v___x_2448_);
lean_ctor_set_float(v___x_2449_, sizeof(void*)*3, v___x_2446_);
lean_ctor_set_float(v___x_2449_, sizeof(void*)*3 + 8, v___x_2446_);
lean_ctor_set_uint8(v___x_2449_, sizeof(void*)*3 + 16, v___x_2447_);
v___x_2450_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4___closed__0));
v___x_2451_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_2451_, 0, v___x_2449_);
lean_ctor_set(v___x_2451_, 1, v___y_2423_);
lean_ctor_set(v___x_2451_, 2, v___x_2450_);
lean_inc(v_ref_2422_);
v___x_2452_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2452_, 0, v_ref_2422_);
lean_ctor_set(v___x_2452_, 1, v___x_2451_);
v___x_2453_ = l_Lean_PersistentArray_push___redArg(v_traces_2440_, v___x_2452_);
if (v_isShared_2443_ == 0)
{
lean_ctor_set(v___x_2442_, 0, v___x_2453_);
v___x_2455_ = v___x_2442_;
goto v_reusejp_2454_;
}
else
{
lean_object* v_reuseFailAlloc_2461_; 
v_reuseFailAlloc_2461_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2461_, 0, v___x_2453_);
lean_ctor_set_uint64(v_reuseFailAlloc_2461_, sizeof(void*)*1, v_tid_2439_);
v___x_2455_ = v_reuseFailAlloc_2461_;
goto v_reusejp_2454_;
}
v_reusejp_2454_:
{
lean_object* v___x_2457_; 
if (v_isShared_2438_ == 0)
{
lean_ctor_set(v___x_2437_, 4, v___x_2455_);
v___x_2457_ = v___x_2437_;
goto v_reusejp_2456_;
}
else
{
lean_object* v_reuseFailAlloc_2460_; 
v_reuseFailAlloc_2460_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2460_, 0, v_env_2427_);
lean_ctor_set(v_reuseFailAlloc_2460_, 1, v_nextMacroScope_2428_);
lean_ctor_set(v_reuseFailAlloc_2460_, 2, v_ngen_2429_);
lean_ctor_set(v_reuseFailAlloc_2460_, 3, v_auxDeclNGen_2430_);
lean_ctor_set(v_reuseFailAlloc_2460_, 4, v___x_2455_);
lean_ctor_set(v_reuseFailAlloc_2460_, 5, v_cache_2431_);
lean_ctor_set(v_reuseFailAlloc_2460_, 6, v_recordedDeps_2432_);
lean_ctor_set(v_reuseFailAlloc_2460_, 7, v_messages_2433_);
lean_ctor_set(v_reuseFailAlloc_2460_, 8, v_infoState_2434_);
lean_ctor_set(v_reuseFailAlloc_2460_, 9, v_snapshotTasks_2435_);
v___x_2457_ = v_reuseFailAlloc_2460_;
goto v_reusejp_2456_;
}
v_reusejp_2456_:
{
lean_object* v___x_2458_; uint8_t v_tag_2459_; 
v___x_2458_ = lean_st_ref_put(v___y_2420_, v___x_2457_);
v_tag_2459_ = 0;
struct lean_results_1 _res = {v___x_2444_, v_tag_2459_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__1___redArg___boxed(lean_object* v_cls_2464_, lean_object* v_msg_2465_, lean_object* v___y_2466_, lean_object* v___y_2467_, lean_object* v___y_2468_, lean_object* v___y_2469_, lean_object* v___y_2470_){
_start:
{
lean_object* v_res_2471_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__1___redArg(v_cls_2464_, v_msg_2465_, v___y_2466_, v___y_2467_, v___y_2468_, v___y_2469_);
v_res_2471_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2471_, 0, _res.v0);
}
lean_dec(v___y_2469_);
lean_dec_ref(v___y_2468_);
lean_dec(v___y_2467_);
lean_dec_ref(v___y_2466_);
return v_res_2471_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__3___closed__1(void){
_start:
{
lean_object* v___x_2473_; lean_object* v___x_2474_; 
v___x_2473_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__3___closed__0));
v___x_2474_ = l_Lean_stringToMessageData(v___x_2473_);
return v___x_2474_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__3(lean_object* v___x_2475_, lean_object* v___f_2476_, lean_object* v___x_2477_, lean_object* v___x_2478_, lean_object* v___y_2479_, lean_object* v___y_2480_, lean_object* v___y_2481_, lean_object* v___y_2482_, lean_object* v___y_2483_, lean_object* v___y_2484_){
_start:
{
lean_object* v___x_2486_; lean_object* v_a_2488_; lean_object* v___y_2492_; lean_object* v___y_2500_; uint8_t v___y_2501_; 
v___x_2486_ = lean_st_mk_ref(v___x_2475_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_saveState___redArg(v___x_2486_, v___y_2480_, v___y_2482_, v___y_2484_);
v___y_2500_ = _res.v0;
v___y_2501_ = _res.v1;
}
if (v___y_2501_ == 0)
{
lean_object* v___y_2502_; uint8_t v___y_2503_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Try_collectTryCoreSuggestions(v___x_2478_, v___x_2477_, v___x_2486_, v___y_2479_, v___y_2480_, v___y_2481_, v___y_2482_, v___y_2483_, v___y_2484_);
v___y_2502_ = _res.v0;
v___y_2503_ = _res.v1;
}
if (v___y_2503_ == 0)
{
lean_dec(v___y_2500_);
lean_dec(v___y_2484_);
lean_dec_ref(v___y_2483_);
lean_dec(v___y_2482_);
lean_dec_ref(v___y_2481_);
lean_dec(v___y_2480_);
lean_dec_ref(v___y_2479_);
lean_dec_ref(v___x_2477_);
lean_dec_ref(v___f_2476_);
v_a_2488_ = v___y_2502_;
goto v___jp_2487_;
}
else
{
uint8_t v___x_2504_; 
v___x_2504_ = l_Lean_Exception_isInterrupt(v___y_2502_);
if (v___x_2504_ == 0)
{
uint8_t v___x_2505_; 
lean_inc(v___y_2502_);
v___x_2505_ = l_Lean_Exception_isRuntime(v___y_2502_);
if (v___x_2505_ == 0)
{
lean_object* v___y_2506_; uint8_t v___y_2507_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_SavedState_restore___redArg(v___y_2500_, v___x_2505_, v___x_2486_, v___y_2479_, v___y_2480_, v___y_2481_, v___y_2482_, v___y_2483_, v___y_2484_);
v___y_2506_ = _res.v0;
v___y_2507_ = _res.v1;
}
if (v___y_2507_ == 0)
{
uint8_t v___x_2508_; 
lean_dec(v___y_2506_);
lean_inc(v___y_2502_);
v___x_2508_ = l_Lean_Exception_isMaxRecDepth(v___y_2502_);
if (v___x_2508_ == 0)
{
lean_object* v_toCold_2509_; lean_object* v_options_2510_; uint8_t v_hasTrace_2511_; 
v_toCold_2509_ = lean_ctor_get(v___y_2483_, 0);
v_options_2510_ = lean_ctor_get(v_toCold_2509_, 2);
v_hasTrace_2511_ = lean_ctor_get_uint8(v_options_2510_, sizeof(void*)*1);
if (v_hasTrace_2511_ == 0)
{
lean_dec(v___y_2502_);
goto v___jp_2497_;
}
else
{
lean_object* v_inheritedTraceOptions_2512_; lean_object* v___x_2513_; lean_object* v___x_2514_; uint8_t v___x_2515_; 
v_inheritedTraceOptions_2512_ = lean_ctor_get(v_toCold_2509_, 11);
v___x_2513_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__0_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2_));
v___x_2514_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__3);
v___x_2515_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2512_, v_options_2510_, v___x_2514_);
if (v___x_2515_ == 0)
{
lean_dec(v___y_2502_);
goto v___jp_2497_;
}
else
{
lean_object* v___x_2516_; lean_object* v___x_2517_; lean_object* v___x_2518_; lean_object* v___y_2519_; uint8_t v___y_2520_; 
v___x_2516_ = lean_obj_once(&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__3___closed__1, &l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__3___closed__1_once, _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__3___closed__1);
v___x_2517_ = l_Lean_Exception_toMessageData(v___y_2502_);
lean_dec(v___y_2502_);
v___x_2518_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2518_, 0, v___x_2516_);
lean_ctor_set(v___x_2518_, 1, v___x_2517_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__1___redArg(v___x_2513_, v___x_2518_, v___y_2481_, v___y_2482_, v___y_2483_, v___y_2484_);
v___y_2519_ = _res.v0;
v___y_2520_ = _res.v1;
}
if (v___y_2520_ == 0)
{
lean_object* v___x_2521_; 
lean_inc(v___x_2486_);
v___x_2521_ = lean_apply_10(v___f_2476_, v___y_2519_, v___x_2477_, v___x_2486_, v___y_2479_, v___y_2480_, v___y_2481_, v___y_2482_, v___y_2483_, v___y_2484_, lean_box(0));
v___y_2492_ = v___x_2521_;
goto v___jp_2491_;
}
else
{
uint8_t v_tag_2522_; 
lean_dec(v___x_2486_);
lean_dec(v___y_2484_);
lean_dec_ref(v___y_2483_);
lean_dec(v___y_2482_);
lean_dec_ref(v___y_2481_);
lean_dec(v___y_2480_);
lean_dec_ref(v___y_2479_);
lean_dec_ref(v___x_2477_);
lean_dec_ref(v___f_2476_);
v_tag_2522_ = 1;
struct lean_results_1 _res = {v___y_2519_, v_tag_2522_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2523_; 
lean_dec(v___x_2486_);
lean_dec(v___y_2484_);
lean_dec_ref(v___y_2483_);
lean_dec(v___y_2482_);
lean_dec_ref(v___y_2481_);
lean_dec(v___y_2480_);
lean_dec_ref(v___y_2479_);
lean_dec_ref(v___x_2477_);
lean_dec_ref(v___f_2476_);
v_tag_2523_ = 1;
struct lean_results_1 _res = {v___y_2502_, v_tag_2523_};
return _res;
}
}
else
{
uint8_t v_tag_2524_; 
lean_dec(v___y_2502_);
lean_dec(v___x_2486_);
lean_dec(v___y_2484_);
lean_dec_ref(v___y_2483_);
lean_dec(v___y_2482_);
lean_dec_ref(v___y_2481_);
lean_dec(v___y_2480_);
lean_dec_ref(v___y_2479_);
lean_dec_ref(v___x_2477_);
lean_dec_ref(v___f_2476_);
v_tag_2524_ = 1;
struct lean_results_1 _res = {v___y_2506_, v_tag_2524_};
return _res;
}
}
else
{
lean_dec(v___y_2500_);
lean_dec(v___x_2486_);
lean_dec(v___y_2484_);
lean_dec_ref(v___y_2483_);
lean_dec(v___y_2482_);
lean_dec_ref(v___y_2481_);
lean_dec(v___y_2480_);
lean_dec_ref(v___y_2479_);
lean_dec_ref(v___x_2477_);
lean_dec_ref(v___f_2476_);
struct lean_results_1 _res = {v___y_2502_, v___y_2503_};
return _res;
}
}
else
{
lean_dec(v___y_2500_);
lean_dec(v___x_2486_);
lean_dec(v___y_2484_);
lean_dec_ref(v___y_2483_);
lean_dec(v___y_2482_);
lean_dec_ref(v___y_2481_);
lean_dec(v___y_2480_);
lean_dec_ref(v___y_2479_);
lean_dec_ref(v___x_2477_);
lean_dec_ref(v___f_2476_);
struct lean_results_1 _res = {v___y_2502_, v___y_2503_};
return _res;
}
}
}
else
{
uint8_t v_tag_2525_; 
lean_dec(v___x_2486_);
lean_dec(v___y_2484_);
lean_dec_ref(v___y_2483_);
lean_dec(v___y_2482_);
lean_dec_ref(v___y_2481_);
lean_dec(v___y_2480_);
lean_dec_ref(v___y_2479_);
lean_dec_ref(v___x_2478_);
lean_dec_ref(v___x_2477_);
lean_dec_ref(v___f_2476_);
v_tag_2525_ = 1;
struct lean_results_1 _res = {v___y_2500_, v_tag_2525_};
return _res;
}
v___jp_2487_:
{
lean_object* v___x_2489_; uint8_t v_tag_2490_; 
v___x_2489_ = lean_st_ref_get(v___x_2486_);
lean_dec(v___x_2486_);
lean_dec(v___x_2489_);
v_tag_2490_ = 0;
struct lean_results_1 _res = {v_a_2488_, v_tag_2490_};
return _res;
}
v___jp_2491_:
{
if (lean_ptr_tag(v___y_2492_) == 0)
{
lean_object* v_a_2493_; lean_object* v_a_2494_; 
v_a_2493_ = lean_ctor_get(v___y_2492_, 0);
lean_inc(v_a_2493_);
lean_dec_ref_known(v___y_2492_, 1);
v_a_2494_ = lean_ctor_get(v_a_2493_, 0);
lean_inc(v_a_2494_);
lean_dec(v_a_2493_);
v_a_2488_ = v_a_2494_;
goto v___jp_2487_;
}
else
{
lean_object* v_a_2495_; uint8_t v_tag_2496_; 
lean_dec(v___x_2486_);
v_a_2495_ = lean_ctor_get(v___y_2492_, 0);
lean_inc(v_a_2495_);
lean_dec_ref_known(v___y_2492_, 1);
v_tag_2496_ = 1;
struct lean_results_1 _res = {v_a_2495_, v_tag_2496_};
return _res;
}
}
v___jp_2497_:
{
lean_object* v___x_2498_; lean_object* v___x_2499_; 
v___x_2498_ = lean_box(0);
lean_inc(v___x_2486_);
v___x_2499_ = lean_apply_10(v___f_2476_, v___x_2498_, v___x_2477_, v___x_2486_, v___y_2479_, v___y_2480_, v___y_2481_, v___y_2482_, v___y_2483_, v___y_2484_, lean_box(0));
v___y_2492_ = v___x_2499_;
goto v___jp_2491_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__3___boxed(lean_object* v___x_2526_, lean_object* v___f_2527_, lean_object* v___x_2528_, lean_object* v___x_2529_, lean_object* v___y_2530_, lean_object* v___y_2531_, lean_object* v___y_2532_, lean_object* v___y_2533_, lean_object* v___y_2534_, lean_object* v___y_2535_, lean_object* v___y_2536_){
_start:
{
lean_object* v_res_2537_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__3(v___x_2526_, v___f_2527_, v___x_2528_, v___x_2529_, v___y_2530_, v___y_2531_, v___y_2532_, v___y_2533_, v___y_2534_, v___y_2535_);
v_res_2537_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2537_, 0, _res.v0);
}
return v_res_2537_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__4(lean_object* v___x_2538_, uint8_t v___x_2539_, lean_object* v___y_2540_, lean_object* v___y_2541_, lean_object* v___y_2542_, lean_object* v___y_2543_, lean_object* v___y_2544_, lean_object* v___y_2545_){
_start:
{
return l___private_Lean_Elab_SyntheticMVars_0__Lean_Elab_Term_withSynthesizeImp(lean_box(0), v___x_2538_, v___x_2539_, v___y_2540_, v___y_2541_, v___y_2542_, v___y_2543_, v___y_2544_, v___y_2545_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__4___boxed(lean_object* v___x_2549_, lean_object* v___x_2550_, lean_object* v___y_2551_, lean_object* v___y_2552_, lean_object* v___y_2553_, lean_object* v___y_2554_, lean_object* v___y_2555_, lean_object* v___y_2556_, lean_object* v___y_2557_){
_start:
{
uint8_t v___x_9605__boxed_2558_; lean_object* v_res_2559_; 
v___x_9605__boxed_2558_ = lean_unbox(v___x_2550_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__4(v___x_2549_, v___x_9605__boxed_2558_, v___y_2551_, v___y_2552_, v___y_2553_, v___y_2554_, v___y_2555_, v___y_2556_);
v_res_2559_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2559_, 0, _res.v0);
}
lean_dec(v___y_2556_);
lean_dec_ref(v___y_2555_);
lean_dec(v___y_2554_);
lean_dec_ref(v___y_2553_);
lean_dec(v___y_2552_);
lean_dec_ref(v___y_2551_);
return v_res_2559_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__3(lean_object* v_cls_2560_, lean_object* v_msg_2561_, lean_object* v___y_2562_, lean_object* v___y_2563_, lean_object* v___y_2564_, lean_object* v___y_2565_){
_start:
{
lean_object* v_ref_2567_; lean_object* v___y_2568_; uint8_t v___y_2569_; lean_object* v___x_2570_; lean_object* v_traceState_2571_; lean_object* v_env_2572_; lean_object* v_nextMacroScope_2573_; lean_object* v_ngen_2574_; lean_object* v_auxDeclNGen_2575_; lean_object* v_cache_2576_; lean_object* v_recordedDeps_2577_; lean_object* v_messages_2578_; lean_object* v_infoState_2579_; lean_object* v_snapshotTasks_2580_; lean_object* v___x_2582_; uint8_t v_isShared_2583_; uint8_t v_isSharedCheck_2608_; 
v_ref_2567_ = lean_ctor_get(v___y_2564_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__1_spec__2(v_msg_2561_, v___y_2562_, v___y_2563_, v___y_2564_, v___y_2565_);
v___y_2568_ = _res.v0;
v___y_2569_ = _res.v1;
}
v___x_2570_ = lean_st_ref_take(v___y_2565_);
v_traceState_2571_ = lean_ctor_get(v___x_2570_, 4);
v_env_2572_ = lean_ctor_get(v___x_2570_, 0);
v_nextMacroScope_2573_ = lean_ctor_get(v___x_2570_, 1);
v_ngen_2574_ = lean_ctor_get(v___x_2570_, 2);
v_auxDeclNGen_2575_ = lean_ctor_get(v___x_2570_, 3);
v_cache_2576_ = lean_ctor_get(v___x_2570_, 5);
v_recordedDeps_2577_ = lean_ctor_get(v___x_2570_, 6);
v_messages_2578_ = lean_ctor_get(v___x_2570_, 7);
v_infoState_2579_ = lean_ctor_get(v___x_2570_, 8);
v_snapshotTasks_2580_ = lean_ctor_get(v___x_2570_, 9);
v_isSharedCheck_2608_ = !lean_is_exclusive(v___x_2570_);
if (v_isSharedCheck_2608_ == 0)
{
v___x_2582_ = v___x_2570_;
v_isShared_2583_ = v_isSharedCheck_2608_;
goto v_resetjp_2581_;
}
else
{
lean_inc(v_snapshotTasks_2580_);
lean_inc(v_infoState_2579_);
lean_inc(v_messages_2578_);
lean_inc(v_recordedDeps_2577_);
lean_inc(v_cache_2576_);
lean_inc(v_traceState_2571_);
lean_inc(v_auxDeclNGen_2575_);
lean_inc(v_ngen_2574_);
lean_inc(v_nextMacroScope_2573_);
lean_inc(v_env_2572_);
lean_dec(v___x_2570_);
v___x_2582_ = lean_box(0);
v_isShared_2583_ = v_isSharedCheck_2608_;
goto v_resetjp_2581_;
}
v_resetjp_2581_:
{
uint64_t v_tid_2584_; lean_object* v_traces_2585_; lean_object* v___x_2587_; uint8_t v_isShared_2588_; uint8_t v_isSharedCheck_2607_; 
v_tid_2584_ = lean_ctor_get_uint64(v_traceState_2571_, sizeof(void*)*1);
v_traces_2585_ = lean_ctor_get(v_traceState_2571_, 0);
v_isSharedCheck_2607_ = !lean_is_exclusive(v_traceState_2571_);
if (v_isSharedCheck_2607_ == 0)
{
v___x_2587_ = v_traceState_2571_;
v_isShared_2588_ = v_isSharedCheck_2607_;
goto v_resetjp_2586_;
}
else
{
lean_inc(v_traces_2585_);
lean_dec(v_traceState_2571_);
v___x_2587_ = lean_box(0);
v_isShared_2588_ = v_isSharedCheck_2607_;
goto v_resetjp_2586_;
}
v_resetjp_2586_:
{
lean_object* v___x_2589_; lean_object* v___x_2590_; double v___x_2591_; uint8_t v___x_2592_; lean_object* v___x_2593_; lean_object* v___x_2594_; lean_object* v___x_2595_; lean_object* v___x_2596_; lean_object* v___x_2597_; lean_object* v___x_2598_; lean_object* v___x_2600_; 
v___x_2589_ = lean_box(0);
v___x_2590_ = lean_box(0);
v___x_2591_ = lean_float_of_bits(0ULL);
v___x_2592_ = 0;
v___x_2593_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_mkEmptyRangeStx___closed__0));
v___x_2594_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_2594_, 0, v_cls_2560_);
lean_ctor_set(v___x_2594_, 1, v___x_2590_);
lean_ctor_set(v___x_2594_, 2, v___x_2593_);
lean_ctor_set_float(v___x_2594_, sizeof(void*)*3, v___x_2591_);
lean_ctor_set_float(v___x_2594_, sizeof(void*)*3 + 8, v___x_2591_);
lean_ctor_set_uint8(v___x_2594_, sizeof(void*)*3 + 16, v___x_2592_);
v___x_2595_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4___closed__0));
v___x_2596_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_2596_, 0, v___x_2594_);
lean_ctor_set(v___x_2596_, 1, v___y_2568_);
lean_ctor_set(v___x_2596_, 2, v___x_2595_);
lean_inc(v_ref_2567_);
v___x_2597_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2597_, 0, v_ref_2567_);
lean_ctor_set(v___x_2597_, 1, v___x_2596_);
v___x_2598_ = l_Lean_PersistentArray_push___redArg(v_traces_2585_, v___x_2597_);
if (v_isShared_2588_ == 0)
{
lean_ctor_set(v___x_2587_, 0, v___x_2598_);
v___x_2600_ = v___x_2587_;
goto v_reusejp_2599_;
}
else
{
lean_object* v_reuseFailAlloc_2606_; 
v_reuseFailAlloc_2606_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2606_, 0, v___x_2598_);
lean_ctor_set_uint64(v_reuseFailAlloc_2606_, sizeof(void*)*1, v_tid_2584_);
v___x_2600_ = v_reuseFailAlloc_2606_;
goto v_reusejp_2599_;
}
v_reusejp_2599_:
{
lean_object* v___x_2602_; 
if (v_isShared_2583_ == 0)
{
lean_ctor_set(v___x_2582_, 4, v___x_2600_);
v___x_2602_ = v___x_2582_;
goto v_reusejp_2601_;
}
else
{
lean_object* v_reuseFailAlloc_2605_; 
v_reuseFailAlloc_2605_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2605_, 0, v_env_2572_);
lean_ctor_set(v_reuseFailAlloc_2605_, 1, v_nextMacroScope_2573_);
lean_ctor_set(v_reuseFailAlloc_2605_, 2, v_ngen_2574_);
lean_ctor_set(v_reuseFailAlloc_2605_, 3, v_auxDeclNGen_2575_);
lean_ctor_set(v_reuseFailAlloc_2605_, 4, v___x_2600_);
lean_ctor_set(v_reuseFailAlloc_2605_, 5, v_cache_2576_);
lean_ctor_set(v_reuseFailAlloc_2605_, 6, v_recordedDeps_2577_);
lean_ctor_set(v_reuseFailAlloc_2605_, 7, v_messages_2578_);
lean_ctor_set(v_reuseFailAlloc_2605_, 8, v_infoState_2579_);
lean_ctor_set(v_reuseFailAlloc_2605_, 9, v_snapshotTasks_2580_);
v___x_2602_ = v_reuseFailAlloc_2605_;
goto v_reusejp_2601_;
}
v_reusejp_2601_:
{
lean_object* v___x_2603_; uint8_t v_tag_2604_; 
v___x_2603_ = lean_st_ref_put(v___y_2565_, v___x_2602_);
v_tag_2604_ = 0;
struct lean_results_1 _res = {v___x_2589_, v_tag_2604_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__3___boxed(lean_object* v_cls_2609_, lean_object* v_msg_2610_, lean_object* v___y_2611_, lean_object* v___y_2612_, lean_object* v___y_2613_, lean_object* v___y_2614_, lean_object* v___y_2615_){
_start:
{
lean_object* v_res_2616_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__3(v_cls_2609_, v_msg_2610_, v___y_2611_, v___y_2612_, v___y_2613_, v___y_2614_);
v_res_2616_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2616_, 0, _res.v0);
}
lean_dec(v___y_2614_);
lean_dec_ref(v___y_2613_);
lean_dec(v___y_2612_);
lean_dec_ref(v___y_2611_);
return v_res_2616_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__5___closed__1(void){
_start:
{
lean_object* v___x_2618_; lean_object* v___x_2619_; 
v___x_2618_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__5___closed__0));
v___x_2619_ = l_Lean_stringToMessageData(v___x_2618_);
return v___x_2619_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__5(lean_object* v___f_2620_, lean_object* v_term_2621_, lean_object* v___x_2622_, lean_object* v___x_2623_, lean_object* v___y_2624_, lean_object* v___y_2625_, lean_object* v___y_2626_, lean_object* v___y_2627_){
_start:
{
lean_object* v___y_2630_; lean_object* v___y_2639_; uint8_t v___y_2640_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_TermElabM_run___redArg(v_term_2621_, v___x_2622_, v___x_2623_, v___y_2624_, v___y_2625_, v___y_2626_, v___y_2627_);
v___y_2639_ = _res.v0;
v___y_2640_ = _res.v1;
}
if (v___y_2640_ == 0)
{
lean_object* v_fst_2641_; uint8_t v_tag_2642_; 
lean_dec(v___y_2627_);
lean_dec_ref(v___y_2626_);
lean_dec(v___y_2625_);
lean_dec_ref(v___y_2624_);
lean_dec_ref(v___f_2620_);
v_fst_2641_ = lean_ctor_get(v___y_2639_, 0);
lean_inc(v_fst_2641_);
lean_dec(v___y_2639_);
v_tag_2642_ = 0;
struct lean_results_1 _res = {v_fst_2641_, v_tag_2642_};
return _res;
}
else
{
uint8_t v___x_2643_; 
v___x_2643_ = l_Lean_Exception_isInterrupt(v___y_2639_);
if (v___x_2643_ == 0)
{
uint8_t v___x_2644_; 
lean_inc(v___y_2639_);
v___x_2644_ = l_Lean_Exception_isRuntime(v___y_2639_);
if (v___x_2644_ == 0)
{
uint8_t v___x_2645_; 
lean_inc(v___y_2639_);
v___x_2645_ = l_Lean_Exception_isMaxRecDepth(v___y_2639_);
if (v___x_2645_ == 0)
{
lean_object* v_toCold_2646_; lean_object* v_options_2647_; uint8_t v_hasTrace_2648_; 
v_toCold_2646_ = lean_ctor_get(v___y_2626_, 0);
v_options_2647_ = lean_ctor_get(v_toCold_2646_, 2);
v_hasTrace_2648_ = lean_ctor_get_uint8(v_options_2647_, sizeof(void*)*1);
if (v_hasTrace_2648_ == 0)
{
lean_dec(v___y_2639_);
goto v___jp_2636_;
}
else
{
lean_object* v_inheritedTraceOptions_2649_; lean_object* v___x_2650_; lean_object* v___x_2651_; uint8_t v___x_2652_; 
v_inheritedTraceOptions_2649_ = lean_ctor_get(v_toCold_2646_, 11);
v___x_2650_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__0_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2_));
v___x_2651_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__3);
v___x_2652_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2649_, v_options_2647_, v___x_2651_);
if (v___x_2652_ == 0)
{
lean_dec(v___y_2639_);
goto v___jp_2636_;
}
else
{
lean_object* v___x_2653_; lean_object* v___x_2654_; lean_object* v___x_2655_; lean_object* v___y_2656_; uint8_t v___y_2657_; 
v___x_2653_ = lean_obj_once(&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__5___closed__1, &l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__5___closed__1_once, _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__5___closed__1);
v___x_2654_ = l_Lean_Exception_toMessageData(v___y_2639_);
lean_dec(v___y_2639_);
v___x_2655_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2655_, 0, v___x_2653_);
lean_ctor_set(v___x_2655_, 1, v___x_2654_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__3(v___x_2650_, v___x_2655_, v___y_2624_, v___y_2625_, v___y_2626_, v___y_2627_);
v___y_2656_ = _res.v0;
v___y_2657_ = _res.v1;
}
if (v___y_2657_ == 0)
{
lean_object* v___x_2658_; 
v___x_2658_ = lean_apply_6(v___f_2620_, v___y_2656_, v___y_2624_, v___y_2625_, v___y_2626_, v___y_2627_, lean_box(0));
v___y_2630_ = v___x_2658_;
goto v___jp_2629_;
}
else
{
uint8_t v_tag_2659_; 
lean_dec(v___y_2627_);
lean_dec_ref(v___y_2626_);
lean_dec(v___y_2625_);
lean_dec_ref(v___y_2624_);
lean_dec_ref(v___f_2620_);
v_tag_2659_ = 1;
struct lean_results_1 _res = {v___y_2656_, v_tag_2659_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2660_; 
lean_dec(v___y_2627_);
lean_dec_ref(v___y_2626_);
lean_dec(v___y_2625_);
lean_dec_ref(v___y_2624_);
lean_dec_ref(v___f_2620_);
v_tag_2660_ = 1;
struct lean_results_1 _res = {v___y_2639_, v_tag_2660_};
return _res;
}
}
else
{
uint8_t v_tag_2661_; 
lean_dec(v___y_2627_);
lean_dec_ref(v___y_2626_);
lean_dec(v___y_2625_);
lean_dec_ref(v___y_2624_);
lean_dec_ref(v___f_2620_);
v_tag_2661_ = 1;
struct lean_results_1 _res = {v___y_2639_, v_tag_2661_};
return _res;
}
}
else
{
uint8_t v_tag_2662_; 
lean_dec(v___y_2627_);
lean_dec_ref(v___y_2626_);
lean_dec(v___y_2625_);
lean_dec_ref(v___y_2624_);
lean_dec_ref(v___f_2620_);
v_tag_2662_ = 1;
struct lean_results_1 _res = {v___y_2639_, v_tag_2662_};
return _res;
}
}
v___jp_2629_:
{
if (lean_ptr_tag(v___y_2630_) == 0)
{
lean_object* v_a_2631_; lean_object* v_a_2632_; uint8_t v_tag_2633_; 
v_a_2631_ = lean_ctor_get(v___y_2630_, 0);
lean_inc(v_a_2631_);
lean_dec_ref_known(v___y_2630_, 1);
v_a_2632_ = lean_ctor_get(v_a_2631_, 0);
lean_inc(v_a_2632_);
lean_dec(v_a_2631_);
v_tag_2633_ = 0;
struct lean_results_1 _res = {v_a_2632_, v_tag_2633_};
return _res;
}
else
{
lean_object* v_a_2634_; uint8_t v_tag_2635_; 
v_a_2634_ = lean_ctor_get(v___y_2630_, 0);
lean_inc(v_a_2634_);
lean_dec_ref_known(v___y_2630_, 1);
v_tag_2635_ = 1;
struct lean_results_1 _res = {v_a_2634_, v_tag_2635_};
return _res;
}
}
v___jp_2636_:
{
lean_object* v___x_2637_; lean_object* v___x_2638_; 
v___x_2637_ = lean_box(0);
v___x_2638_ = lean_apply_6(v___f_2620_, v___x_2637_, v___y_2624_, v___y_2625_, v___y_2626_, v___y_2627_, lean_box(0));
v___y_2630_ = v___x_2638_;
goto v___jp_2629_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__5___boxed(lean_object* v___f_2663_, lean_object* v_term_2664_, lean_object* v___x_2665_, lean_object* v___x_2666_, lean_object* v___y_2667_, lean_object* v___y_2668_, lean_object* v___y_2669_, lean_object* v___y_2670_, lean_object* v___y_2671_){
_start:
{
lean_object* v_res_2672_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__5(v___f_2663_, v_term_2664_, v___x_2665_, v___x_2666_, v___y_2667_, v___y_2668_, v___y_2669_, v___y_2670_);
v_res_2672_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2672_, 0, _res.v0);
}
return v_res_2672_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__0_spec__0_spec__2___redArg(lean_object* v_keys_2673_, lean_object* v_vals_2674_, lean_object* v_k_2675_, lean_object* v_miss_2676_, size_t v_i_2677_){
_start:
{
size_t v___x_2678_; uint8_t v___x_2679_; 
v___x_2678_ = lean_array_size(v_keys_2673_);
v___x_2679_ = lean_usize_dec_lt(v_i_2677_, v___x_2678_);
if (v___x_2679_ == 0)
{
lean_inc(v_miss_2676_);
return v_miss_2676_;
}
else
{
lean_object* v_key_2680_; uint8_t v___x_2681_; 
v_key_2680_ = lean_array_uget_borrowed(v_keys_2673_, v_i_2677_);
v___x_2681_ = l_Lean_instBEqMVarId_beq(v_k_2675_, v_key_2680_);
if (v___x_2681_ == 0)
{
size_t v___x_2682_; size_t v___x_2683_; 
v___x_2682_ = ((size_t)1ULL);
v___x_2683_ = lean_usize_add(v_i_2677_, v___x_2682_);
v_i_2677_ = v___x_2683_;
goto _start;
}
else
{
lean_object* v___x_2685_; lean_object* v___x_2686_; 
v___x_2685_ = lean_array_uget_borrowed(v_vals_2674_, v_i_2677_);
lean_inc(v___x_2685_);
v___x_2686_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2686_, 0, v___x_2685_);
return v___x_2686_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_keys_2687_, lean_object* v_vals_2688_, lean_object* v_k_2689_, lean_object* v_miss_2690_, lean_object* v_i_2691_){
_start:
{
size_t v_i_boxed_2692_; lean_object* v_res_2693_; 
v_i_boxed_2692_ = lean_unbox_usize(v_i_2691_);
lean_dec(v_i_2691_);
v_res_2693_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__0_spec__0_spec__2___redArg(v_keys_2687_, v_vals_2688_, v_k_2689_, v_miss_2690_, v_i_boxed_2692_);
lean_dec(v_miss_2690_);
lean_dec(v_k_2689_);
lean_dec_ref(v_vals_2688_);
lean_dec_ref(v_keys_2687_);
return v_res_2693_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__0_spec__0___redArg(lean_object* v_x_2694_, size_t v_x_2695_, lean_object* v_x_2696_){
_start:
{
if (lean_ptr_tag(v_x_2694_) == 0)
{
lean_object* v_es_2697_; lean_object* v___x_2698_; size_t v___x_2699_; size_t v___x_2700_; lean_object* v_j_2701_; lean_object* v___x_2702_; 
v_es_2697_ = lean_ctor_get(v_x_2694_, 0);
v___x_2698_ = lean_box(2);
v___x_2699_ = ((size_t)31ULL);
v___x_2700_ = lean_usize_land(v_x_2695_, v___x_2699_);
v_j_2701_ = lean_usize_to_nat(v___x_2700_);
v___x_2702_ = lean_array_get_borrowed(v___x_2698_, v_es_2697_, v_j_2701_);
lean_dec(v_j_2701_);
switch(lean_obj_tag(v___x_2702_))
{
case 0:
{
lean_object* v_key_2703_; lean_object* v_val_2704_; uint8_t v___x_2705_; 
v_key_2703_ = lean_ctor_get(v___x_2702_, 0);
v_val_2704_ = lean_ctor_get(v___x_2702_, 1);
v___x_2705_ = l_Lean_instBEqMVarId_beq(v_x_2696_, v_key_2703_);
if (v___x_2705_ == 0)
{
lean_object* v___x_2706_; 
v___x_2706_ = lean_box(0);
return v___x_2706_;
}
else
{
lean_object* v___x_2707_; 
lean_inc(v_val_2704_);
v___x_2707_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2707_, 0, v_val_2704_);
return v___x_2707_;
}
}
case 1:
{
lean_object* v_node_2708_; size_t v___x_2709_; size_t v___x_2710_; 
v_node_2708_ = lean_ctor_get(v___x_2702_, 0);
v___x_2709_ = ((size_t)5ULL);
v___x_2710_ = lean_usize_shift_right(v_x_2695_, v___x_2709_);
v_x_2694_ = v_node_2708_;
v_x_2695_ = v___x_2710_;
goto _start;
}
case 2:
{
lean_object* v___x_2712_; 
v___x_2712_ = lean_box(0);
return v___x_2712_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_2713_; lean_object* v_vs_2714_; lean_object* v___x_2715_; size_t v_i_2716_; lean_object* v___x_2717_; 
v_ks_2713_ = lean_ctor_get(v_x_2694_, 0);
v_vs_2714_ = lean_ctor_get(v_x_2694_, 1);
v___x_2715_ = lean_box(0);
v_i_2716_ = ((size_t)0ULL);
v___x_2717_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__0_spec__0_spec__2___redArg(v_ks_2713_, v_vs_2714_, v_x_2696_, v___x_2715_, v_i_2716_);
return v___x_2717_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__0_spec__0___redArg___boxed(lean_object* v_x_2718_, lean_object* v_x_2719_, lean_object* v_x_2720_){
_start:
{
size_t v_x_9846__boxed_2721_; lean_object* v_res_2722_; 
v_x_9846__boxed_2721_ = lean_unbox_usize(v_x_2719_);
lean_dec(v_x_2719_);
v_res_2722_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__0_spec__0___redArg(v_x_2718_, v_x_9846__boxed_2721_, v_x_2720_);
lean_dec(v_x_2720_);
lean_dec_ref(v_x_2718_);
return v_res_2722_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__0___redArg(lean_object* v_x_2723_, lean_object* v_x_2724_){
_start:
{
uint64_t v___x_2725_; size_t v___x_2726_; lean_object* v___x_2727_; 
v___x_2725_ = l_Lean_instHashableMVarId_hash(v_x_2724_);
v___x_2726_ = lean_uint64_to_usize(v___x_2725_);
v___x_2727_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__0_spec__0___redArg(v_x_2723_, v___x_2726_, v_x_2724_);
return v___x_2727_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__0___redArg___boxed(lean_object* v_x_2728_, lean_object* v_x_2729_){
_start:
{
lean_object* v_res_2730_; 
v_res_2730_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__0___redArg(v_x_2728_, v_x_2729_);
lean_dec(v_x_2729_);
lean_dec_ref(v_x_2728_);
return v_res_2730_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___closed__7(void){
_start:
{
lean_object* v___x_2753_; lean_object* v___x_2754_; lean_object* v___x_2755_; lean_object* v___x_2756_; 
v___x_2753_ = l_Lean_Elab_Term_LocalNameIndex_empty;
v___x_2754_ = lean_box(1);
v___x_2755_ = lean_box(0);
v___x_2756_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_2756_, 0, v___x_2755_);
lean_ctor_set(v___x_2756_, 1, v___x_2754_);
lean_ctor_set(v___x_2756_, 2, v___x_2755_);
lean_ctor_set(v___x_2756_, 3, v___x_2755_);
lean_ctor_set(v___x_2756_, 4, v___x_2755_);
lean_ctor_set(v___x_2756_, 5, v___x_2754_);
lean_ctor_set(v___x_2756_, 6, v___x_2755_);
lean_ctor_set(v___x_2756_, 7, v___x_2754_);
lean_ctor_set(v___x_2756_, 8, v___x_2753_);
return v___x_2756_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal(lean_object* v_c_2757_, lean_object* v_a_2758_, lean_object* v_a_2759_){
_start:
{
lean_object* v_mctx_2761_; lean_object* v_env_2762_; lean_object* v_opts_2763_; lean_object* v_namingCtx_2764_; lean_object* v_goal_2765_; lean_object* v_decls_2766_; lean_object* v___x_2767_; 
v_mctx_2761_ = lean_ctor_get(v_c_2757_, 3);
lean_inc_ref(v_mctx_2761_);
v_env_2762_ = lean_ctor_get(v_c_2757_, 2);
lean_inc_ref(v_env_2762_);
v_opts_2763_ = lean_ctor_get(v_c_2757_, 4);
lean_inc_ref(v_opts_2763_);
v_namingCtx_2764_ = lean_ctor_get(v_c_2757_, 5);
lean_inc_ref(v_namingCtx_2764_);
v_goal_2765_ = lean_ctor_get(v_c_2757_, 6);
lean_inc(v_goal_2765_);
lean_dec_ref(v_c_2757_);
v_decls_2766_ = lean_ctor_get(v_mctx_2761_, 5);
v___x_2767_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__0___redArg(v_decls_2766_, v_goal_2765_);
if (lean_obj_tag(v___x_2767_) == 1)
{
lean_object* v_val_2768_; lean_object* v_lctx_2769_; lean_object* v___f_2770_; lean_object* v___f_2771_; lean_object* v___x_2772_; lean_object* v___x_2773_; lean_object* v___x_2774_; lean_object* v___x_2775_; lean_object* v___f_2776_; lean_object* v___x_2777_; uint8_t v___x_2778_; lean_object* v___x_2779_; lean_object* v_term_2780_; lean_object* v___x_2781_; lean_object* v___x_2782_; lean_object* v___f_2783_; 
v_val_2768_ = lean_ctor_get(v___x_2767_, 0);
lean_inc(v_val_2768_);
lean_dec_ref_known(v___x_2767_, 1);
v_lctx_2769_ = lean_ctor_get(v_val_2768_, 1);
lean_inc_ref(v_lctx_2769_);
lean_dec(v_val_2768_);
v___f_2770_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___closed__0));
v___f_2771_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___closed__1));
v___x_2772_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___closed__3));
v___x_2773_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___closed__4));
v___x_2774_ = lean_box(0);
lean_inc(v_goal_2765_);
v___x_2775_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2775_, 0, v_goal_2765_);
lean_ctor_set(v___x_2775_, 1, v___x_2774_);
v___f_2776_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__3___boxed), 11, 4);
lean_closure_set(v___f_2776_, 0, v___x_2775_);
lean_closure_set(v___f_2776_, 1, v___f_2770_);
lean_closure_set(v___f_2776_, 2, v___x_2773_);
lean_closure_set(v___f_2776_, 3, v___x_2772_);
v___x_2777_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__2___boxed), 10, 3);
lean_closure_set(v___x_2777_, 0, lean_box(0));
lean_closure_set(v___x_2777_, 1, v_goal_2765_);
lean_closure_set(v___x_2777_, 2, v___f_2776_);
v___x_2778_ = 1;
v___x_2779_ = lean_box(v___x_2778_);
v_term_2780_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__4___boxed), 9, 2);
lean_closure_set(v_term_2780_, 0, v___x_2777_);
lean_closure_set(v_term_2780_, 1, v___x_2779_);
v___x_2781_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___closed__6));
v___x_2782_ = lean_obj_once(&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___closed__7, &l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___closed__7_once, _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___closed__7);
v___f_2783_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__5___boxed), 9, 4);
lean_closure_set(v___f_2783_, 0, v___f_2771_);
lean_closure_set(v___f_2783_, 1, v_term_2780_);
lean_closure_set(v___f_2783_, 2, v___x_2781_);
lean_closure_set(v___f_2783_, 3, v___x_2782_);
return l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg(v_env_2762_, v_mctx_2761_, v_lctx_2769_, v_opts_2763_, v_namingCtx_2764_, v___f_2783_, v_a_2758_, v_a_2759_);
}
else
{
lean_object* v___x_2786_; uint8_t v_tag_2787_; 
lean_dec(v___x_2767_);
lean_dec(v_goal_2765_);
lean_dec_ref(v_namingCtx_2764_);
lean_dec_ref(v_opts_2763_);
lean_dec_ref(v_env_2762_);
lean_dec_ref(v_mctx_2761_);
v___x_2786_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__0___closed__0));
v_tag_2787_ = 0;
struct lean_results_1 _res = {v___x_2786_, v_tag_2787_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___boxed(lean_object* v_c_2788_, lean_object* v_a_2789_, lean_object* v_a_2790_, lean_object* v_a_2791_){
_start:
{
lean_object* v_res_2792_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal(v_c_2788_, v_a_2789_, v_a_2790_);
v_res_2792_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2792_, 0, _res.v0);
}
lean_dec(v_a_2790_);
lean_dec_ref(v_a_2789_);
return v_res_2792_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__0(lean_object* v_00_u03b2_2793_, lean_object* v_x_2794_, lean_object* v_x_2795_){
_start:
{
lean_object* v___x_2796_; 
v___x_2796_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__0___redArg(v_x_2794_, v_x_2795_);
return v___x_2796_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__0___boxed(lean_object* v_00_u03b2_2797_, lean_object* v_x_2798_, lean_object* v_x_2799_){
_start:
{
lean_object* v_res_2800_; 
v_res_2800_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__0(v_00_u03b2_2797_, v_x_2798_, v_x_2799_);
lean_dec(v_x_2799_);
lean_dec_ref(v_x_2798_);
return v_res_2800_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__1(lean_object* v_cls_2801_, lean_object* v_msg_2802_, lean_object* v___y_2803_, lean_object* v___y_2804_, lean_object* v___y_2805_, lean_object* v___y_2806_, lean_object* v___y_2807_, lean_object* v___y_2808_, lean_object* v___y_2809_, lean_object* v___y_2810_){
_start:
{
return l_Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__1___redArg(v_cls_2801_, v_msg_2802_, v___y_2807_, v___y_2808_, v___y_2809_, v___y_2810_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__1___boxed(lean_object* v_cls_2814_, lean_object* v_msg_2815_, lean_object* v___y_2816_, lean_object* v___y_2817_, lean_object* v___y_2818_, lean_object* v___y_2819_, lean_object* v___y_2820_, lean_object* v___y_2821_, lean_object* v___y_2822_, lean_object* v___y_2823_, lean_object* v___y_2824_){
_start:
{
lean_object* v_res_2825_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__1(v_cls_2814_, v_msg_2815_, v___y_2816_, v___y_2817_, v___y_2818_, v___y_2819_, v___y_2820_, v___y_2821_, v___y_2822_, v___y_2823_);
v_res_2825_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2825_, 0, _res.v0);
}
lean_dec(v___y_2823_);
lean_dec_ref(v___y_2822_);
lean_dec(v___y_2821_);
lean_dec_ref(v___y_2820_);
lean_dec(v___y_2819_);
lean_dec_ref(v___y_2818_);
lean_dec(v___y_2817_);
lean_dec_ref(v___y_2816_);
return v_res_2825_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__0_spec__0(lean_object* v_00_u03b2_2826_, lean_object* v_x_2827_, size_t v_x_2828_, lean_object* v_x_2829_){
_start:
{
lean_object* v___x_2830_; 
v___x_2830_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__0_spec__0___redArg(v_x_2827_, v_x_2828_, v_x_2829_);
return v___x_2830_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2831_, lean_object* v_x_2832_, lean_object* v_x_2833_, lean_object* v_x_2834_){
_start:
{
size_t v_x_10115__boxed_2835_; lean_object* v_res_2836_; 
v_x_10115__boxed_2835_ = lean_unbox_usize(v_x_2833_);
lean_dec(v_x_2833_);
v_res_2836_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__0_spec__0(v_00_u03b2_2831_, v_x_2832_, v_x_10115__boxed_2835_, v_x_2834_);
lean_dec(v_x_2834_);
lean_dec_ref(v_x_2832_);
return v_res_2836_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_2837_, lean_object* v_keys_2838_, lean_object* v_vals_2839_, lean_object* v_heq_2840_, lean_object* v_k_2841_, lean_object* v_miss_2842_, size_t v_i_2843_){
_start:
{
lean_object* v___x_2844_; 
v___x_2844_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__0_spec__0_spec__2___redArg(v_keys_2838_, v_vals_2839_, v_k_2841_, v_miss_2842_, v_i_2843_);
return v___x_2844_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_2845_, lean_object* v_keys_2846_, lean_object* v_vals_2847_, lean_object* v_heq_2848_, lean_object* v_k_2849_, lean_object* v_miss_2850_, lean_object* v_i_2851_){
_start:
{
size_t v_i_boxed_2852_; lean_object* v_res_2853_; 
v_i_boxed_2852_ = lean_unbox_usize(v_i_2851_);
lean_dec(v_i_2851_);
v_res_2853_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__0_spec__0_spec__2(v_00_u03b2_2845_, v_keys_2846_, v_vals_2847_, v_heq_2848_, v_k_2849_, v_miss_2850_, v_i_boxed_2852_);
lean_dec(v_miss_2850_);
lean_dec(v_k_2849_);
lean_dec_ref(v_vals_2847_);
lean_dec_ref(v_keys_2846_);
return v_res_2853_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions___lam__0(uint8_t v___x_2856_, lean_object* v___x_2857_, lean_object* v_ref_2858_, lean_object* v_a_2859_, lean_object* v___x_2860_, lean_object* v___x_2861_, lean_object* v___y_2862_, lean_object* v___y_2863_){
_start:
{
if (v___x_2856_ == 0)
{
lean_object* v___x_2865_; lean_object* v___x_2866_; lean_object* v___x_2867_; uint8_t v___x_2868_; lean_object* v___x_2869_; 
v___x_2865_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2865_, 0, v___x_2857_);
v___x_2866_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions___lam__0___closed__0));
v___x_2867_ = lean_box(0);
v___x_2868_ = 4;
v___x_2869_ = l_Lean_MessageData_nil;
return l_Lean_Meta_Tactic_TryThis_addSuggestions___redArg(v_ref_2858_, v_a_2859_, v___x_2865_, v___x_2866_, v___x_2867_, v___x_2868_, v___x_2869_, v___y_2862_, v___y_2863_);
}
else
{
lean_object* v___x_2872_; lean_object* v___x_2873_; lean_object* v___x_2874_; lean_object* v___x_2875_; uint8_t v___x_2876_; lean_object* v___x_2877_; 
v___x_2872_ = lean_array_get(v___x_2860_, v_a_2859_, v___x_2861_);
lean_dec_ref(v_a_2859_);
v___x_2873_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2873_, 0, v___x_2857_);
v___x_2874_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions___lam__0___closed__1));
v___x_2875_ = lean_box(0);
v___x_2876_ = 4;
v___x_2877_ = l_Lean_MessageData_nil;
return l_Lean_Meta_Tactic_TryThis_addSuggestion(v_ref_2858_, v___x_2872_, v___x_2873_, v___x_2874_, v___x_2875_, v___x_2876_, v___x_2877_, v___y_2862_, v___y_2863_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions___lam__0___boxed(lean_object* v___x_2880_, lean_object* v___x_2881_, lean_object* v_ref_2882_, lean_object* v_a_2883_, lean_object* v___x_2884_, lean_object* v___x_2885_, lean_object* v___y_2886_, lean_object* v___y_2887_, lean_object* v___y_2888_){
_start:
{
uint8_t v___x_2917__boxed_2889_; lean_object* v_res_2890_; 
v___x_2917__boxed_2889_ = lean_unbox(v___x_2880_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions___lam__0(v___x_2917__boxed_2889_, v___x_2881_, v_ref_2882_, v_a_2883_, v___x_2884_, v___x_2885_, v___y_2886_, v___y_2887_);
v_res_2890_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2890_, 0, _res.v0);
}
lean_dec(v___y_2887_);
lean_dec_ref(v___y_2886_);
lean_dec(v___x_2885_);
lean_dec_ref(v___x_2884_);
return v_res_2890_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logInfoAt___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__0_spec__0___lam__0(uint8_t v_suppressElabErrors_2891_, lean_object* v_x_2892_){
_start:
{
if (lean_obj_tag(v_x_2892_) == 1)
{
lean_object* v_pre_2893_; 
v_pre_2893_ = lean_ctor_get(v_x_2892_, 0);
if (lean_obj_tag(v_pre_2893_) == 0)
{
lean_object* v_str_2894_; lean_object* v___x_2895_; uint8_t v___x_2896_; 
v_str_2894_ = lean_ctor_get(v_x_2892_, 1);
v___x_2895_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__1));
v___x_2896_ = lean_string_dec_eq(v_str_2894_, v___x_2895_);
if (v___x_2896_ == 0)
{
return v___x_2896_;
}
else
{
return v_suppressElabErrors_2891_;
}
}
else
{
uint8_t v___x_2897_; 
v___x_2897_ = 0;
return v___x_2897_;
}
}
else
{
uint8_t v___x_2898_; 
v___x_2898_ = 0;
return v___x_2898_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logInfoAt___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__0_spec__0___lam__0___boxed(lean_object* v_suppressElabErrors_2899_, lean_object* v_x_2900_){
_start:
{
uint8_t v_suppressElabErrors_boxed_2901_; uint8_t v_res_2902_; lean_object* v_r_2903_; 
v_suppressElabErrors_boxed_2901_ = lean_unbox(v_suppressElabErrors_2899_);
v_res_2902_ = l_Lean_logAt___at___00Lean_logInfoAt___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__0_spec__0___lam__0(v_suppressElabErrors_boxed_2901_, v_x_2900_);
lean_dec(v_x_2900_);
v_r_2903_ = lean_box(v_res_2902_);
return v_r_2903_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logInfoAt___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__0_spec__0(lean_object* v_ref_2904_, lean_object* v_msgData_2905_, uint8_t v_severity_2906_, uint8_t v_isSilent_2907_, lean_object* v___y_2908_, lean_object* v___y_2909_){
_start:
{
lean_object* v___y_2912_; uint8_t v___y_2913_; uint8_t v___y_2914_; lean_object* v___y_2915_; lean_object* v___y_2916_; lean_object* v___y_2917_; lean_object* v___y_2918_; lean_object* v___y_2919_; uint8_t v___y_2957_; uint8_t v___y_2958_; lean_object* v___y_2959_; lean_object* v___y_2960_; uint8_t v___y_2977_; uint8_t v___y_2978_; lean_object* v___y_2979_; lean_object* v___y_2980_; uint8_t v___y_2984_; uint8_t v___y_2985_; uint8_t v___x_2993_; uint8_t v___y_2995_; uint8_t v___x_3005_; 
v___x_2993_ = 2;
v___x_3005_ = l_Lean_instBEqMessageSeverity_beq(v_severity_2906_, v___x_2993_);
if (v___x_3005_ == 0)
{
v___y_2995_ = v___x_3005_;
goto v___jp_2994_;
}
else
{
uint8_t v___x_3006_; 
lean_inc_ref(v_msgData_2905_);
v___x_3006_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_2905_);
if (v___x_3006_ == 0)
{
v___y_2995_ = v___x_3006_;
goto v___jp_2994_;
}
else
{
lean_object* v___x_3007_; uint8_t v_tag_3008_; 
lean_dec_ref(v_msgData_2905_);
v___x_3007_ = lean_box(0);
v_tag_3008_ = 0;
struct lean_results_1 _res = {v___x_3007_, v_tag_3008_};
return _res;
}
}
v___jp_2911_:
{
lean_object* v___y_2920_; uint8_t v___y_2921_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getScope___redArg(v___y_2919_);
v___y_2920_ = _res.v0;
v___y_2921_ = _res.v1;
}
if (v___y_2921_ == 0)
{
lean_object* v_currNamespace_2922_; lean_object* v___y_2923_; uint8_t v___y_2924_; 
v_currNamespace_2922_ = lean_ctor_get(v___y_2920_, 2);
lean_inc(v_currNamespace_2922_);
lean_dec(v___y_2920_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getScope___redArg(v___y_2919_);
v___y_2923_ = _res.v0;
v___y_2924_ = _res.v1;
}
if (v___y_2924_ == 0)
{
lean_object* v_openDecls_2925_; lean_object* v___x_2926_; lean_object* v___x_2927_; lean_object* v___x_2928_; lean_object* v___x_2929_; lean_object* v_env_2930_; lean_object* v_messages_2931_; lean_object* v_scopes_2932_; lean_object* v_usedQuotCtxts_2933_; lean_object* v_nextMacroScope_2934_; lean_object* v_maxRecDepth_2935_; lean_object* v_ngen_2936_; lean_object* v_auxDeclNGen_2937_; lean_object* v_infoState_2938_; lean_object* v_traceState_2939_; lean_object* v_snapshotTasks_2940_; lean_object* v_prevLinterStates_2941_; lean_object* v_codeQualityEntryTasks_2942_; lean_object* v___x_2944_; uint8_t v_isShared_2945_; uint8_t v_isSharedCheck_2953_; 
v_openDecls_2925_ = lean_ctor_get(v___y_2923_, 3);
lean_inc(v_openDecls_2925_);
lean_dec(v___y_2923_);
v___x_2926_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2926_, 0, v_currNamespace_2922_);
lean_ctor_set(v___x_2926_, 1, v_openDecls_2925_);
v___x_2927_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2927_, 0, v___x_2926_);
lean_ctor_set(v___x_2927_, 1, v___y_2915_);
lean_inc_ref(v___y_2912_);
lean_inc_ref(v___y_2917_);
v___x_2928_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_2928_, 0, v___y_2917_);
lean_ctor_set(v___x_2928_, 1, v___y_2916_);
lean_ctor_set(v___x_2928_, 2, v___y_2918_);
lean_ctor_set(v___x_2928_, 3, v___y_2912_);
lean_ctor_set(v___x_2928_, 4, v___x_2927_);
lean_ctor_set_uint8(v___x_2928_, sizeof(void*)*5, v___y_2914_);
lean_ctor_set_uint8(v___x_2928_, sizeof(void*)*5 + 1, v___y_2913_);
lean_ctor_set_uint8(v___x_2928_, sizeof(void*)*5 + 2, v_isSilent_2907_);
v___x_2929_ = lean_st_ref_take(v___y_2919_);
v_env_2930_ = lean_ctor_get(v___x_2929_, 0);
v_messages_2931_ = lean_ctor_get(v___x_2929_, 1);
v_scopes_2932_ = lean_ctor_get(v___x_2929_, 2);
v_usedQuotCtxts_2933_ = lean_ctor_get(v___x_2929_, 3);
v_nextMacroScope_2934_ = lean_ctor_get(v___x_2929_, 4);
v_maxRecDepth_2935_ = lean_ctor_get(v___x_2929_, 5);
v_ngen_2936_ = lean_ctor_get(v___x_2929_, 6);
v_auxDeclNGen_2937_ = lean_ctor_get(v___x_2929_, 7);
v_infoState_2938_ = lean_ctor_get(v___x_2929_, 8);
v_traceState_2939_ = lean_ctor_get(v___x_2929_, 9);
v_snapshotTasks_2940_ = lean_ctor_get(v___x_2929_, 10);
v_prevLinterStates_2941_ = lean_ctor_get(v___x_2929_, 11);
v_codeQualityEntryTasks_2942_ = lean_ctor_get(v___x_2929_, 12);
v_isSharedCheck_2953_ = !lean_is_exclusive(v___x_2929_);
if (v_isSharedCheck_2953_ == 0)
{
v___x_2944_ = v___x_2929_;
v_isShared_2945_ = v_isSharedCheck_2953_;
goto v_resetjp_2943_;
}
else
{
lean_inc(v_codeQualityEntryTasks_2942_);
lean_inc(v_prevLinterStates_2941_);
lean_inc(v_snapshotTasks_2940_);
lean_inc(v_traceState_2939_);
lean_inc(v_infoState_2938_);
lean_inc(v_auxDeclNGen_2937_);
lean_inc(v_ngen_2936_);
lean_inc(v_maxRecDepth_2935_);
lean_inc(v_nextMacroScope_2934_);
lean_inc(v_usedQuotCtxts_2933_);
lean_inc(v_scopes_2932_);
lean_inc(v_messages_2931_);
lean_inc(v_env_2930_);
lean_dec(v___x_2929_);
v___x_2944_ = lean_box(0);
v_isShared_2945_ = v_isSharedCheck_2953_;
goto v_resetjp_2943_;
}
v_resetjp_2943_:
{
lean_object* v___x_2946_; lean_object* v___x_2947_; lean_object* v___x_2949_; 
v___x_2946_ = lean_box(0);
v___x_2947_ = l_Lean_MessageLog_add(v___x_2928_, v_messages_2931_);
if (v_isShared_2945_ == 0)
{
lean_ctor_set(v___x_2944_, 1, v___x_2947_);
v___x_2949_ = v___x_2944_;
goto v_reusejp_2948_;
}
else
{
lean_object* v_reuseFailAlloc_2952_; 
v_reuseFailAlloc_2952_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_2952_, 0, v_env_2930_);
lean_ctor_set(v_reuseFailAlloc_2952_, 1, v___x_2947_);
lean_ctor_set(v_reuseFailAlloc_2952_, 2, v_scopes_2932_);
lean_ctor_set(v_reuseFailAlloc_2952_, 3, v_usedQuotCtxts_2933_);
lean_ctor_set(v_reuseFailAlloc_2952_, 4, v_nextMacroScope_2934_);
lean_ctor_set(v_reuseFailAlloc_2952_, 5, v_maxRecDepth_2935_);
lean_ctor_set(v_reuseFailAlloc_2952_, 6, v_ngen_2936_);
lean_ctor_set(v_reuseFailAlloc_2952_, 7, v_auxDeclNGen_2937_);
lean_ctor_set(v_reuseFailAlloc_2952_, 8, v_infoState_2938_);
lean_ctor_set(v_reuseFailAlloc_2952_, 9, v_traceState_2939_);
lean_ctor_set(v_reuseFailAlloc_2952_, 10, v_snapshotTasks_2940_);
lean_ctor_set(v_reuseFailAlloc_2952_, 11, v_prevLinterStates_2941_);
lean_ctor_set(v_reuseFailAlloc_2952_, 12, v_codeQualityEntryTasks_2942_);
v___x_2949_ = v_reuseFailAlloc_2952_;
goto v_reusejp_2948_;
}
v_reusejp_2948_:
{
lean_object* v___x_2950_; uint8_t v_tag_2951_; 
v___x_2950_ = lean_st_ref_put(v___y_2919_, v___x_2949_);
v_tag_2951_ = 0;
struct lean_results_1 _res = {v___x_2946_, v_tag_2951_};
return _res;
}
}
}
else
{
uint8_t v_tag_2954_; 
lean_dec(v_currNamespace_2922_);
lean_dec(v___y_2918_);
lean_dec_ref(v___y_2916_);
lean_dec_ref(v___y_2915_);
v_tag_2954_ = 1;
struct lean_results_1 _res = {v___y_2923_, v_tag_2954_};
return _res;
}
}
else
{
uint8_t v_tag_2955_; 
lean_dec(v___y_2918_);
lean_dec_ref(v___y_2916_);
lean_dec_ref(v___y_2915_);
v_tag_2955_ = 1;
struct lean_results_1 _res = {v___y_2920_, v_tag_2955_};
return _res;
}
}
v___jp_2956_:
{
lean_object* v_fileName_2961_; lean_object* v_fileMap_2962_; uint8_t v_suppressElabErrors_2963_; lean_object* v___x_2964_; lean_object* v___f_2965_; lean_object* v___x_2966_; lean_object* v___y_2967_; uint8_t v___y_2968_; lean_object* v___x_2969_; lean_object* v___x_2970_; lean_object* v___x_2971_; lean_object* v___x_2972_; 
v_fileName_2961_ = lean_ctor_get(v___y_2908_, 0);
v_fileMap_2962_ = lean_ctor_get(v___y_2908_, 1);
v_suppressElabErrors_2963_ = lean_ctor_get_uint8(v___y_2908_, sizeof(void*)*10);
v___x_2964_ = lean_box(v_suppressElabErrors_2963_);
v___f_2965_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_logInfoAt___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__0_spec__0___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2965_, 0, v___x_2964_);
v___x_2966_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_2905_);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4_spec__6___redArg(v___x_2966_, v___y_2909_);
v___y_2967_ = _res.v0;
v___y_2968_ = _res.v1;
}
lean_inc_ref_n(v_fileMap_2962_, 2);
v___x_2969_ = l_Lean_FileMap_toPosition(v_fileMap_2962_, v___y_2959_);
lean_dec(v___y_2959_);
v___x_2970_ = l_Lean_FileMap_toPosition(v_fileMap_2962_, v___y_2960_);
lean_dec(v___y_2960_);
v___x_2971_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2971_, 0, v___x_2970_);
v___x_2972_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_mkEmptyRangeStx___closed__0));
if (v_suppressElabErrors_2963_ == 0)
{
lean_dec_ref(v___f_2965_);
v___y_2912_ = v___x_2972_;
v___y_2913_ = v___y_2957_;
v___y_2914_ = v___y_2958_;
v___y_2915_ = v___y_2967_;
v___y_2916_ = v___x_2969_;
v___y_2917_ = v_fileName_2961_;
v___y_2918_ = v___x_2971_;
v___y_2919_ = v___y_2909_;
goto v___jp_2911_;
}
else
{
uint8_t v___x_2973_; 
lean_inc(v___y_2967_);
v___x_2973_ = l_Lean_MessageData_hasTag(v___f_2965_, v___y_2967_);
if (v___x_2973_ == 0)
{
lean_object* v___x_2974_; uint8_t v_tag_2975_; 
lean_dec_ref_known(v___x_2971_, 1);
lean_dec_ref(v___x_2969_);
lean_dec(v___y_2967_);
v___x_2974_ = lean_box(0);
v_tag_2975_ = 0;
struct lean_results_1 _res = {v___x_2974_, v_tag_2975_};
return _res;
}
else
{
v___y_2912_ = v___x_2972_;
v___y_2913_ = v___y_2957_;
v___y_2914_ = v___y_2958_;
v___y_2915_ = v___y_2967_;
v___y_2916_ = v___x_2969_;
v___y_2917_ = v_fileName_2961_;
v___y_2918_ = v___x_2971_;
v___y_2919_ = v___y_2909_;
goto v___jp_2911_;
}
}
}
v___jp_2976_:
{
lean_object* v___x_2981_; 
v___x_2981_ = l_Lean_Syntax_getTailPos_x3f(v___y_2979_, v___y_2978_);
lean_dec(v___y_2979_);
if (!lean_is_scalar(v___x_2981_))
{
lean_object* v_val_2982_; 
v_val_2982_ = lean_ctor_get(v___x_2981_, 0);
lean_inc(v_val_2982_);
lean_dec_ref_known(v___x_2981_, 1);
v___y_2957_ = v___y_2977_;
v___y_2958_ = v___y_2978_;
v___y_2959_ = v___y_2980_;
v___y_2960_ = v_val_2982_;
goto v___jp_2956_;
}
else
{
lean_inc(v___y_2980_);
v___y_2957_ = v___y_2977_;
v___y_2958_ = v___y_2978_;
v___y_2959_ = v___y_2980_;
v___y_2960_ = v___y_2980_;
goto v___jp_2956_;
}
}
v___jp_2983_:
{
lean_object* v___y_2986_; uint8_t v___y_2987_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_2908_);
v___y_2986_ = _res.v0;
v___y_2987_ = _res.v1;
}
if (v___y_2987_ == 0)
{
lean_object* v_ref_2988_; lean_object* v___x_2989_; 
v_ref_2988_ = l_Lean_replaceRef(v_ref_2904_, v___y_2986_);
lean_dec(v___y_2986_);
v___x_2989_ = l_Lean_Syntax_getPos_x3f(v_ref_2988_, v___y_2984_);
if (!lean_is_scalar(v___x_2989_))
{
lean_object* v_val_2991_; 
v_val_2991_ = lean_ctor_get(v___x_2989_, 0);
lean_inc(v_val_2991_);
lean_dec_ref_known(v___x_2989_, 1);
v___y_2977_ = v___y_2985_;
v___y_2978_ = v___y_2984_;
v___y_2979_ = v_ref_2988_;
v___y_2980_ = v_val_2991_;
goto v___jp_2976_;
}
else
{
lean_object* v___x_2990_; 
v___x_2990_ = lean_unsigned_to_nat(0u);
v___y_2977_ = v___y_2985_;
v___y_2978_ = v___y_2984_;
v___y_2979_ = v_ref_2988_;
v___y_2980_ = v___x_2990_;
goto v___jp_2976_;
}
}
else
{
uint8_t v_tag_2992_; 
lean_dec_ref(v_msgData_2905_);
v_tag_2992_ = 1;
struct lean_results_1 _res = {v___y_2986_, v_tag_2992_};
return _res;
}
}
v___jp_2994_:
{
lean_object* v___x_2996_; lean_object* v___x_2997_; lean_object* v_scopes_2998_; lean_object* v___x_2999_; lean_object* v_opts_3000_; uint8_t v___x_3001_; uint8_t v___x_3002_; 
v___x_2996_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_2997_ = lean_st_ref_get(v___y_2909_);
v_scopes_2998_ = lean_ctor_get(v___x_2997_, 2);
lean_inc(v_scopes_2998_);
lean_dec(v___x_2997_);
v___x_2999_ = l_List_head_x21___redArg(v___x_2996_, v_scopes_2998_);
lean_dec(v_scopes_2998_);
v_opts_3000_ = lean_ctor_get(v___x_2999_, 1);
lean_inc_ref(v_opts_3000_);
lean_dec(v___x_2999_);
v___x_3001_ = 1;
v___x_3002_ = l_Lean_instBEqMessageSeverity_beq(v_severity_2906_, v___x_3001_);
if (v___x_3002_ == 0)
{
lean_dec_ref(v_opts_3000_);
v___y_2984_ = v___y_2995_;
v___y_2985_ = v_severity_2906_;
goto v___jp_2983_;
}
else
{
lean_object* v___x_3003_; uint8_t v___x_3004_; 
v___x_3003_ = l_Lean_warningAsError;
v___x_3004_ = l_Lean_Option_get___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__0(v_opts_3000_, v___x_3003_);
lean_dec_ref(v_opts_3000_);
if (v___x_3004_ == 0)
{
v___y_2984_ = v___y_2995_;
v___y_2985_ = v_severity_2906_;
goto v___jp_2983_;
}
else
{
v___y_2984_ = v___y_2995_;
v___y_2985_ = v___x_2993_;
goto v___jp_2983_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logInfoAt___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__0_spec__0___boxed(lean_object* v_ref_3009_, lean_object* v_msgData_3010_, lean_object* v_severity_3011_, lean_object* v_isSilent_3012_, lean_object* v___y_3013_, lean_object* v___y_3014_, lean_object* v___y_3015_){
_start:
{
uint8_t v_severity_boxed_3016_; uint8_t v_isSilent_boxed_3017_; lean_object* v_res_3018_; 
v_severity_boxed_3016_ = lean_unbox(v_severity_3011_);
v_isSilent_boxed_3017_ = lean_unbox(v_isSilent_3012_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_logInfoAt___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__0_spec__0(v_ref_3009_, v_msgData_3010_, v_severity_boxed_3016_, v_isSilent_boxed_3017_, v___y_3013_, v___y_3014_);
v_res_3018_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3018_, 0, _res.v0);
}
lean_dec(v___y_3014_);
lean_dec_ref(v___y_3013_);
lean_dec(v_ref_3009_);
return v_res_3018_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logInfoAt___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__0(lean_object* v_ref_3019_, lean_object* v_msgData_3020_, lean_object* v___y_3021_, lean_object* v___y_3022_){
_start:
{
uint8_t v___x_3024_; uint8_t v___x_3025_; 
v___x_3024_ = 0;
v___x_3025_ = 0;
return l_Lean_logAt___at___00Lean_logInfoAt___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__0_spec__0(v_ref_3019_, v_msgData_3020_, v___x_3024_, v___x_3025_, v___y_3021_, v___y_3022_);
}
}
LEAN_EXPORT lean_object* l_Lean_logInfoAt___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__0___boxed(lean_object* v_ref_3028_, lean_object* v_msgData_3029_, lean_object* v___y_3030_, lean_object* v___y_3031_, lean_object* v___y_3032_){
_start:
{
lean_object* v_res_3033_; 
{
struct lean_results_1 _res = l_Lean_logInfoAt___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__0(v_ref_3028_, v_msgData_3029_, v___y_3030_, v___y_3031_);
v_res_3033_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3033_, 0, _res.v0);
}
lean_dec(v___y_3031_);
lean_dec_ref(v___y_3030_);
lean_dec(v_ref_3028_);
return v_res_3033_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__1___lam__0(lean_object* v___x_3035_, lean_object* v_x_3036_){
_start:
{
lean_object* v___x_3037_; lean_object* v___x_3038_; 
v___x_3037_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__1___lam__0___closed__0));
v___x_3038_ = lean_string_append(v___x_3037_, v___x_3035_);
return v___x_3038_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__1___lam__0___boxed(lean_object* v___x_3039_, lean_object* v_x_3040_){
_start:
{
lean_object* v_res_3041_; 
v_res_3041_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__1___lam__0(v___x_3039_, v_x_3040_);
lean_dec_ref(v_x_3040_);
lean_dec_ref(v___x_3039_);
return v_res_3041_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__1___closed__1(void){
_start:
{
lean_object* v___x_3043_; lean_object* v___x_3044_; 
v___x_3043_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__1___closed__0));
v___x_3044_ = l_Lean_stringToMessageData(v___x_3043_);
return v___x_3044_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__1___closed__3(void){
_start:
{
lean_object* v___x_3046_; lean_object* v___x_3047_; 
v___x_3046_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__1___closed__2));
v___x_3047_ = l_Lean_stringToMessageData(v___x_3046_);
return v___x_3047_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__1___closed__5(void){
_start:
{
lean_object* v___x_3049_; lean_object* v___x_3050_; 
v___x_3049_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__1___closed__4));
v___x_3050_ = l_Lean_stringToMessageData(v___x_3049_);
return v___x_3050_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__1(lean_object* v___x_3051_, uint8_t v___x_3052_, lean_object* v___x_3053_, lean_object* v_insertPos_3054_, lean_object* v_cmdLine_3055_, lean_object* v_ref_3056_, size_t v_sz_3057_, size_t v_i_3058_, lean_object* v_bs_3059_, lean_object* v___y_3060_, lean_object* v___y_3061_){
_start:
{
uint8_t v___x_3063_; 
v___x_3063_ = lean_usize_dec_lt(v_i_3058_, v_sz_3057_);
if (v___x_3063_ == 0)
{
uint8_t v_tag_3064_; 
lean_dec_ref(v___x_3053_);
lean_dec_ref(v___x_3051_);
v_tag_3064_ = 0;
struct lean_results_1 _res = {v_bs_3059_, v_tag_3064_};
return _res;
}
else
{
lean_object* v_v_3065_; lean_object* v___x_3066_; lean_object* v_bs_x27_3067_; lean_object* v___x_3068_; lean_object* v___y_3069_; uint8_t v___y_3070_; 
v_v_3065_ = lean_array_uget(v_bs_3059_, v_i_3058_);
v___x_3066_ = lean_unsigned_to_nat(0u);
v_bs_x27_3067_ = lean_array_uset(v_bs_3059_, v_i_3058_, v___x_3066_);
lean_inc(v_v_3065_);
v___x_3068_ = lean_alloc_closure((void*)(l_Lean_PrettyPrinter_ppTactic___boxed), 4, 1);
lean_closure_set(v___x_3068_, 0, v_v_3065_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_liftCoreM___redArg(v___x_3068_, v___y_3060_, v___y_3061_);
v___y_3069_ = _res.v0;
v___y_3070_ = _res.v1;
}
if (v___y_3070_ == 0)
{
lean_object* v___x_3071_; lean_object* v___x_3072_; lean_object* v___f_3073_; lean_object* v___x_3074_; 
v___x_3071_ = l_Std_Format_defWidth;
v___x_3072_ = l_Std_Format_pretty(v___y_3069_, v___x_3071_, v___x_3066_, v___x_3066_);
lean_inc_ref(v___x_3072_);
v___f_3073_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__1___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3073_, 0, v___x_3072_);
lean_inc_ref(v___x_3051_);
v___x_3074_ = lean_string_append(v___x_3051_, v___x_3072_);
lean_dec_ref(v___x_3072_);
if (v___x_3052_ == 0)
{
goto v___jp_3075_;
}
else
{
lean_object* v___x_3087_; lean_object* v_line_3088_; lean_object* v_column_3089_; lean_object* v___x_3091_; uint8_t v_isShared_3092_; uint8_t v_isSharedCheck_3118_; 
lean_inc_ref(v___x_3053_);
v___x_3087_ = l_Lean_FileMap_toPosition(v___x_3053_, v_insertPos_3054_);
v_line_3088_ = lean_ctor_get(v___x_3087_, 0);
v_column_3089_ = lean_ctor_get(v___x_3087_, 1);
v_isSharedCheck_3118_ = !lean_is_exclusive(v___x_3087_);
if (v_isSharedCheck_3118_ == 0)
{
v___x_3091_ = v___x_3087_;
v_isShared_3092_ = v_isSharedCheck_3118_;
goto v_resetjp_3090_;
}
else
{
lean_inc(v_column_3089_);
lean_inc(v_line_3088_);
lean_dec(v___x_3087_);
v___x_3091_ = lean_box(0);
v_isShared_3092_ = v_isSharedCheck_3118_;
goto v_resetjp_3090_;
}
v_resetjp_3090_:
{
lean_object* v___x_3093_; lean_object* v___x_3094_; lean_object* v___x_3095_; lean_object* v___x_3096_; lean_object* v___x_3097_; lean_object* v___x_3098_; lean_object* v___x_3099_; lean_object* v___x_3101_; 
v___x_3093_ = lean_nat_sub(v_line_3088_, v_cmdLine_3055_);
lean_dec(v_line_3088_);
v___x_3094_ = lean_unsigned_to_nat(1u);
v___x_3095_ = lean_nat_add(v___x_3093_, v___x_3094_);
lean_dec(v___x_3093_);
v___x_3096_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__1___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__1___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__1___closed__1);
lean_inc_ref(v___x_3074_);
v___x_3097_ = l_String_quote(v___x_3074_);
v___x_3098_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3098_, 0, v___x_3097_);
v___x_3099_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3099_, 0, v___x_3098_);
if (v_isShared_3092_ == 0)
{
lean_ctor_set_tag(v___x_3091_, 8);
lean_ctor_set(v___x_3091_, 1, v___x_3099_);
lean_ctor_set(v___x_3091_, 0, v___x_3096_);
v___x_3101_ = v___x_3091_;
goto v_reusejp_3100_;
}
else
{
lean_object* v_reuseFailAlloc_3117_; 
v_reuseFailAlloc_3117_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3117_, 0, v___x_3096_);
lean_ctor_set(v_reuseFailAlloc_3117_, 1, v___x_3099_);
v___x_3101_ = v_reuseFailAlloc_3117_;
goto v_reusejp_3100_;
}
v_reusejp_3100_:
{
lean_object* v___x_3102_; lean_object* v___x_3103_; lean_object* v___x_3104_; lean_object* v___x_3105_; lean_object* v___x_3106_; lean_object* v___x_3107_; lean_object* v___x_3108_; lean_object* v___x_3109_; lean_object* v___x_3110_; lean_object* v___x_3111_; lean_object* v___x_3112_; lean_object* v___x_3113_; lean_object* v___y_3114_; uint8_t v___y_3115_; 
v___x_3102_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__1___closed__3, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__1___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__1___closed__3);
v___x_3103_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3103_, 0, v___x_3101_);
lean_ctor_set(v___x_3103_, 1, v___x_3102_);
v___x_3104_ = l_Nat_reprFast(v___x_3095_);
lean_dec(v___x_3095_);
v___x_3105_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3105_, 0, v___x_3104_);
v___x_3106_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3106_, 0, v___x_3105_);
v___x_3107_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3107_, 0, v___x_3103_);
lean_ctor_set(v___x_3107_, 1, v___x_3106_);
v___x_3108_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__1___closed__5, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__1___closed__5_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__1___closed__5);
v___x_3109_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3109_, 0, v___x_3107_);
lean_ctor_set(v___x_3109_, 1, v___x_3108_);
v___x_3110_ = l_Nat_reprFast(v_column_3089_);
lean_dec(v_column_3089_);
v___x_3111_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3111_, 0, v___x_3110_);
v___x_3112_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3112_, 0, v___x_3111_);
v___x_3113_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3113_, 0, v___x_3109_);
lean_ctor_set(v___x_3113_, 1, v___x_3112_);
{
struct lean_results_1 _res = l_Lean_logInfoAt___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__0(v_ref_3056_, v___x_3113_, v___y_3060_, v___y_3061_);
v___y_3114_ = _res.v0;
v___y_3115_ = _res.v1;
}
if (v___y_3115_ == 0)
{
lean_dec(v___y_3114_);
goto v___jp_3075_;
}
else
{
uint8_t v_tag_3116_; 
lean_dec_ref(v___x_3074_);
lean_dec_ref(v___f_3073_);
lean_dec_ref(v_bs_x27_3067_);
lean_dec(v_v_3065_);
lean_dec_ref(v___x_3053_);
lean_dec_ref(v___x_3051_);
v_tag_3116_ = 1;
struct lean_results_1 _res = {v___y_3114_, v_tag_3116_};
return _res;
}
}
}
}
v___jp_3075_:
{
lean_object* v___x_3076_; lean_object* v___x_3077_; lean_object* v___x_3078_; lean_object* v___x_3079_; lean_object* v___x_3080_; lean_object* v___x_3081_; size_t v___x_3082_; size_t v___x_3083_; lean_object* v___x_3084_; 
v___x_3076_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3076_, 0, v___x_3074_);
v___x_3077_ = lean_box(0);
v___x_3078_ = l_Lean_MessageData_ofSyntax(v_v_3065_);
v___x_3079_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3079_, 0, v___x_3078_);
v___x_3080_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3080_, 0, v___f_3073_);
v___x_3081_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_3081_, 0, v___x_3076_);
lean_ctor_set(v___x_3081_, 1, v___x_3077_);
lean_ctor_set(v___x_3081_, 2, v___x_3077_);
lean_ctor_set(v___x_3081_, 3, v___x_3077_);
lean_ctor_set(v___x_3081_, 4, v___x_3079_);
lean_ctor_set(v___x_3081_, 5, v___x_3080_);
v___x_3082_ = ((size_t)1ULL);
v___x_3083_ = lean_usize_add(v_i_3058_, v___x_3082_);
v___x_3084_ = lean_array_uset(v_bs_x27_3067_, v_i_3058_, v___x_3081_);
v_i_3058_ = v___x_3083_;
v_bs_3059_ = v___x_3084_;
goto _start;
}
}
else
{
uint8_t v_tag_3119_; 
lean_dec_ref(v_bs_x27_3067_);
lean_dec(v_v_3065_);
lean_dec_ref(v___x_3053_);
lean_dec_ref(v___x_3051_);
v_tag_3119_ = 1;
struct lean_results_1 _res = {v___y_3069_, v_tag_3119_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__1___boxed(lean_object* v___x_3120_, lean_object* v___x_3121_, lean_object* v___x_3122_, lean_object* v_insertPos_3123_, lean_object* v_cmdLine_3124_, lean_object* v_ref_3125_, lean_object* v_sz_3126_, lean_object* v_i_3127_, lean_object* v_bs_3128_, lean_object* v___y_3129_, lean_object* v___y_3130_, lean_object* v___y_3131_){
_start:
{
uint8_t v___x_3227__boxed_3132_; size_t v_sz_boxed_3133_; size_t v_i_boxed_3134_; lean_object* v_res_3135_; 
v___x_3227__boxed_3132_ = lean_unbox(v___x_3121_);
v_sz_boxed_3133_ = lean_unbox_usize(v_sz_3126_);
lean_dec(v_sz_3126_);
v_i_boxed_3134_ = lean_unbox_usize(v_i_3127_);
lean_dec(v_i_3127_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__1(v___x_3120_, v___x_3227__boxed_3132_, v___x_3122_, v_insertPos_3123_, v_cmdLine_3124_, v_ref_3125_, v_sz_boxed_3133_, v_i_boxed_3134_, v_bs_3128_, v___y_3129_, v___y_3130_);
v_res_3135_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3135_, 0, _res.v0);
}
lean_dec(v___y_3130_);
lean_dec_ref(v___y_3129_);
lean_dec(v_ref_3125_);
lean_dec(v_cmdLine_3124_);
lean_dec(v_insertPos_3123_);
return v_res_3135_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions(lean_object* v_tacticSeq_3136_, lean_object* v_ref_3137_, lean_object* v_insertPos_3138_, lean_object* v_suggs_3139_, lean_object* v_cmdLine_3140_, lean_object* v_a_3141_, lean_object* v_a_3142_){
_start:
{
lean_object* v___x_3144_; lean_object* v___x_3145_; uint8_t v___x_3146_; 
v___x_3144_ = lean_array_get_size(v_suggs_3139_);
v___x_3145_ = lean_unsigned_to_nat(0u);
v___x_3146_ = lean_nat_dec_eq(v___x_3144_, v___x_3145_);
if (v___x_3146_ == 0)
{
lean_object* v_fileMap_3147_; lean_object* v___x_3148_; lean_object* v___x_3149_; lean_object* v___x_3150_; lean_object* v___x_3151_; lean_object* v___x_3152_; lean_object* v_scopes_3153_; lean_object* v___x_3154_; lean_object* v_opts_3155_; lean_object* v___x_3156_; uint8_t v___x_3157_; size_t v_sz_3158_; size_t v___x_3159_; lean_object* v___y_3160_; uint8_t v___y_3161_; 
v_fileMap_3147_ = lean_ctor_get(v_a_3141_, 1);
v___x_3148_ = l_Lean_Meta_Tactic_TryThis_instInhabitedSuggestion_default;
lean_inc_ref_n(v_fileMap_3147_, 2);
v___x_3149_ = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_computeAppendSep(v_tacticSeq_3136_, v_fileMap_3147_);
lean_inc(v_insertPos_3138_);
v___x_3150_ = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_mkEmptyRangeStx(v_insertPos_3138_);
v___x_3151_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_3152_ = lean_st_ref_get(v_a_3142_);
v_scopes_3153_ = lean_ctor_get(v___x_3152_, 2);
lean_inc(v_scopes_3153_);
lean_dec(v___x_3152_);
v___x_3154_ = l_List_head_x21___redArg(v___x_3151_, v_scopes_3153_);
lean_dec(v_scopes_3153_);
v_opts_3155_ = lean_ctor_get(v___x_3154_, 1);
lean_inc_ref(v_opts_3155_);
lean_dec(v___x_3154_);
v___x_3156_ = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_debug_autoTry_showEdits;
v___x_3157_ = l_Lean_Option_get___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__0(v_opts_3155_, v___x_3156_);
lean_dec_ref(v_opts_3155_);
v_sz_3158_ = lean_array_size(v_suggs_3139_);
v___x_3159_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions_spec__1(v___x_3149_, v___x_3157_, v_fileMap_3147_, v_insertPos_3138_, v_cmdLine_3140_, v_ref_3137_, v_sz_3158_, v___x_3159_, v_suggs_3139_, v_a_3141_, v_a_3142_);
v___y_3160_ = _res.v0;
v___y_3161_ = _res.v1;
}
lean_dec(v_insertPos_3138_);
if (v___y_3161_ == 0)
{
lean_object* v___x_3162_; lean_object* v___x_3163_; uint8_t v___x_3164_; lean_object* v___x_3165_; lean_object* v___y_3166_; 
v___x_3162_ = lean_array_get_size(v___y_3160_);
v___x_3163_ = lean_unsigned_to_nat(1u);
v___x_3164_ = lean_nat_dec_eq(v___x_3162_, v___x_3163_);
v___x_3165_ = lean_box(v___x_3164_);
v___y_3166_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions___lam__0___boxed), 9, 6);
lean_closure_set(v___y_3166_, 0, v___x_3165_);
lean_closure_set(v___y_3166_, 1, v___x_3150_);
lean_closure_set(v___y_3166_, 2, v_ref_3137_);
lean_closure_set(v___y_3166_, 3, v___y_3160_);
lean_closure_set(v___y_3166_, 4, v___x_3148_);
lean_closure_set(v___y_3166_, 5, v___x_3145_);
return l_Lean_Elab_Command_liftCoreM___redArg(v___y_3166_, v_a_3141_, v_a_3142_);
}
else
{
uint8_t v_tag_3169_; 
lean_dec(v___x_3150_);
lean_dec(v_ref_3137_);
v_tag_3169_ = 1;
struct lean_results_1 _res = {v___y_3160_, v_tag_3169_};
return _res;
}
}
else
{
lean_object* v___x_3170_; uint8_t v_tag_3171_; 
lean_dec_ref(v_suggs_3139_);
lean_dec(v_insertPos_3138_);
lean_dec(v_ref_3137_);
v___x_3170_ = lean_box(0);
v_tag_3171_ = 0;
struct lean_results_1 _res = {v___x_3170_, v_tag_3171_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions___boxed(lean_object* v_tacticSeq_3172_, lean_object* v_ref_3173_, lean_object* v_insertPos_3174_, lean_object* v_suggs_3175_, lean_object* v_cmdLine_3176_, lean_object* v_a_3177_, lean_object* v_a_3178_, lean_object* v_a_3179_){
_start:
{
lean_object* v_res_3180_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions(v_tacticSeq_3172_, v_ref_3173_, v_insertPos_3174_, v_suggs_3175_, v_cmdLine_3176_, v_a_3177_, v_a_3178_);
v_res_3180_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3180_, 0, _res.v0);
}
lean_dec(v_a_3178_);
lean_dec_ref(v_a_3177_);
lean_dec(v_cmdLine_3176_);
lean_dec(v_tacticSeq_3172_);
return v_res_3180_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__0(lean_object* v_x_3181_){
_start:
{
uint8_t v___x_3182_; 
v___x_3182_ = 0;
return v___x_3182_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__0___boxed(lean_object* v_x_3183_){
_start:
{
uint8_t v_res_3184_; lean_object* v_r_3185_; 
v_res_3184_ = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__0(v_x_3183_);
lean_dec(v_x_3183_);
v_r_3185_ = lean_box(v_res_3184_);
return v_r_3185_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__1___closed__5(void){
_start:
{
lean_object* v___x_3196_; 
v___x_3196_ = l_Array_mkArray0___redArg();
return v___x_3196_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__1___closed__8(void){
_start:
{
lean_object* v___x_3203_; lean_object* v___x_3204_; lean_object* v___x_3205_; lean_object* v___x_3206_; 
v___x_3203_ = l_Lean_Elab_Term_LocalNameIndex_empty;
v___x_3204_ = lean_box(1);
v___x_3205_ = lean_box(0);
v___x_3206_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_3206_, 0, v___x_3205_);
lean_ctor_set(v___x_3206_, 1, v___x_3204_);
lean_ctor_set(v___x_3206_, 2, v___x_3205_);
lean_ctor_set(v___x_3206_, 3, v___x_3205_);
lean_ctor_set(v___x_3206_, 4, v___x_3205_);
lean_ctor_set(v___x_3206_, 5, v___x_3204_);
lean_ctor_set(v___x_3206_, 6, v___x_3205_);
lean_ctor_set(v___x_3206_, 7, v___x_3204_);
lean_ctor_set(v___x_3206_, 8, v___x_3203_);
return v___x_3206_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__1(lean_object* v___f_3207_, lean_object* v_ref_3208_, lean_object* v_goal_3209_, lean_object* v___y_3210_, lean_object* v___y_3211_, lean_object* v___y_3212_, lean_object* v___y_3213_){
_start:
{
lean_object* v_toCold_3218_; lean_object* v_currRecDepth_3219_; lean_object* v_ref_3220_; uint16_t v_optionFlags_3221_; uint8_t v_suppressElabErrors_3222_; uint8_t v_checkDeprecated_3223_; uint8_t v_isRecordingDeps_3224_; uint8_t v___x_3225_; lean_object* v___x_3226_; lean_object* v___x_3227_; lean_object* v___x_3228_; lean_object* v___x_3229_; lean_object* v___x_3230_; lean_object* v___x_3231_; lean_object* v___x_3232_; lean_object* v___x_3233_; lean_object* v___x_3234_; lean_object* v___x_3235_; lean_object* v___x_3236_; lean_object* v___x_3237_; uint8_t v___x_3238_; lean_object* v___x_3239_; lean_object* v___x_3240_; lean_object* v___x_3241_; lean_object* v___x_3242_; lean_object* v___x_3243_; lean_object* v_ref_3244_; lean_object* v___x_3245_; lean_object* v___y_3246_; uint8_t v___y_3247_; 
v_toCold_3218_ = lean_ctor_get(v___y_3212_, 0);
v_currRecDepth_3219_ = lean_ctor_get(v___y_3212_, 1);
v_ref_3220_ = lean_ctor_get(v___y_3212_, 2);
v_optionFlags_3221_ = lean_ctor_get_uint16(v___y_3212_, sizeof(void*)*3);
v_suppressElabErrors_3222_ = lean_ctor_get_uint8(v___y_3212_, sizeof(void*)*3 + 2);
v_checkDeprecated_3223_ = lean_ctor_get_uint8(v___y_3212_, sizeof(void*)*3 + 3);
v_isRecordingDeps_3224_ = lean_ctor_get_uint8(v___y_3212_, sizeof(void*)*3 + 4);
v___x_3225_ = 0;
v___x_3226_ = l_Lean_SourceInfo_fromRef(v_ref_3220_, v___x_3225_);
v___x_3227_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__1___closed__0));
lean_inc_n(v___x_3226_, 3);
v___x_3228_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3228_, 0, v___x_3226_);
lean_ctor_set(v___x_3228_, 1, v___x_3227_);
v___x_3229_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__1___closed__2));
v___x_3230_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__1___closed__4));
v___x_3231_ = lean_obj_once(&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__1___closed__5, &l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__1___closed__5_once, _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__1___closed__5);
v___x_3232_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3232_, 0, v___x_3226_);
lean_ctor_set(v___x_3232_, 1, v___x_3230_);
lean_ctor_set(v___x_3232_, 2, v___x_3231_);
v___x_3233_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__1___closed__7));
v___x_3234_ = l_Lean_Syntax_node1(v___x_3226_, v___x_3233_, v___x_3232_);
v___x_3235_ = l_Lean_Syntax_node2(v___x_3226_, v___x_3229_, v___x_3228_, v___x_3234_);
v___x_3236_ = lean_box(0);
v___x_3237_ = lean_box(0);
v___x_3238_ = 1;
v___x_3239_ = lean_box(1);
v___x_3240_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___closed__5));
v___x_3241_ = lean_alloc_ctor(0, 8, 10);
lean_ctor_set(v___x_3241_, 0, v___x_3236_);
lean_ctor_set(v___x_3241_, 1, v___x_3237_);
lean_ctor_set(v___x_3241_, 2, v___x_3236_);
lean_ctor_set(v___x_3241_, 3, v___f_3207_);
lean_ctor_set(v___x_3241_, 4, v___x_3239_);
lean_ctor_set(v___x_3241_, 5, v___x_3239_);
lean_ctor_set(v___x_3241_, 6, v___x_3236_);
lean_ctor_set(v___x_3241_, 7, v___x_3240_);
lean_ctor_set_uint8(v___x_3241_, sizeof(void*)*8, v___x_3238_);
lean_ctor_set_uint8(v___x_3241_, sizeof(void*)*8 + 1, v___x_3238_);
lean_ctor_set_uint8(v___x_3241_, sizeof(void*)*8 + 2, v___x_3238_);
lean_ctor_set_uint8(v___x_3241_, sizeof(void*)*8 + 3, v___x_3238_);
lean_ctor_set_uint8(v___x_3241_, sizeof(void*)*8 + 4, v___x_3225_);
lean_ctor_set_uint8(v___x_3241_, sizeof(void*)*8 + 5, v___x_3225_);
lean_ctor_set_uint8(v___x_3241_, sizeof(void*)*8 + 6, v___x_3225_);
lean_ctor_set_uint8(v___x_3241_, sizeof(void*)*8 + 7, v___x_3225_);
lean_ctor_set_uint8(v___x_3241_, sizeof(void*)*8 + 8, v___x_3238_);
lean_ctor_set_uint8(v___x_3241_, sizeof(void*)*8 + 9, v___x_3225_);
v___x_3242_ = lean_obj_once(&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__1___closed__8, &l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__1___closed__8_once, _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__1___closed__8);
v___x_3243_ = lean_box(0);
v_ref_3244_ = l_Lean_replaceRef(v_ref_3208_, v_ref_3220_);
lean_inc(v_currRecDepth_3219_);
lean_inc_ref(v_toCold_3218_);
v___x_3245_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_3245_, 0, v_toCold_3218_);
lean_ctor_set(v___x_3245_, 1, v_currRecDepth_3219_);
lean_ctor_set(v___x_3245_, 2, v_ref_3244_);
lean_ctor_set_uint16(v___x_3245_, sizeof(void*)*3, v_optionFlags_3221_);
lean_ctor_set_uint8(v___x_3245_, sizeof(void*)*3 + 2, v_suppressElabErrors_3222_);
lean_ctor_set_uint8(v___x_3245_, sizeof(void*)*3 + 3, v_checkDeprecated_3223_);
lean_ctor_set_uint8(v___x_3245_, sizeof(void*)*3 + 4, v_isRecordingDeps_3224_);
{
struct lean_results_1 _res = l_Lean_Elab_runTactic(v_goal_3209_, v___x_3235_, v___x_3241_, v___x_3242_, v___y_3210_, v___y_3211_, v___x_3245_, v___y_3213_);
v___y_3246_ = _res.v0;
v___y_3247_ = _res.v1;
}
lean_dec_ref_known(v___x_3245_, 3);
if (v___y_3247_ == 0)
{
uint8_t v_tag_3248_; 
lean_dec(v___y_3246_);
v_tag_3248_ = 0;
struct lean_results_1 _res = {v___x_3243_, v_tag_3248_};
return _res;
}
else
{
lean_object* v___x_3249_; uint8_t v___x_3250_; 
lean_inc(v___y_3246_);
v___x_3249_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3249_, 0, v___y_3246_);
v___x_3250_ = l_Lean_Exception_isInterrupt(v___y_3246_);
if (v___x_3250_ == 0)
{
uint8_t v___x_3251_; 
lean_inc(v___y_3246_);
v___x_3251_ = l_Lean_Exception_isRuntime(v___y_3246_);
if (v___x_3251_ == 0)
{
uint8_t v___x_3252_; 
lean_inc(v___y_3246_);
v___x_3252_ = l_Lean_Exception_isMaxRecDepth(v___y_3246_);
if (v___x_3252_ == 0)
{
lean_object* v_options_3253_; uint8_t v_hasTrace_3254_; 
lean_dec_ref_known(v___x_3249_, 1);
v_options_3253_ = lean_ctor_get(v_toCold_3218_, 2);
v_hasTrace_3254_ = lean_ctor_get_uint8(v_options_3253_, sizeof(void*)*1);
if (v_hasTrace_3254_ == 0)
{
lean_dec(v___y_3246_);
goto v___jp_3215_;
}
else
{
lean_object* v_inheritedTraceOptions_3255_; lean_object* v___x_3256_; lean_object* v___x_3257_; uint8_t v___x_3258_; 
v_inheritedTraceOptions_3255_ = lean_ctor_get(v_toCold_3218_, 11);
v___x_3256_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__0_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2_));
v___x_3257_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__3);
v___x_3258_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3255_, v_options_3253_, v___x_3257_);
if (v___x_3258_ == 0)
{
lean_dec(v___y_3246_);
goto v___jp_3215_;
}
else
{
lean_object* v___x_3259_; lean_object* v___x_3260_; lean_object* v___x_3261_; 
v___x_3259_ = lean_obj_once(&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__3___closed__1, &l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__3___closed__1_once, _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal___lam__3___closed__1);
v___x_3260_ = l_Lean_Exception_toMessageData(v___y_3246_);
lean_dec(v___y_3246_);
v___x_3261_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3261_, 0, v___x_3259_);
lean_ctor_set(v___x_3261_, 1, v___x_3260_);
return l_Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__3(v___x_3256_, v___x_3261_, v___y_3210_, v___y_3211_, v___y_3212_, v___y_3213_);
}
}
}
else
{
lean_dec(v___y_3246_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3249_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3249_);
lean_dec_ref(v___x_3249_);
return _res;
}
}
else
{
lean_dec(v___y_3246_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3249_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3249_);
lean_dec_ref(v___x_3249_);
return _res;
}
}
else
{
lean_dec(v___y_3246_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3249_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3249_);
lean_dec_ref(v___x_3249_);
return _res;
}
}
v___jp_3215_:
{
lean_object* v___x_3216_; uint8_t v_tag_3217_; 
v___x_3216_ = lean_box(0);
v_tag_3217_ = 0;
struct lean_results_1 _res = {v___x_3216_, v_tag_3217_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__1___boxed(lean_object* v___f_3264_, lean_object* v_ref_3265_, lean_object* v_goal_3266_, lean_object* v___y_3267_, lean_object* v___y_3268_, lean_object* v___y_3269_, lean_object* v___y_3270_, lean_object* v___y_3271_){
_start:
{
lean_object* v_res_3272_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__1(v___f_3264_, v_ref_3265_, v_goal_3266_, v___y_3267_, v___y_3268_, v___y_3269_, v___y_3270_);
v_res_3272_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3272_, 0, _res.v0);
}
lean_dec(v___y_3270_);
lean_dec_ref(v___y_3269_);
lean_dec(v___y_3268_);
lean_dec_ref(v___y_3267_);
lean_dec(v_ref_3265_);
return v_res_3272_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal(lean_object* v_c_3274_, lean_object* v_a_3275_, lean_object* v_a_3276_){
_start:
{
lean_object* v_mctx_3278_; lean_object* v_ref_3279_; lean_object* v_env_3280_; lean_object* v_opts_3281_; lean_object* v_namingCtx_3282_; lean_object* v_goal_3283_; lean_object* v_decls_3284_; lean_object* v___x_3285_; 
v_mctx_3278_ = lean_ctor_get(v_c_3274_, 3);
lean_inc_ref(v_mctx_3278_);
v_ref_3279_ = lean_ctor_get(v_c_3274_, 1);
lean_inc(v_ref_3279_);
v_env_3280_ = lean_ctor_get(v_c_3274_, 2);
lean_inc_ref(v_env_3280_);
v_opts_3281_ = lean_ctor_get(v_c_3274_, 4);
lean_inc_ref(v_opts_3281_);
v_namingCtx_3282_ = lean_ctor_get(v_c_3274_, 5);
lean_inc_ref(v_namingCtx_3282_);
v_goal_3283_ = lean_ctor_get(v_c_3274_, 6);
lean_inc(v_goal_3283_);
lean_dec_ref(v_c_3274_);
v_decls_3284_ = lean_ctor_get(v_mctx_3278_, 5);
v___x_3285_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal_spec__0___redArg(v_decls_3284_, v_goal_3283_);
if (lean_obj_tag(v___x_3285_) == 1)
{
lean_object* v_val_3286_; lean_object* v_lctx_3287_; lean_object* v___f_3288_; lean_object* v___f_3289_; 
v_val_3286_ = lean_ctor_get(v___x_3285_, 0);
lean_inc(v_val_3286_);
lean_dec_ref_known(v___x_3285_, 1);
v_lctx_3287_ = lean_ctor_get(v_val_3286_, 1);
lean_inc_ref(v_lctx_3287_);
lean_dec(v_val_3286_);
v___f_3288_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___closed__0));
v___f_3289_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___lam__1___boxed), 8, 3);
lean_closure_set(v___f_3289_, 0, v___f_3288_);
lean_closure_set(v___f_3289_, 1, v_ref_3279_);
lean_closure_set(v___f_3289_, 2, v_goal_3283_);
return l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runMetaMInScope___redArg(v_env_3280_, v_mctx_3278_, v_lctx_3287_, v_opts_3281_, v_namingCtx_3282_, v___f_3289_, v_a_3275_, v_a_3276_);
}
else
{
lean_object* v___x_3292_; uint8_t v_tag_3293_; 
lean_dec(v___x_3285_);
lean_dec(v_goal_3283_);
lean_dec_ref(v_namingCtx_3282_);
lean_dec_ref(v_opts_3281_);
lean_dec_ref(v_env_3280_);
lean_dec(v_ref_3279_);
lean_dec_ref(v_mctx_3278_);
v___x_3292_ = lean_box(0);
v_tag_3293_ = 0;
struct lean_results_1 _res = {v___x_3292_, v_tag_3293_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal___boxed(lean_object* v_c_3294_, lean_object* v_a_3295_, lean_object* v_a_3296_, lean_object* v_a_3297_){
_start:
{
lean_object* v_res_3298_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal(v_c_3294_, v_a_3295_, v_a_3296_);
v_res_3298_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3298_, 0, _res.v0);
}
lean_dec(v_a_3296_);
lean_dec_ref(v_a_3295_);
return v_res_3298_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_hasNonUnsolvedGoalError_spec__0_spec__1(lean_object* v___x_3299_, lean_object* v_val_3300_, lean_object* v_as_3301_, size_t v_i_3302_, size_t v_stop_3303_){
_start:
{
uint8_t v___x_3308_; 
v___x_3308_ = lean_usize_dec_eq(v_i_3302_, v_stop_3303_);
if (v___x_3308_ == 0)
{
lean_object* v___x_3309_; lean_object* v_pos_3310_; uint8_t v_severity_3311_; lean_object* v_data_3312_; lean_object* v___f_3313_; uint8_t v___x_3314_; lean_object* v___x_3315_; uint8_t v___x_3316_; uint8_t v___y_3318_; 
v___x_3309_ = lean_array_uget_borrowed(v_as_3301_, v_i_3302_);
v_pos_3310_ = lean_ctor_get(v___x_3309_, 1);
v_severity_3311_ = lean_ctor_get_uint8(v___x_3309_, sizeof(void*)*5 + 1);
v_data_3312_ = lean_ctor_get(v___x_3309_, 4);
v___f_3313_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__0));
v___x_3314_ = 1;
lean_inc_ref(v_pos_3310_);
v___x_3315_ = l_Lean_FileMap_ofPosition(v___x_3299_, v_pos_3310_);
v___x_3316_ = l_Lean_Syntax_Range_contains(v_val_3300_, v___x_3315_, v___x_3314_);
lean_dec(v___x_3315_);
if (v_severity_3311_ == 2)
{
v___y_3318_ = v___x_3314_;
goto v___jp_3317_;
}
else
{
v___y_3318_ = v___x_3308_;
goto v___jp_3317_;
}
v___jp_3317_:
{
if (v___x_3316_ == 0)
{
goto v___jp_3304_;
}
else
{
if (v___y_3318_ == 0)
{
goto v___jp_3304_;
}
else
{
uint8_t v___x_3319_; 
lean_inc(v_data_3312_);
v___x_3319_ = l_Lean_MessageData_hasTag(v___f_3313_, v_data_3312_);
if (v___x_3319_ == 0)
{
return v___x_3314_;
}
else
{
goto v___jp_3304_;
}
}
}
}
}
else
{
uint8_t v___x_3320_; 
v___x_3320_ = 0;
return v___x_3320_;
}
v___jp_3304_:
{
size_t v___x_3305_; size_t v___x_3306_; 
v___x_3305_ = ((size_t)1ULL);
v___x_3306_ = lean_usize_add(v_i_3302_, v___x_3305_);
v_i_3302_ = v___x_3306_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_hasNonUnsolvedGoalError_spec__0_spec__1___boxed(lean_object* v___x_3321_, lean_object* v_val_3322_, lean_object* v_as_3323_, lean_object* v_i_3324_, lean_object* v_stop_3325_){
_start:
{
size_t v_i_boxed_3326_; size_t v_stop_boxed_3327_; uint8_t v_res_3328_; lean_object* v_r_3329_; 
v_i_boxed_3326_ = lean_unbox_usize(v_i_3324_);
lean_dec(v_i_3324_);
v_stop_boxed_3327_ = lean_unbox_usize(v_stop_3325_);
lean_dec(v_stop_3325_);
v_res_3328_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_hasNonUnsolvedGoalError_spec__0_spec__1(v___x_3321_, v_val_3322_, v_as_3323_, v_i_boxed_3326_, v_stop_boxed_3327_);
lean_dec_ref(v_as_3323_);
lean_dec_ref(v_val_3322_);
lean_dec_ref(v___x_3321_);
v_r_3329_ = lean_box(v_res_3328_);
return v_r_3329_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_hasNonUnsolvedGoalError_spec__0_spec__0(lean_object* v___x_3330_, lean_object* v_val_3331_, lean_object* v_x_3332_){
_start:
{
if (lean_ptr_tag(v_x_3332_) == 0)
{
lean_object* v_cs_3333_; lean_object* v___x_3334_; lean_object* v___x_3335_; uint8_t v___x_3336_; 
v_cs_3333_ = lean_ctor_get(v_x_3332_, 0);
v___x_3334_ = lean_unsigned_to_nat(0u);
v___x_3335_ = lean_array_get_size(v_cs_3333_);
v___x_3336_ = lean_nat_dec_lt(v___x_3334_, v___x_3335_);
if (v___x_3336_ == 0)
{
return v___x_3336_;
}
else
{
size_t v___x_3337_; size_t v___x_3338_; uint8_t v___x_3339_; 
v___x_3337_ = ((size_t)0ULL);
v___x_3338_ = lean_usize_of_nat(v___x_3335_);
v___x_3339_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_hasNonUnsolvedGoalError_spec__0_spec__0_spec__1(v___x_3330_, v_val_3331_, v_cs_3333_, v___x_3337_, v___x_3338_);
return v___x_3339_;
}
}
else
{
lean_object* v_vs_3340_; lean_object* v___x_3341_; lean_object* v___x_3342_; uint8_t v___x_3343_; 
v_vs_3340_ = lean_ctor_get(v_x_3332_, 0);
v___x_3341_ = lean_unsigned_to_nat(0u);
v___x_3342_ = lean_array_get_size(v_vs_3340_);
v___x_3343_ = lean_nat_dec_lt(v___x_3341_, v___x_3342_);
if (v___x_3343_ == 0)
{
return v___x_3343_;
}
else
{
size_t v___x_3344_; size_t v___x_3345_; uint8_t v___x_3346_; 
v___x_3344_ = ((size_t)0ULL);
v___x_3345_ = lean_usize_of_nat(v___x_3342_);
v___x_3346_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_hasNonUnsolvedGoalError_spec__0_spec__1(v___x_3330_, v_val_3331_, v_vs_3340_, v___x_3344_, v___x_3345_);
return v___x_3346_;
}
}
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_hasNonUnsolvedGoalError_spec__0_spec__0_spec__1(lean_object* v___x_3347_, lean_object* v_val_3348_, lean_object* v_as_3349_, size_t v_i_3350_, size_t v_stop_3351_){
_start:
{
uint8_t v___x_3352_; 
v___x_3352_ = lean_usize_dec_eq(v_i_3350_, v_stop_3351_);
if (v___x_3352_ == 0)
{
lean_object* v___x_3353_; uint8_t v___x_3354_; 
v___x_3353_ = lean_array_uget_borrowed(v_as_3349_, v_i_3350_);
v___x_3354_ = l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_hasNonUnsolvedGoalError_spec__0_spec__0(v___x_3347_, v_val_3348_, v___x_3353_);
if (v___x_3354_ == 0)
{
size_t v___x_3355_; size_t v___x_3356_; 
v___x_3355_ = ((size_t)1ULL);
v___x_3356_ = lean_usize_add(v_i_3350_, v___x_3355_);
v_i_3350_ = v___x_3356_;
goto _start;
}
else
{
return v___x_3354_;
}
}
else
{
uint8_t v___x_3358_; 
v___x_3358_ = 0;
return v___x_3358_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_hasNonUnsolvedGoalError_spec__0_spec__0_spec__1___boxed(lean_object* v___x_3359_, lean_object* v_val_3360_, lean_object* v_as_3361_, lean_object* v_i_3362_, lean_object* v_stop_3363_){
_start:
{
size_t v_i_boxed_3364_; size_t v_stop_boxed_3365_; uint8_t v_res_3366_; lean_object* v_r_3367_; 
v_i_boxed_3364_ = lean_unbox_usize(v_i_3362_);
lean_dec(v_i_3362_);
v_stop_boxed_3365_ = lean_unbox_usize(v_stop_3363_);
lean_dec(v_stop_3363_);
v_res_3366_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_hasNonUnsolvedGoalError_spec__0_spec__0_spec__1(v___x_3359_, v_val_3360_, v_as_3361_, v_i_boxed_3364_, v_stop_boxed_3365_);
lean_dec_ref(v_as_3361_);
lean_dec_ref(v_val_3360_);
lean_dec_ref(v___x_3359_);
v_r_3367_ = lean_box(v_res_3366_);
return v_r_3367_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_hasNonUnsolvedGoalError_spec__0_spec__0___boxed(lean_object* v___x_3368_, lean_object* v_val_3369_, lean_object* v_x_3370_){
_start:
{
uint8_t v_res_3371_; lean_object* v_r_3372_; 
v_res_3371_ = l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_hasNonUnsolvedGoalError_spec__0_spec__0(v___x_3368_, v_val_3369_, v_x_3370_);
lean_dec_ref(v_x_3370_);
lean_dec_ref(v_val_3369_);
lean_dec_ref(v___x_3368_);
v_r_3372_ = lean_box(v_res_3371_);
return v_r_3372_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentArray_anyM___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_hasNonUnsolvedGoalError_spec__0(lean_object* v___x_3373_, lean_object* v_val_3374_, lean_object* v_t_3375_){
_start:
{
lean_object* v_root_3376_; lean_object* v_tail_3377_; uint8_t v___x_3378_; 
v_root_3376_ = lean_ctor_get(v_t_3375_, 0);
v_tail_3377_ = lean_ctor_get(v_t_3375_, 1);
v___x_3378_ = l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_hasNonUnsolvedGoalError_spec__0_spec__0(v___x_3373_, v_val_3374_, v_root_3376_);
if (v___x_3378_ == 0)
{
lean_object* v___x_3379_; lean_object* v___x_3380_; uint8_t v___x_3381_; 
v___x_3379_ = lean_unsigned_to_nat(0u);
v___x_3380_ = lean_array_get_size(v_tail_3377_);
v___x_3381_ = lean_nat_dec_lt(v___x_3379_, v___x_3380_);
if (v___x_3381_ == 0)
{
return v___x_3381_;
}
else
{
size_t v___x_3382_; size_t v___x_3383_; uint8_t v___x_3384_; 
v___x_3382_ = ((size_t)0ULL);
v___x_3383_ = lean_usize_of_nat(v___x_3380_);
v___x_3384_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_hasNonUnsolvedGoalError_spec__0_spec__1(v___x_3373_, v_val_3374_, v_tail_3377_, v___x_3382_, v___x_3383_);
return v___x_3384_;
}
}
else
{
return v___x_3378_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_anyM___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_hasNonUnsolvedGoalError_spec__0___boxed(lean_object* v___x_3385_, lean_object* v_val_3386_, lean_object* v_t_3387_){
_start:
{
uint8_t v_res_3388_; lean_object* v_r_3389_; 
v_res_3388_ = l_Lean_PersistentArray_anyM___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_hasNonUnsolvedGoalError_spec__0(v___x_3385_, v_val_3386_, v_t_3387_);
lean_dec_ref(v_t_3387_);
lean_dec_ref(v_val_3386_);
lean_dec_ref(v___x_3385_);
v_r_3389_ = lean_box(v_res_3388_);
return v_r_3389_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_hasNonUnsolvedGoalError(lean_object* v_stx_3390_, lean_object* v_a_3391_, lean_object* v_a_3392_){
_start:
{
uint8_t v___x_3394_; lean_object* v___x_3395_; 
v___x_3394_ = 0;
v___x_3395_ = l_Lean_Syntax_getRange_x3f(v_stx_3390_, v___x_3394_);
if (lean_obj_tag(v___x_3395_) == 1)
{
lean_object* v_val_3396_; lean_object* v_fileMap_3397_; lean_object* v___x_3398_; lean_object* v_messages_3399_; lean_object* v___x_3400_; uint8_t v___x_3401_; uint8_t v_tag_3402_; lean_object* v___x_3403_; 
v_val_3396_ = lean_ctor_get(v___x_3395_, 0);
lean_inc(v_val_3396_);
lean_dec_ref_known(v___x_3395_, 1);
v_fileMap_3397_ = lean_ctor_get(v_a_3391_, 1);
v___x_3398_ = lean_st_ref_get(v_a_3392_);
v_messages_3399_ = lean_ctor_get(v___x_3398_, 1);
lean_inc_ref(v_messages_3399_);
lean_dec(v___x_3398_);
v___x_3400_ = l_Lean_MessageLog_reportedPlusUnreported(v_messages_3399_);
v___x_3401_ = l_Lean_PersistentArray_anyM___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_hasNonUnsolvedGoalError_spec__0(v_fileMap_3397_, v_val_3396_, v___x_3400_);
lean_dec_ref(v___x_3400_);
lean_dec(v_val_3396_);
v_tag_3402_ = 0;
v___x_3403_ = lean_box(v___x_3401_);
struct lean_results_1 _res = {v___x_3403_, v_tag_3402_};
return _res;
}
else
{
uint8_t v_tag_3404_; lean_object* v___x_3405_; 
lean_dec(v___x_3395_);
v_tag_3404_ = 0;
v___x_3405_ = lean_box(v___x_3394_);
struct lean_results_1 _res = {v___x_3405_, v_tag_3404_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_hasNonUnsolvedGoalError___boxed(lean_object* v_stx_3406_, lean_object* v_a_3407_, lean_object* v_a_3408_, lean_object* v_a_3409_){
_start:
{
lean_object* v_res_3410_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_hasNonUnsolvedGoalError(v_stx_3406_, v_a_3407_, v_a_3408_);
v_res_3410_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3410_, 0, _res.v0);
}
lean_dec(v_a_3408_);
lean_dec_ref(v_a_3407_);
lean_dec(v_stx_3406_);
return v_res_3410_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_singleGoalAtInsertPos(lean_object* v_tree_3411_, lean_object* v_fileMap_3412_, lean_object* v_c_3413_){
_start:
{
lean_object* v___y_3415_; lean_object* v_kind_3419_; lean_object* v_ref_3420_; lean_object* v___y_3422_; 
v_kind_3419_ = lean_ctor_get(v_c_3413_, 0);
lean_inc(v_kind_3419_);
v_ref_3420_ = lean_ctor_get(v_c_3413_, 1);
lean_inc(v_ref_3420_);
lean_dec_ref(v_c_3413_);
if (!lean_is_scalar(v_kind_3419_))
{
lean_object* v_insertPos_3438_; 
lean_dec(v_ref_3420_);
v_insertPos_3438_ = lean_ctor_get(v_kind_3419_, 1);
lean_inc(v_insertPos_3438_);
v___y_3422_ = v_insertPos_3438_;
goto v___jp_3421_;
}
else
{
uint8_t v___x_3439_; lean_object* v___x_3440_; 
v___x_3439_ = 0;
v___x_3440_ = l_Lean_Syntax_getPos_x3f(v_ref_3420_, v___x_3439_);
lean_dec(v_ref_3420_);
if (!lean_is_scalar(v___x_3440_))
{
lean_object* v_val_3442_; 
v_val_3442_ = lean_ctor_get(v___x_3440_, 0);
lean_inc(v_val_3442_);
lean_dec_ref_known(v___x_3440_, 1);
v___y_3422_ = v_val_3442_;
goto v___jp_3421_;
}
else
{
lean_object* v___x_3441_; 
v___x_3441_ = lean_unsigned_to_nat(0u);
v___y_3422_ = v___x_3441_;
goto v___jp_3421_;
}
}
v___jp_3414_:
{
lean_object* v___x_3416_; lean_object* v___x_3417_; uint8_t v___x_3418_; 
v___x_3416_ = l_List_lengthTR___redArg(v___y_3415_);
lean_dec(v___y_3415_);
v___x_3417_ = lean_unsigned_to_nat(1u);
v___x_3418_ = lean_nat_dec_eq(v___x_3416_, v___x_3417_);
lean_dec(v___x_3416_);
return v___x_3418_;
}
v___jp_3421_:
{
lean_object* v___x_3423_; 
v___x_3423_ = l_Lean_Elab_InfoTree_goalsAt_x3f(v_fileMap_3412_, v_tree_3411_, v___y_3422_);
if (lean_obj_tag(v___x_3423_) == 1)
{
lean_object* v_tail_3424_; 
v_tail_3424_ = lean_ctor_get(v___x_3423_, 1);
if (lean_obj_tag(v_tail_3424_) == 0)
{
if (!lean_is_scalar(v_kind_3419_))
{
lean_object* v_head_3425_; lean_object* v_tacticSeq_3426_; uint8_t v___x_3427_; lean_object* v___x_3428_; 
v_head_3425_ = lean_ctor_get(v___x_3423_, 0);
lean_inc(v_head_3425_);
lean_dec_ref_known(v___x_3423_, 2);
v_tacticSeq_3426_ = lean_ctor_get(v_kind_3419_, 0);
lean_inc(v_tacticSeq_3426_);
lean_dec_ref_known(v_kind_3419_, 2);
v___x_3427_ = 0;
v___x_3428_ = l_Lean_Syntax_getPos_x3f(v_tacticSeq_3426_, v___x_3427_);
lean_dec(v_tacticSeq_3426_);
if (!lean_is_scalar(v___x_3428_))
{
lean_object* v_tacticInfo_3431_; lean_object* v_goalsAfter_3432_; 
lean_dec_ref_known(v___x_3428_, 1);
v_tacticInfo_3431_ = lean_ctor_get(v_head_3425_, 1);
lean_inc_ref(v_tacticInfo_3431_);
lean_dec(v_head_3425_);
v_goalsAfter_3432_ = lean_ctor_get(v_tacticInfo_3431_, 4);
lean_inc(v_goalsAfter_3432_);
lean_dec_ref(v_tacticInfo_3431_);
v___y_3415_ = v_goalsAfter_3432_;
goto v___jp_3414_;
}
else
{
lean_object* v_tacticInfo_3429_; lean_object* v_goalsBefore_3430_; 
v_tacticInfo_3429_ = lean_ctor_get(v_head_3425_, 1);
lean_inc_ref(v_tacticInfo_3429_);
lean_dec(v_head_3425_);
v_goalsBefore_3430_ = lean_ctor_get(v_tacticInfo_3429_, 2);
lean_inc(v_goalsBefore_3430_);
lean_dec_ref(v_tacticInfo_3429_);
v___y_3415_ = v_goalsBefore_3430_;
goto v___jp_3414_;
}
}
else
{
lean_object* v_head_3433_; lean_object* v_tacticInfo_3434_; lean_object* v_goalsBefore_3435_; 
v_head_3433_ = lean_ctor_get(v___x_3423_, 0);
lean_inc(v_head_3433_);
lean_dec_ref_known(v___x_3423_, 2);
v_tacticInfo_3434_ = lean_ctor_get(v_head_3433_, 1);
lean_inc_ref(v_tacticInfo_3434_);
lean_dec(v_head_3433_);
v_goalsBefore_3435_ = lean_ctor_get(v_tacticInfo_3434_, 2);
lean_inc(v_goalsBefore_3435_);
lean_dec_ref(v_tacticInfo_3434_);
v___y_3415_ = v_goalsBefore_3435_;
goto v___jp_3414_;
}
}
else
{
uint8_t v___x_3436_; 
lean_dec_ref_known(v___x_3423_, 2);
lean_dec(v_kind_3419_);
v___x_3436_ = 0;
return v___x_3436_;
}
}
else
{
uint8_t v___x_3437_; 
lean_dec(v___x_3423_);
lean_dec(v_kind_3419_);
v___x_3437_ = 0;
return v___x_3437_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_singleGoalAtInsertPos___boxed(lean_object* v_tree_3443_, lean_object* v_fileMap_3444_, lean_object* v_c_3445_){
_start:
{
uint8_t v_res_3446_; lean_object* v_r_3447_; 
v_res_3446_ = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_singleGoalAtInsertPos(v_tree_3443_, v_fileMap_3444_, v_c_3445_);
v_r_3447_ = lean_box(v_res_3446_);
return v_r_3447_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getInfoTrees___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__0___redArg(lean_object* v___y_3448_){
_start:
{
lean_object* v___x_3450_; lean_object* v_infoState_3451_; lean_object* v_trees_3452_; uint8_t v_tag_3453_; 
v___x_3450_ = lean_st_ref_get(v___y_3448_);
v_infoState_3451_ = lean_ctor_get(v___x_3450_, 8);
lean_inc_ref(v_infoState_3451_);
lean_dec(v___x_3450_);
v_trees_3452_ = lean_ctor_get(v_infoState_3451_, 2);
lean_inc_ref(v_trees_3452_);
lean_dec_ref(v_infoState_3451_);
v_tag_3453_ = 0;
struct lean_results_1 _res = {v_trees_3452_, v_tag_3453_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getInfoTrees___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__0___redArg___boxed(lean_object* v___y_3454_, lean_object* v___y_3455_){
_start:
{
lean_object* v_res_3456_; 
{
struct lean_results_1 _res = l_Lean_Elab_getInfoTrees___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__0___redArg(v___y_3454_);
v_res_3456_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3456_, 0, _res.v0);
}
lean_dec(v___y_3454_);
return v_res_3456_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getInfoTrees___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__0(lean_object* v___y_3457_, lean_object* v___y_3458_){
_start:
{
return l_Lean_Elab_getInfoTrees___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__0___redArg(v___y_3458_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getInfoTrees___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__0___boxed(lean_object* v___y_3462_, lean_object* v___y_3463_, lean_object* v___y_3464_){
_start:
{
lean_object* v_res_3465_; 
{
struct lean_results_1 _res = l_Lean_Elab_getInfoTrees___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__0(v___y_3462_, v___y_3463_);
v_res_3465_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3465_, 0, _res.v0);
}
lean_dec(v___y_3463_);
lean_dec_ref(v___y_3462_);
return v_res_3465_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__1___closed__1(void){
_start:
{
lean_object* v___x_3467_; lean_object* v___x_3468_; 
v___x_3467_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__1___closed__0));
v___x_3468_ = l_Lean_stringToMessageData(v___x_3467_);
return v___x_3468_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__1(lean_object* v_tree_3469_, lean_object* v___x_3470_, lean_object* v___x_3471_, lean_object* v_as_3472_, size_t v_sz_3473_, size_t v_i_3474_, lean_object* v_b_3475_, lean_object* v___y_3476_, lean_object* v___y_3477_){
_start:
{
lean_object* v_a_3480_; uint8_t v___x_3485_; 
v___x_3485_ = lean_usize_dec_lt(v_i_3474_, v_sz_3473_);
if (v___x_3485_ == 0)
{
uint8_t v_tag_3486_; 
lean_dec_ref(v___x_3470_);
lean_dec_ref(v_tree_3469_);
v_tag_3486_ = 0;
struct lean_results_1 _res = {v_b_3475_, v_tag_3486_};
return _res;
}
else
{
lean_object* v___x_3487_; lean_object* v_a_3488_; uint8_t v___x_3489_; 
v___x_3487_ = lean_box(0);
v_a_3488_ = lean_array_uget_borrowed(v_as_3472_, v_i_3474_);
lean_inc(v_a_3488_);
lean_inc_ref(v___x_3470_);
lean_inc_ref(v_tree_3469_);
v___x_3489_ = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_singleGoalAtInsertPos(v_tree_3469_, v___x_3470_, v_a_3488_);
if (v___x_3489_ == 0)
{
lean_object* v___x_3490_; lean_object* v___x_3491_; lean_object* v___x_3492_; lean_object* v___x_3493_; lean_object* v___x_3494_; lean_object* v_scopes_3495_; lean_object* v___x_3496_; lean_object* v_opts_3497_; uint8_t v_hasTrace_3498_; 
v___x_3490_ = l_Lean_inheritedTraceOptions;
v___x_3491_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__0_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2_));
v___x_3492_ = lean_st_ref_get(v___x_3490_);
v___x_3493_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_3494_ = lean_st_ref_get(v___y_3477_);
v_scopes_3495_ = lean_ctor_get(v___x_3494_, 2);
lean_inc(v_scopes_3495_);
lean_dec(v___x_3494_);
v___x_3496_ = l_List_head_x21___redArg(v___x_3493_, v_scopes_3495_);
lean_dec(v_scopes_3495_);
v_opts_3497_ = lean_ctor_get(v___x_3496_, 1);
lean_inc_ref(v_opts_3497_);
lean_dec(v___x_3496_);
v_hasTrace_3498_ = lean_ctor_get_uint8(v_opts_3497_, sizeof(void*)*1);
if (v_hasTrace_3498_ == 0)
{
lean_dec_ref(v_opts_3497_);
lean_dec(v___x_3492_);
v_a_3480_ = v___x_3487_;
goto v___jp_3479_;
}
else
{
lean_object* v___x_3499_; uint8_t v___x_3500_; 
v___x_3499_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__3);
v___x_3500_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___x_3492_, v_opts_3497_, v___x_3499_);
lean_dec_ref(v_opts_3497_);
lean_dec(v___x_3492_);
if (v___x_3500_ == 0)
{
v_a_3480_ = v___x_3487_;
goto v___jp_3479_;
}
else
{
lean_object* v___x_3501_; lean_object* v___y_3502_; uint8_t v___y_3503_; 
v___x_3501_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__1___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__1___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__1___closed__1);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4(v___x_3491_, v___x_3501_, v___y_3476_, v___y_3477_);
v___y_3502_ = _res.v0;
v___y_3503_ = _res.v1;
}
if (v___y_3503_ == 0)
{
lean_dec(v___y_3502_);
v_a_3480_ = v___x_3487_;
goto v___jp_3479_;
}
else
{
lean_dec_ref(v___x_3470_);
lean_dec_ref(v_tree_3469_);
struct lean_results_1 _res = {v___y_3502_, v___y_3503_};
return _res;
}
}
}
}
else
{
lean_object* v_kind_3504_; 
v_kind_3504_ = lean_ctor_get(v_a_3488_, 0);
if (!lean_is_scalar(v_kind_3504_))
{
lean_object* v_ref_3505_; lean_object* v_tacticSeq_3506_; lean_object* v_insertPos_3507_; lean_object* v___y_3508_; uint8_t v___y_3509_; 
v_ref_3505_ = lean_ctor_get(v_a_3488_, 1);
v_tacticSeq_3506_ = lean_ctor_get(v_kind_3504_, 0);
v_insertPos_3507_ = lean_ctor_get(v_kind_3504_, 1);
lean_inc(v_a_3488_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectSuggestionsForGoal(v_a_3488_, v___y_3476_, v___y_3477_);
v___y_3508_ = _res.v0;
v___y_3509_ = _res.v1;
}
if (v___y_3509_ == 0)
{
lean_object* v___y_3510_; uint8_t v___y_3511_; 
lean_inc(v_insertPos_3507_);
lean_inc(v_ref_3505_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_emitAppendSuggestions(v_tacticSeq_3506_, v_ref_3505_, v_insertPos_3507_, v___y_3508_, v___x_3471_, v___y_3476_, v___y_3477_);
v___y_3510_ = _res.v0;
v___y_3511_ = _res.v1;
}
if (v___y_3511_ == 0)
{
lean_dec(v___y_3510_);
v_a_3480_ = v___x_3487_;
goto v___jp_3479_;
}
else
{
lean_dec_ref(v___x_3470_);
lean_dec_ref(v_tree_3469_);
struct lean_results_1 _res = {v___y_3510_, v___y_3511_};
return _res;
}
}
else
{
uint8_t v_tag_3512_; 
lean_dec_ref(v___x_3470_);
lean_dec_ref(v_tree_3469_);
v_tag_3512_ = 1;
struct lean_results_1 _res = {v___y_3508_, v_tag_3512_};
return _res;
}
}
else
{
lean_object* v___y_3513_; uint8_t v___y_3514_; 
lean_inc(v_a_3488_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_runReplaceTryOnGoal(v_a_3488_, v___y_3476_, v___y_3477_);
v___y_3513_ = _res.v0;
v___y_3514_ = _res.v1;
}
if (v___y_3514_ == 0)
{
lean_dec(v___y_3513_);
v_a_3480_ = v___x_3487_;
goto v___jp_3479_;
}
else
{
lean_dec_ref(v___x_3470_);
lean_dec_ref(v_tree_3469_);
struct lean_results_1 _res = {v___y_3513_, v___y_3514_};
return _res;
}
}
}
}
v___jp_3479_:
{
size_t v___x_3481_; size_t v___x_3482_; 
v___x_3481_ = ((size_t)1ULL);
v___x_3482_ = lean_usize_add(v_i_3474_, v___x_3481_);
v_i_3474_ = v___x_3482_;
v_b_3475_ = v_a_3480_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__1___boxed(lean_object* v_tree_3515_, lean_object* v___x_3516_, lean_object* v___x_3517_, lean_object* v_as_3518_, lean_object* v_sz_3519_, lean_object* v_i_3520_, lean_object* v_b_3521_, lean_object* v___y_3522_, lean_object* v___y_3523_, lean_object* v___y_3524_){
_start:
{
size_t v_sz_boxed_3525_; size_t v_i_boxed_3526_; lean_object* v_res_3527_; 
v_sz_boxed_3525_ = lean_unbox_usize(v_sz_3519_);
lean_dec(v_sz_3519_);
v_i_boxed_3526_ = lean_unbox_usize(v_i_3520_);
lean_dec(v_i_3520_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__1(v_tree_3515_, v___x_3516_, v___x_3517_, v_as_3518_, v_sz_boxed_3525_, v_i_boxed_3526_, v_b_3521_, v___y_3522_, v___y_3523_);
v_res_3527_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3527_, 0, _res.v0);
}
lean_dec(v___y_3523_);
lean_dec_ref(v___y_3522_);
lean_dec_ref(v_as_3518_);
lean_dec(v___x_3517_);
return v_res_3527_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__3_spec__6___closed__2(void){
_start:
{
lean_object* v___x_3532_; lean_object* v___x_3533_; 
v___x_3532_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__3_spec__6___closed__1));
v___x_3533_ = l_Lean_stringToMessageData(v___x_3532_);
return v___x_3533_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__3_spec__6(lean_object* v_stx_3534_, lean_object* v___x_3535_, lean_object* v___x_3536_, lean_object* v___x_3537_, lean_object* v___x_3538_, lean_object* v_as_3539_, size_t v_sz_3540_, size_t v_i_3541_, lean_object* v_b_3542_, lean_object* v___y_3543_, lean_object* v___y_3544_){
_start:
{
uint8_t v___x_3546_; 
v___x_3546_ = lean_usize_dec_lt(v_i_3541_, v_sz_3540_);
if (v___x_3546_ == 0)
{
uint8_t v_tag_3547_; 
lean_dec_ref(v___x_3537_);
lean_dec(v_stx_3534_);
v_tag_3547_ = 0;
struct lean_results_1 _res = {v_b_3542_, v_tag_3547_};
return _res;
}
else
{
lean_object* v___x_3548_; lean_object* v___x_3549_; lean_object* v___x_3550_; lean_object* v_a_3551_; lean_object* v___y_3552_; uint8_t v___y_3553_; 
lean_dec_ref(v_b_3542_);
v___x_3548_ = lean_box(0);
v___x_3549_ = l_Lean_inheritedTraceOptions;
v___x_3550_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__0_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2_));
v_a_3551_ = lean_array_uget_borrowed(v_as_3539_, v_i_3541_);
lean_inc(v_a_3551_);
lean_inc(v_stx_3534_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints(v_stx_3534_, v___x_3535_, v_a_3551_, v___x_3536_, v___y_3543_, v___y_3544_);
v___y_3552_ = _res.v0;
v___y_3553_ = _res.v1;
}
if (v___y_3553_ == 0)
{
lean_object* v___y_3555_; lean_object* v___y_3556_; lean_object* v___x_3567_; lean_object* v___x_3568_; lean_object* v___x_3569_; lean_object* v_scopes_3570_; lean_object* v___x_3571_; lean_object* v_opts_3572_; uint8_t v_hasTrace_3573_; 
v___x_3567_ = lean_st_ref_get(v___x_3549_);
v___x_3568_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_3569_ = lean_st_ref_get(v___y_3544_);
v_scopes_3570_ = lean_ctor_get(v___x_3569_, 2);
lean_inc(v_scopes_3570_);
lean_dec(v___x_3569_);
v___x_3571_ = l_List_head_x21___redArg(v___x_3568_, v_scopes_3570_);
lean_dec(v_scopes_3570_);
v_opts_3572_ = lean_ctor_get(v___x_3571_, 1);
lean_inc_ref(v_opts_3572_);
lean_dec(v___x_3571_);
v_hasTrace_3573_ = lean_ctor_get_uint8(v_opts_3572_, sizeof(void*)*1);
if (v_hasTrace_3573_ == 0)
{
lean_dec_ref(v_opts_3572_);
lean_dec(v___x_3567_);
v___y_3555_ = v___y_3543_;
v___y_3556_ = v___y_3544_;
goto v___jp_3554_;
}
else
{
lean_object* v___x_3574_; uint8_t v___x_3575_; 
v___x_3574_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__3);
v___x_3575_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___x_3567_, v_opts_3572_, v___x_3574_);
lean_dec_ref(v_opts_3572_);
lean_dec(v___x_3567_);
if (v___x_3575_ == 0)
{
v___y_3555_ = v___y_3543_;
v___y_3556_ = v___y_3544_;
goto v___jp_3554_;
}
else
{
lean_object* v___x_3576_; lean_object* v___x_3577_; lean_object* v___x_3578_; lean_object* v___x_3579_; lean_object* v___x_3580_; lean_object* v___x_3581_; lean_object* v___y_3582_; uint8_t v___y_3583_; 
v___x_3576_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__3_spec__6___closed__2, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__3_spec__6___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__3_spec__6___closed__2);
v___x_3577_ = lean_array_get_size(v___y_3552_);
v___x_3578_ = l_Nat_reprFast(v___x_3577_);
v___x_3579_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3579_, 0, v___x_3578_);
v___x_3580_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3580_, 0, v___x_3579_);
v___x_3581_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3581_, 0, v___x_3576_);
lean_ctor_set(v___x_3581_, 1, v___x_3580_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4(v___x_3550_, v___x_3581_, v___y_3543_, v___y_3544_);
v___y_3582_ = _res.v0;
v___y_3583_ = _res.v1;
}
if (v___y_3583_ == 0)
{
lean_dec(v___y_3582_);
v___y_3555_ = v___y_3543_;
v___y_3556_ = v___y_3544_;
goto v___jp_3554_;
}
else
{
uint8_t v_tag_3584_; 
lean_dec(v___y_3552_);
lean_dec_ref(v___x_3537_);
lean_dec(v_stx_3534_);
v_tag_3584_ = 1;
struct lean_results_1 _res = {v___y_3582_, v_tag_3584_};
return _res;
}
}
}
v___jp_3554_:
{
size_t v_sz_3557_; size_t v___x_3558_; lean_object* v___y_3559_; uint8_t v___y_3560_; 
v_sz_3557_ = lean_array_size(v___y_3552_);
v___x_3558_ = ((size_t)0ULL);
lean_inc_ref(v___x_3537_);
lean_inc(v_a_3551_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__1(v_a_3551_, v___x_3537_, v___x_3538_, v___y_3552_, v_sz_3557_, v___x_3558_, v___x_3548_, v___y_3555_, v___y_3556_);
v___y_3559_ = _res.v0;
v___y_3560_ = _res.v1;
}
lean_dec(v___y_3552_);
if (v___y_3560_ == 0)
{
lean_object* v___x_3561_; size_t v___x_3562_; size_t v___x_3563_; 
lean_dec(v___y_3559_);
v___x_3561_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__3_spec__6___closed__0));
v___x_3562_ = ((size_t)1ULL);
v___x_3563_ = lean_usize_add(v_i_3541_, v___x_3562_);
v_i_3541_ = v___x_3563_;
v_b_3542_ = v___x_3561_;
goto _start;
}
else
{
uint8_t v_tag_3566_; 
lean_dec_ref(v___x_3537_);
lean_dec(v_stx_3534_);
v_tag_3566_ = 1;
struct lean_results_1 _res = {v___y_3559_, v_tag_3566_};
return _res;
}
}
}
else
{
uint8_t v_tag_3585_; 
lean_dec_ref(v___x_3537_);
lean_dec(v_stx_3534_);
v_tag_3585_ = 1;
struct lean_results_1 _res = {v___y_3552_, v_tag_3585_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__3_spec__6___boxed(lean_object* v_stx_3586_, lean_object* v___x_3587_, lean_object* v___x_3588_, lean_object* v___x_3589_, lean_object* v___x_3590_, lean_object* v_as_3591_, lean_object* v_sz_3592_, lean_object* v_i_3593_, lean_object* v_b_3594_, lean_object* v___y_3595_, lean_object* v___y_3596_, lean_object* v___y_3597_){
_start:
{
size_t v_sz_boxed_3598_; size_t v_i_boxed_3599_; lean_object* v_res_3600_; 
v_sz_boxed_3598_ = lean_unbox_usize(v_sz_3592_);
lean_dec(v_sz_3592_);
v_i_boxed_3599_ = lean_unbox_usize(v_i_3593_);
lean_dec(v_i_3593_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__3_spec__6(v_stx_3586_, v___x_3587_, v___x_3588_, v___x_3589_, v___x_3590_, v_as_3591_, v_sz_boxed_3598_, v_i_boxed_3599_, v_b_3594_, v___y_3595_, v___y_3596_);
v_res_3600_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3600_, 0, _res.v0);
}
lean_dec(v___y_3596_);
lean_dec_ref(v___y_3595_);
lean_dec_ref(v_as_3591_);
lean_dec(v___x_3590_);
lean_dec_ref(v___x_3588_);
lean_dec_ref(v___x_3587_);
return v_res_3600_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__3(lean_object* v_stx_3601_, lean_object* v___x_3602_, lean_object* v___x_3603_, lean_object* v___x_3604_, lean_object* v___x_3605_, lean_object* v_as_3606_, size_t v_sz_3607_, size_t v_i_3608_, lean_object* v_b_3609_, lean_object* v___y_3610_, lean_object* v___y_3611_){
_start:
{
uint8_t v___x_3613_; 
v___x_3613_ = lean_usize_dec_lt(v_i_3608_, v_sz_3607_);
if (v___x_3613_ == 0)
{
uint8_t v_tag_3614_; 
lean_dec_ref(v___x_3604_);
lean_dec(v_stx_3601_);
v_tag_3614_ = 0;
struct lean_results_1 _res = {v_b_3609_, v_tag_3614_};
return _res;
}
else
{
lean_object* v___x_3615_; lean_object* v___x_3616_; lean_object* v___x_3617_; lean_object* v_a_3618_; lean_object* v___y_3619_; uint8_t v___y_3620_; 
lean_dec_ref(v_b_3609_);
v___x_3615_ = lean_box(0);
v___x_3616_ = l_Lean_inheritedTraceOptions;
v___x_3617_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__0_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2_));
v_a_3618_ = lean_array_uget_borrowed(v_as_3606_, v_i_3608_);
lean_inc(v_a_3618_);
lean_inc(v_stx_3601_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints(v_stx_3601_, v___x_3602_, v_a_3618_, v___x_3603_, v___y_3610_, v___y_3611_);
v___y_3619_ = _res.v0;
v___y_3620_ = _res.v1;
}
if (v___y_3620_ == 0)
{
lean_object* v___y_3622_; lean_object* v___y_3623_; lean_object* v___x_3634_; lean_object* v___x_3635_; lean_object* v___x_3636_; lean_object* v_scopes_3637_; lean_object* v___x_3638_; lean_object* v_opts_3639_; uint8_t v_hasTrace_3640_; 
v___x_3634_ = lean_st_ref_get(v___x_3616_);
v___x_3635_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_3636_ = lean_st_ref_get(v___y_3611_);
v_scopes_3637_ = lean_ctor_get(v___x_3636_, 2);
lean_inc(v_scopes_3637_);
lean_dec(v___x_3636_);
v___x_3638_ = l_List_head_x21___redArg(v___x_3635_, v_scopes_3637_);
lean_dec(v_scopes_3637_);
v_opts_3639_ = lean_ctor_get(v___x_3638_, 1);
lean_inc_ref(v_opts_3639_);
lean_dec(v___x_3638_);
v_hasTrace_3640_ = lean_ctor_get_uint8(v_opts_3639_, sizeof(void*)*1);
if (v_hasTrace_3640_ == 0)
{
lean_dec_ref(v_opts_3639_);
lean_dec(v___x_3634_);
v___y_3622_ = v___y_3610_;
v___y_3623_ = v___y_3611_;
goto v___jp_3621_;
}
else
{
lean_object* v___x_3641_; uint8_t v___x_3642_; 
v___x_3641_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__3);
v___x_3642_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___x_3634_, v_opts_3639_, v___x_3641_);
lean_dec_ref(v_opts_3639_);
lean_dec(v___x_3634_);
if (v___x_3642_ == 0)
{
v___y_3622_ = v___y_3610_;
v___y_3623_ = v___y_3611_;
goto v___jp_3621_;
}
else
{
lean_object* v___x_3643_; lean_object* v___x_3644_; lean_object* v___x_3645_; lean_object* v___x_3646_; lean_object* v___x_3647_; lean_object* v___x_3648_; lean_object* v___y_3649_; uint8_t v___y_3650_; 
v___x_3643_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__3_spec__6___closed__2, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__3_spec__6___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__3_spec__6___closed__2);
v___x_3644_ = lean_array_get_size(v___y_3619_);
v___x_3645_ = l_Nat_reprFast(v___x_3644_);
v___x_3646_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3646_, 0, v___x_3645_);
v___x_3647_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3647_, 0, v___x_3646_);
v___x_3648_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3648_, 0, v___x_3643_);
lean_ctor_set(v___x_3648_, 1, v___x_3647_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4(v___x_3617_, v___x_3648_, v___y_3610_, v___y_3611_);
v___y_3649_ = _res.v0;
v___y_3650_ = _res.v1;
}
if (v___y_3650_ == 0)
{
lean_dec(v___y_3649_);
v___y_3622_ = v___y_3610_;
v___y_3623_ = v___y_3611_;
goto v___jp_3621_;
}
else
{
uint8_t v_tag_3651_; 
lean_dec(v___y_3619_);
lean_dec_ref(v___x_3604_);
lean_dec(v_stx_3601_);
v_tag_3651_ = 1;
struct lean_results_1 _res = {v___y_3649_, v_tag_3651_};
return _res;
}
}
}
v___jp_3621_:
{
size_t v_sz_3624_; size_t v___x_3625_; lean_object* v___y_3626_; uint8_t v___y_3627_; 
v_sz_3624_ = lean_array_size(v___y_3619_);
v___x_3625_ = ((size_t)0ULL);
lean_inc_ref(v___x_3604_);
lean_inc(v_a_3618_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__1(v_a_3618_, v___x_3604_, v___x_3605_, v___y_3619_, v_sz_3624_, v___x_3625_, v___x_3615_, v___y_3622_, v___y_3623_);
v___y_3626_ = _res.v0;
v___y_3627_ = _res.v1;
}
lean_dec(v___y_3619_);
if (v___y_3627_ == 0)
{
lean_object* v___x_3628_; size_t v___x_3629_; size_t v___x_3630_; 
lean_dec(v___y_3626_);
v___x_3628_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__3_spec__6___closed__0));
v___x_3629_ = ((size_t)1ULL);
v___x_3630_ = lean_usize_add(v_i_3608_, v___x_3629_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__3_spec__6(v_stx_3601_, v___x_3602_, v___x_3603_, v___x_3604_, v___x_3605_, v_as_3606_, v_sz_3607_, v___x_3630_, v___x_3628_, v___y_3610_, v___y_3611_);
}
else
{
uint8_t v_tag_3633_; 
lean_dec_ref(v___x_3604_);
lean_dec(v_stx_3601_);
v_tag_3633_ = 1;
struct lean_results_1 _res = {v___y_3626_, v_tag_3633_};
return _res;
}
}
}
else
{
uint8_t v_tag_3652_; 
lean_dec_ref(v___x_3604_);
lean_dec(v_stx_3601_);
v_tag_3652_ = 1;
struct lean_results_1 _res = {v___y_3619_, v_tag_3652_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__3___boxed(lean_object* v_stx_3653_, lean_object* v___x_3654_, lean_object* v___x_3655_, lean_object* v___x_3656_, lean_object* v___x_3657_, lean_object* v_as_3658_, lean_object* v_sz_3659_, lean_object* v_i_3660_, lean_object* v_b_3661_, lean_object* v___y_3662_, lean_object* v___y_3663_, lean_object* v___y_3664_){
_start:
{
size_t v_sz_boxed_3665_; size_t v_i_boxed_3666_; lean_object* v_res_3667_; 
v_sz_boxed_3665_ = lean_unbox_usize(v_sz_3659_);
lean_dec(v_sz_3659_);
v_i_boxed_3666_ = lean_unbox_usize(v_i_3660_);
lean_dec(v_i_3660_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__3(v_stx_3653_, v___x_3654_, v___x_3655_, v___x_3656_, v___x_3657_, v_as_3658_, v_sz_boxed_3665_, v_i_boxed_3666_, v_b_3661_, v___y_3662_, v___y_3663_);
v_res_3667_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3667_, 0, _res.v0);
}
lean_dec(v___y_3663_);
lean_dec_ref(v___y_3662_);
lean_dec_ref(v_as_3658_);
lean_dec(v___x_3657_);
lean_dec_ref(v___x_3655_);
lean_dec_ref(v___x_3654_);
return v_res_3667_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__2_spec__4_spec__5(lean_object* v_stx_3671_, lean_object* v___x_3672_, lean_object* v___x_3673_, lean_object* v___x_3674_, lean_object* v___x_3675_, lean_object* v_as_3676_, size_t v_sz_3677_, size_t v_i_3678_, lean_object* v_b_3679_, lean_object* v___y_3680_, lean_object* v___y_3681_){
_start:
{
uint8_t v___x_3683_; 
v___x_3683_ = lean_usize_dec_lt(v_i_3678_, v_sz_3677_);
if (v___x_3683_ == 0)
{
uint8_t v_tag_3684_; 
lean_dec_ref(v___x_3674_);
lean_dec(v_stx_3671_);
v_tag_3684_ = 0;
struct lean_results_1 _res = {v_b_3679_, v_tag_3684_};
return _res;
}
else
{
lean_object* v___x_3685_; lean_object* v___x_3686_; lean_object* v___x_3687_; lean_object* v_a_3688_; lean_object* v___y_3689_; uint8_t v___y_3690_; 
lean_dec_ref(v_b_3679_);
v___x_3685_ = lean_box(0);
v___x_3686_ = l_Lean_inheritedTraceOptions;
v___x_3687_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__0_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2_));
v_a_3688_ = lean_array_uget_borrowed(v_as_3676_, v_i_3678_);
lean_inc(v_a_3688_);
lean_inc(v_stx_3671_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints(v_stx_3671_, v___x_3672_, v_a_3688_, v___x_3673_, v___y_3680_, v___y_3681_);
v___y_3689_ = _res.v0;
v___y_3690_ = _res.v1;
}
if (v___y_3690_ == 0)
{
lean_object* v___y_3692_; lean_object* v___y_3693_; lean_object* v___x_3704_; lean_object* v___x_3705_; lean_object* v___x_3706_; lean_object* v_scopes_3707_; lean_object* v___x_3708_; lean_object* v_opts_3709_; uint8_t v_hasTrace_3710_; 
v___x_3704_ = lean_st_ref_get(v___x_3686_);
v___x_3705_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_3706_ = lean_st_ref_get(v___y_3681_);
v_scopes_3707_ = lean_ctor_get(v___x_3706_, 2);
lean_inc(v_scopes_3707_);
lean_dec(v___x_3706_);
v___x_3708_ = l_List_head_x21___redArg(v___x_3705_, v_scopes_3707_);
lean_dec(v_scopes_3707_);
v_opts_3709_ = lean_ctor_get(v___x_3708_, 1);
lean_inc_ref(v_opts_3709_);
lean_dec(v___x_3708_);
v_hasTrace_3710_ = lean_ctor_get_uint8(v_opts_3709_, sizeof(void*)*1);
if (v_hasTrace_3710_ == 0)
{
lean_dec_ref(v_opts_3709_);
lean_dec(v___x_3704_);
v___y_3692_ = v___y_3680_;
v___y_3693_ = v___y_3681_;
goto v___jp_3691_;
}
else
{
lean_object* v___x_3711_; uint8_t v___x_3712_; 
v___x_3711_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__3);
v___x_3712_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___x_3704_, v_opts_3709_, v___x_3711_);
lean_dec_ref(v_opts_3709_);
lean_dec(v___x_3704_);
if (v___x_3712_ == 0)
{
v___y_3692_ = v___y_3680_;
v___y_3693_ = v___y_3681_;
goto v___jp_3691_;
}
else
{
lean_object* v___x_3713_; lean_object* v___x_3714_; lean_object* v___x_3715_; lean_object* v___x_3716_; lean_object* v___x_3717_; lean_object* v___x_3718_; lean_object* v___y_3719_; uint8_t v___y_3720_; 
v___x_3713_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__3_spec__6___closed__2, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__3_spec__6___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__3_spec__6___closed__2);
v___x_3714_ = lean_array_get_size(v___y_3689_);
v___x_3715_ = l_Nat_reprFast(v___x_3714_);
v___x_3716_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3716_, 0, v___x_3715_);
v___x_3717_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3717_, 0, v___x_3716_);
v___x_3718_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3718_, 0, v___x_3713_);
lean_ctor_set(v___x_3718_, 1, v___x_3717_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4(v___x_3687_, v___x_3718_, v___y_3680_, v___y_3681_);
v___y_3719_ = _res.v0;
v___y_3720_ = _res.v1;
}
if (v___y_3720_ == 0)
{
lean_dec(v___y_3719_);
v___y_3692_ = v___y_3680_;
v___y_3693_ = v___y_3681_;
goto v___jp_3691_;
}
else
{
uint8_t v_tag_3721_; 
lean_dec(v___y_3689_);
lean_dec_ref(v___x_3674_);
lean_dec(v_stx_3671_);
v_tag_3721_ = 1;
struct lean_results_1 _res = {v___y_3719_, v_tag_3721_};
return _res;
}
}
}
v___jp_3691_:
{
size_t v_sz_3694_; size_t v___x_3695_; lean_object* v___y_3696_; uint8_t v___y_3697_; 
v_sz_3694_ = lean_array_size(v___y_3689_);
v___x_3695_ = ((size_t)0ULL);
lean_inc_ref(v___x_3674_);
lean_inc(v_a_3688_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__1(v_a_3688_, v___x_3674_, v___x_3675_, v___y_3689_, v_sz_3694_, v___x_3695_, v___x_3685_, v___y_3692_, v___y_3693_);
v___y_3696_ = _res.v0;
v___y_3697_ = _res.v1;
}
lean_dec(v___y_3689_);
if (v___y_3697_ == 0)
{
lean_object* v___x_3698_; size_t v___x_3699_; size_t v___x_3700_; 
lean_dec(v___y_3696_);
v___x_3698_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__2_spec__4_spec__5___closed__0));
v___x_3699_ = ((size_t)1ULL);
v___x_3700_ = lean_usize_add(v_i_3678_, v___x_3699_);
v_i_3678_ = v___x_3700_;
v_b_3679_ = v___x_3698_;
goto _start;
}
else
{
uint8_t v_tag_3703_; 
lean_dec_ref(v___x_3674_);
lean_dec(v_stx_3671_);
v_tag_3703_ = 1;
struct lean_results_1 _res = {v___y_3696_, v_tag_3703_};
return _res;
}
}
}
else
{
uint8_t v_tag_3722_; 
lean_dec_ref(v___x_3674_);
lean_dec(v_stx_3671_);
v_tag_3722_ = 1;
struct lean_results_1 _res = {v___y_3689_, v_tag_3722_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__2_spec__4_spec__5___boxed(lean_object* v_stx_3723_, lean_object* v___x_3724_, lean_object* v___x_3725_, lean_object* v___x_3726_, lean_object* v___x_3727_, lean_object* v_as_3728_, lean_object* v_sz_3729_, lean_object* v_i_3730_, lean_object* v_b_3731_, lean_object* v___y_3732_, lean_object* v___y_3733_, lean_object* v___y_3734_){
_start:
{
size_t v_sz_boxed_3735_; size_t v_i_boxed_3736_; lean_object* v_res_3737_; 
v_sz_boxed_3735_ = lean_unbox_usize(v_sz_3729_);
lean_dec(v_sz_3729_);
v_i_boxed_3736_ = lean_unbox_usize(v_i_3730_);
lean_dec(v_i_3730_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__2_spec__4_spec__5(v_stx_3723_, v___x_3724_, v___x_3725_, v___x_3726_, v___x_3727_, v_as_3728_, v_sz_boxed_3735_, v_i_boxed_3736_, v_b_3731_, v___y_3732_, v___y_3733_);
v_res_3737_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3737_, 0, _res.v0);
}
lean_dec(v___y_3733_);
lean_dec_ref(v___y_3732_);
lean_dec_ref(v_as_3728_);
lean_dec(v___x_3727_);
lean_dec_ref(v___x_3725_);
lean_dec_ref(v___x_3724_);
return v_res_3737_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__2_spec__4(lean_object* v_stx_3738_, lean_object* v___x_3739_, lean_object* v___x_3740_, lean_object* v___x_3741_, lean_object* v___x_3742_, lean_object* v_as_3743_, size_t v_sz_3744_, size_t v_i_3745_, lean_object* v_b_3746_, lean_object* v___y_3747_, lean_object* v___y_3748_){
_start:
{
uint8_t v___x_3750_; 
v___x_3750_ = lean_usize_dec_lt(v_i_3745_, v_sz_3744_);
if (v___x_3750_ == 0)
{
uint8_t v_tag_3751_; 
lean_dec_ref(v___x_3741_);
lean_dec(v_stx_3738_);
v_tag_3751_ = 0;
struct lean_results_1 _res = {v_b_3746_, v_tag_3751_};
return _res;
}
else
{
lean_object* v___x_3752_; lean_object* v___x_3753_; lean_object* v___x_3754_; lean_object* v_a_3755_; lean_object* v___y_3756_; uint8_t v___y_3757_; 
lean_dec_ref(v_b_3746_);
v___x_3752_ = lean_box(0);
v___x_3753_ = l_Lean_inheritedTraceOptions;
v___x_3754_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__0_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2_));
v_a_3755_ = lean_array_uget_borrowed(v_as_3743_, v_i_3745_);
lean_inc(v_a_3755_);
lean_inc(v_stx_3738_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints(v_stx_3738_, v___x_3739_, v_a_3755_, v___x_3740_, v___y_3747_, v___y_3748_);
v___y_3756_ = _res.v0;
v___y_3757_ = _res.v1;
}
if (v___y_3757_ == 0)
{
lean_object* v___y_3759_; lean_object* v___y_3760_; lean_object* v___x_3771_; lean_object* v___x_3772_; lean_object* v___x_3773_; lean_object* v_scopes_3774_; lean_object* v___x_3775_; lean_object* v_opts_3776_; uint8_t v_hasTrace_3777_; 
v___x_3771_ = lean_st_ref_get(v___x_3753_);
v___x_3772_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_3773_ = lean_st_ref_get(v___y_3748_);
v_scopes_3774_ = lean_ctor_get(v___x_3773_, 2);
lean_inc(v_scopes_3774_);
lean_dec(v___x_3773_);
v___x_3775_ = l_List_head_x21___redArg(v___x_3772_, v_scopes_3774_);
lean_dec(v_scopes_3774_);
v_opts_3776_ = lean_ctor_get(v___x_3775_, 1);
lean_inc_ref(v_opts_3776_);
lean_dec(v___x_3775_);
v_hasTrace_3777_ = lean_ctor_get_uint8(v_opts_3776_, sizeof(void*)*1);
if (v_hasTrace_3777_ == 0)
{
lean_dec_ref(v_opts_3776_);
lean_dec(v___x_3771_);
v___y_3759_ = v___y_3747_;
v___y_3760_ = v___y_3748_;
goto v___jp_3758_;
}
else
{
lean_object* v___x_3778_; uint8_t v___x_3779_; 
v___x_3778_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__3);
v___x_3779_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___x_3771_, v_opts_3776_, v___x_3778_);
lean_dec_ref(v_opts_3776_);
lean_dec(v___x_3771_);
if (v___x_3779_ == 0)
{
v___y_3759_ = v___y_3747_;
v___y_3760_ = v___y_3748_;
goto v___jp_3758_;
}
else
{
lean_object* v___x_3780_; lean_object* v___x_3781_; lean_object* v___x_3782_; lean_object* v___x_3783_; lean_object* v___x_3784_; lean_object* v___x_3785_; lean_object* v___y_3786_; uint8_t v___y_3787_; 
v___x_3780_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__3_spec__6___closed__2, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__3_spec__6___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__3_spec__6___closed__2);
v___x_3781_ = lean_array_get_size(v___y_3756_);
v___x_3782_ = l_Nat_reprFast(v___x_3781_);
v___x_3783_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3783_, 0, v___x_3782_);
v___x_3784_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3784_, 0, v___x_3783_);
v___x_3785_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3785_, 0, v___x_3780_);
lean_ctor_set(v___x_3785_, 1, v___x_3784_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4(v___x_3754_, v___x_3785_, v___y_3747_, v___y_3748_);
v___y_3786_ = _res.v0;
v___y_3787_ = _res.v1;
}
if (v___y_3787_ == 0)
{
lean_dec(v___y_3786_);
v___y_3759_ = v___y_3747_;
v___y_3760_ = v___y_3748_;
goto v___jp_3758_;
}
else
{
uint8_t v_tag_3788_; 
lean_dec(v___y_3756_);
lean_dec_ref(v___x_3741_);
lean_dec(v_stx_3738_);
v_tag_3788_ = 1;
struct lean_results_1 _res = {v___y_3786_, v_tag_3788_};
return _res;
}
}
}
v___jp_3758_:
{
size_t v_sz_3761_; size_t v___x_3762_; lean_object* v___y_3763_; uint8_t v___y_3764_; 
v_sz_3761_ = lean_array_size(v___y_3756_);
v___x_3762_ = ((size_t)0ULL);
lean_inc_ref(v___x_3741_);
lean_inc(v_a_3755_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__1(v_a_3755_, v___x_3741_, v___x_3742_, v___y_3756_, v_sz_3761_, v___x_3762_, v___x_3752_, v___y_3759_, v___y_3760_);
v___y_3763_ = _res.v0;
v___y_3764_ = _res.v1;
}
lean_dec(v___y_3756_);
if (v___y_3764_ == 0)
{
lean_object* v___x_3765_; size_t v___x_3766_; size_t v___x_3767_; 
lean_dec(v___y_3763_);
v___x_3765_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__2_spec__4_spec__5___closed__0));
v___x_3766_ = ((size_t)1ULL);
v___x_3767_ = lean_usize_add(v_i_3745_, v___x_3766_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__2_spec__4_spec__5(v_stx_3738_, v___x_3739_, v___x_3740_, v___x_3741_, v___x_3742_, v_as_3743_, v_sz_3744_, v___x_3767_, v___x_3765_, v___y_3747_, v___y_3748_);
}
else
{
uint8_t v_tag_3770_; 
lean_dec_ref(v___x_3741_);
lean_dec(v_stx_3738_);
v_tag_3770_ = 1;
struct lean_results_1 _res = {v___y_3763_, v_tag_3770_};
return _res;
}
}
}
else
{
uint8_t v_tag_3789_; 
lean_dec_ref(v___x_3741_);
lean_dec(v_stx_3738_);
v_tag_3789_ = 1;
struct lean_results_1 _res = {v___y_3756_, v_tag_3789_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__2_spec__4___boxed(lean_object* v_stx_3790_, lean_object* v___x_3791_, lean_object* v___x_3792_, lean_object* v___x_3793_, lean_object* v___x_3794_, lean_object* v_as_3795_, lean_object* v_sz_3796_, lean_object* v_i_3797_, lean_object* v_b_3798_, lean_object* v___y_3799_, lean_object* v___y_3800_, lean_object* v___y_3801_){
_start:
{
size_t v_sz_boxed_3802_; size_t v_i_boxed_3803_; lean_object* v_res_3804_; 
v_sz_boxed_3802_ = lean_unbox_usize(v_sz_3796_);
lean_dec(v_sz_3796_);
v_i_boxed_3803_ = lean_unbox_usize(v_i_3797_);
lean_dec(v_i_3797_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__2_spec__4(v_stx_3790_, v___x_3791_, v___x_3792_, v___x_3793_, v___x_3794_, v_as_3795_, v_sz_boxed_3802_, v_i_boxed_3803_, v_b_3798_, v___y_3799_, v___y_3800_);
v_res_3804_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3804_, 0, _res.v0);
}
lean_dec(v___y_3800_);
lean_dec_ref(v___y_3799_);
lean_dec_ref(v_as_3795_);
lean_dec(v___x_3794_);
lean_dec_ref(v___x_3792_);
lean_dec_ref(v___x_3791_);
return v_res_3804_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__2(lean_object* v_init_3805_, lean_object* v_stx_3806_, lean_object* v___x_3807_, lean_object* v___x_3808_, lean_object* v___x_3809_, lean_object* v___x_3810_, lean_object* v_n_3811_, lean_object* v_b_3812_, lean_object* v___y_3813_, lean_object* v___y_3814_){
_start:
{
if (lean_ptr_tag(v_n_3811_) == 0)
{
lean_object* v_cs_3816_; lean_object* v___x_3817_; lean_object* v___x_3818_; size_t v_sz_3819_; size_t v___x_3820_; lean_object* v___y_3821_; uint8_t v___y_3822_; 
v_cs_3816_ = lean_ctor_get(v_n_3811_, 0);
v___x_3817_ = lean_box(0);
v___x_3818_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3818_, 0, v___x_3817_);
lean_ctor_set(v___x_3818_, 1, v_b_3812_);
v_sz_3819_ = lean_array_size(v_cs_3816_);
v___x_3820_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__2_spec__3(v_init_3805_, v_stx_3806_, v___x_3807_, v___x_3808_, v___x_3809_, v___x_3810_, v_cs_3816_, v_sz_3819_, v___x_3820_, v___x_3818_, v___y_3813_, v___y_3814_);
v___y_3821_ = _res.v0;
v___y_3822_ = _res.v1;
}
if (v___y_3822_ == 0)
{
lean_object* v_fst_3823_; 
v_fst_3823_ = lean_ctor_get(v___y_3821_, 0);
if (!lean_is_scalar(v_fst_3823_))
{
lean_object* v_val_3827_; uint8_t v_tag_3828_; 
lean_inc_ref(v_fst_3823_);
lean_dec(v___y_3821_);
v_val_3827_ = lean_ctor_get(v_fst_3823_, 0);
lean_inc(v_val_3827_);
lean_dec_ref_known(v_fst_3823_, 1);
v_tag_3828_ = 0;
struct lean_results_1 _res = {v_val_3827_, v_tag_3828_};
return _res;
}
else
{
lean_object* v_snd_3824_; lean_object* v___x_3825_; uint8_t v_tag_3826_; 
v_snd_3824_ = lean_ctor_get(v___y_3821_, 1);
lean_inc(v_snd_3824_);
lean_dec(v___y_3821_);
v___x_3825_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3825_, 0, v_snd_3824_);
v_tag_3826_ = 0;
struct lean_results_1 _res = {v___x_3825_, v_tag_3826_};
return _res;
}
}
else
{
uint8_t v_tag_3829_; 
v_tag_3829_ = 1;
struct lean_results_1 _res = {v___y_3821_, v_tag_3829_};
return _res;
}
}
else
{
lean_object* v_vs_3830_; lean_object* v___x_3831_; lean_object* v___x_3832_; size_t v_sz_3833_; size_t v___x_3834_; lean_object* v___y_3835_; uint8_t v___y_3836_; 
v_vs_3830_ = lean_ctor_get(v_n_3811_, 0);
v___x_3831_ = lean_box(0);
v___x_3832_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3832_, 0, v___x_3831_);
lean_ctor_set(v___x_3832_, 1, v_b_3812_);
v_sz_3833_ = lean_array_size(v_vs_3830_);
v___x_3834_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__2_spec__4(v_stx_3806_, v___x_3807_, v___x_3808_, v___x_3809_, v___x_3810_, v_vs_3830_, v_sz_3833_, v___x_3834_, v___x_3832_, v___y_3813_, v___y_3814_);
v___y_3835_ = _res.v0;
v___y_3836_ = _res.v1;
}
if (v___y_3836_ == 0)
{
lean_object* v_fst_3837_; 
v_fst_3837_ = lean_ctor_get(v___y_3835_, 0);
if (!lean_is_scalar(v_fst_3837_))
{
lean_object* v_val_3841_; uint8_t v_tag_3842_; 
lean_inc_ref(v_fst_3837_);
lean_dec(v___y_3835_);
v_val_3841_ = lean_ctor_get(v_fst_3837_, 0);
lean_inc(v_val_3841_);
lean_dec_ref_known(v_fst_3837_, 1);
v_tag_3842_ = 0;
struct lean_results_1 _res = {v_val_3841_, v_tag_3842_};
return _res;
}
else
{
lean_object* v_snd_3838_; lean_object* v___x_3839_; uint8_t v_tag_3840_; 
v_snd_3838_ = lean_ctor_get(v___y_3835_, 1);
lean_inc(v_snd_3838_);
lean_dec(v___y_3835_);
v___x_3839_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3839_, 0, v_snd_3838_);
v_tag_3840_ = 0;
struct lean_results_1 _res = {v___x_3839_, v_tag_3840_};
return _res;
}
}
else
{
uint8_t v_tag_3843_; 
v_tag_3843_ = 1;
struct lean_results_1 _res = {v___y_3835_, v_tag_3843_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__2_spec__3(lean_object* v_init_3844_, lean_object* v_stx_3845_, lean_object* v___x_3846_, lean_object* v___x_3847_, lean_object* v___x_3848_, lean_object* v___x_3849_, lean_object* v_as_3850_, size_t v_sz_3851_, size_t v_i_3852_, lean_object* v_b_3853_, lean_object* v___y_3854_, lean_object* v___y_3855_){
_start:
{
uint8_t v___x_3857_; 
v___x_3857_ = lean_usize_dec_lt(v_i_3852_, v_sz_3851_);
if (v___x_3857_ == 0)
{
uint8_t v_tag_3858_; 
lean_dec_ref(v___x_3848_);
lean_dec(v_stx_3845_);
v_tag_3858_ = 0;
struct lean_results_1 _res = {v_b_3853_, v_tag_3858_};
return _res;
}
else
{
lean_object* v_snd_3859_; lean_object* v___x_3861_; uint8_t v_isShared_3862_; uint8_t v_isSharedCheck_3881_; 
v_snd_3859_ = lean_ctor_get(v_b_3853_, 1);
v_isSharedCheck_3881_ = !lean_is_exclusive(v_b_3853_);
if (v_isSharedCheck_3881_ == 0)
{
lean_object* v_unused_3882_; 
v_unused_3882_ = lean_ctor_get(v_b_3853_, 0);
lean_dec(v_unused_3882_);
v___x_3861_ = v_b_3853_;
v_isShared_3862_ = v_isSharedCheck_3881_;
goto v_resetjp_3860_;
}
else
{
lean_inc(v_snd_3859_);
lean_dec(v_b_3853_);
v___x_3861_ = lean_box(0);
v_isShared_3862_ = v_isSharedCheck_3881_;
goto v_resetjp_3860_;
}
v_resetjp_3860_:
{
lean_object* v___x_3863_; lean_object* v_a_3864_; lean_object* v___y_3865_; uint8_t v___y_3866_; 
v___x_3863_ = lean_box(0);
v_a_3864_ = lean_array_uget_borrowed(v_as_3850_, v_i_3852_);
lean_inc(v_snd_3859_);
lean_inc_ref(v___x_3848_);
lean_inc(v_stx_3845_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__2(v_init_3844_, v_stx_3845_, v___x_3846_, v___x_3847_, v___x_3848_, v___x_3849_, v_a_3864_, v_snd_3859_, v___y_3854_, v___y_3855_);
v___y_3865_ = _res.v0;
v___y_3866_ = _res.v1;
}
if (v___y_3866_ == 0)
{
if (lean_obj_tag(v___y_3865_) == 0)
{
lean_object* v___x_3867_; lean_object* v___x_3869_; 
lean_dec_ref(v___x_3848_);
lean_dec(v_stx_3845_);
v___x_3867_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3867_, 0, v___y_3865_);
if (v_isShared_3862_ == 0)
{
lean_ctor_set(v___x_3861_, 0, v___x_3867_);
v___x_3869_ = v___x_3861_;
goto v_reusejp_3868_;
}
else
{
lean_object* v_reuseFailAlloc_3871_; 
v_reuseFailAlloc_3871_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3871_, 0, v___x_3867_);
lean_ctor_set(v_reuseFailAlloc_3871_, 1, v_snd_3859_);
v___x_3869_ = v_reuseFailAlloc_3871_;
goto v_reusejp_3868_;
}
v_reusejp_3868_:
{
uint8_t v_tag_3870_; 
v_tag_3870_ = 0;
struct lean_results_1 _res = {v___x_3869_, v_tag_3870_};
return _res;
}
}
else
{
lean_object* v_a_3872_; lean_object* v___x_3874_; 
lean_dec(v_snd_3859_);
v_a_3872_ = lean_ctor_get(v___y_3865_, 0);
lean_inc(v_a_3872_);
lean_dec_ref_known(v___y_3865_, 1);
if (v_isShared_3862_ == 0)
{
lean_ctor_set(v___x_3861_, 1, v_a_3872_);
lean_ctor_set(v___x_3861_, 0, v___x_3863_);
v___x_3874_ = v___x_3861_;
goto v_reusejp_3873_;
}
else
{
lean_object* v_reuseFailAlloc_3879_; 
v_reuseFailAlloc_3879_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3879_, 0, v___x_3863_);
lean_ctor_set(v_reuseFailAlloc_3879_, 1, v_a_3872_);
v___x_3874_ = v_reuseFailAlloc_3879_;
goto v_reusejp_3873_;
}
v_reusejp_3873_:
{
size_t v___x_3875_; size_t v___x_3876_; 
v___x_3875_ = ((size_t)1ULL);
v___x_3876_ = lean_usize_add(v_i_3852_, v___x_3875_);
v_i_3852_ = v___x_3876_;
v_b_3853_ = v___x_3874_;
goto _start;
}
}
}
else
{
uint8_t v_tag_3880_; 
lean_del_object(v___x_3861_);
lean_dec(v_snd_3859_);
lean_dec_ref(v___x_3848_);
lean_dec(v_stx_3845_);
v_tag_3880_ = 1;
struct lean_results_1 _res = {v___y_3865_, v_tag_3880_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__2_spec__3___boxed(lean_object* v_init_3883_, lean_object* v_stx_3884_, lean_object* v___x_3885_, lean_object* v___x_3886_, lean_object* v___x_3887_, lean_object* v___x_3888_, lean_object* v_as_3889_, lean_object* v_sz_3890_, lean_object* v_i_3891_, lean_object* v_b_3892_, lean_object* v___y_3893_, lean_object* v___y_3894_, lean_object* v___y_3895_){
_start:
{
size_t v_sz_boxed_3896_; size_t v_i_boxed_3897_; lean_object* v_res_3898_; 
v_sz_boxed_3896_ = lean_unbox_usize(v_sz_3890_);
lean_dec(v_sz_3890_);
v_i_boxed_3897_ = lean_unbox_usize(v_i_3891_);
lean_dec(v_i_3891_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__2_spec__3(v_init_3883_, v_stx_3884_, v___x_3885_, v___x_3886_, v___x_3887_, v___x_3888_, v_as_3889_, v_sz_boxed_3896_, v_i_boxed_3897_, v_b_3892_, v___y_3893_, v___y_3894_);
v_res_3898_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3898_, 0, _res.v0);
}
lean_dec(v___y_3894_);
lean_dec_ref(v___y_3893_);
lean_dec_ref(v_as_3889_);
lean_dec(v___x_3888_);
lean_dec_ref(v___x_3886_);
lean_dec_ref(v___x_3885_);
return v_res_3898_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__2___boxed(lean_object* v_init_3899_, lean_object* v_stx_3900_, lean_object* v___x_3901_, lean_object* v___x_3902_, lean_object* v___x_3903_, lean_object* v___x_3904_, lean_object* v_n_3905_, lean_object* v_b_3906_, lean_object* v___y_3907_, lean_object* v___y_3908_, lean_object* v___y_3909_){
_start:
{
lean_object* v_res_3910_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__2(v_init_3899_, v_stx_3900_, v___x_3901_, v___x_3902_, v___x_3903_, v___x_3904_, v_n_3905_, v_b_3906_, v___y_3907_, v___y_3908_);
v_res_3910_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3910_, 0, _res.v0);
}
lean_dec(v___y_3908_);
lean_dec_ref(v___y_3907_);
lean_dec_ref(v_n_3905_);
lean_dec(v___x_3904_);
lean_dec_ref(v___x_3902_);
lean_dec_ref(v___x_3901_);
return v_res_3910_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2(lean_object* v___x_3911_, lean_object* v___x_3912_, lean_object* v_stx_3913_, lean_object* v___x_3914_, lean_object* v___x_3915_, lean_object* v_t_3916_, lean_object* v_init_3917_, lean_object* v___y_3918_, lean_object* v___y_3919_){
_start:
{
lean_object* v_root_3921_; lean_object* v_tail_3922_; lean_object* v___y_3923_; uint8_t v___y_3924_; 
v_root_3921_ = lean_ctor_get(v_t_3916_, 0);
v_tail_3922_ = lean_ctor_get(v_t_3916_, 1);
lean_inc_ref(v___x_3911_);
lean_inc(v_stx_3913_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__2(v_init_3917_, v_stx_3913_, v___x_3914_, v___x_3915_, v___x_3911_, v___x_3912_, v_root_3921_, v_init_3917_, v___y_3918_, v___y_3919_);
v___y_3923_ = _res.v0;
v___y_3924_ = _res.v1;
}
if (v___y_3924_ == 0)
{
if (lean_obj_tag(v___y_3923_) == 0)
{
lean_object* v_a_3925_; uint8_t v_tag_3926_; 
lean_dec(v_stx_3913_);
lean_dec_ref(v___x_3911_);
v_a_3925_ = lean_ctor_get(v___y_3923_, 0);
lean_inc(v_a_3925_);
lean_dec_ref_known(v___y_3923_, 1);
v_tag_3926_ = 0;
struct lean_results_1 _res = {v_a_3925_, v_tag_3926_};
return _res;
}
else
{
lean_object* v_a_3927_; lean_object* v___x_3928_; lean_object* v___x_3929_; size_t v_sz_3930_; size_t v___x_3931_; lean_object* v___y_3932_; uint8_t v___y_3933_; 
v_a_3927_ = lean_ctor_get(v___y_3923_, 0);
lean_inc(v_a_3927_);
lean_dec_ref_known(v___y_3923_, 1);
v___x_3928_ = lean_box(0);
v___x_3929_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3929_, 0, v___x_3928_);
lean_ctor_set(v___x_3929_, 1, v_a_3927_);
v_sz_3930_ = lean_array_size(v_tail_3922_);
v___x_3931_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2_spec__3(v_stx_3913_, v___x_3914_, v___x_3915_, v___x_3911_, v___x_3912_, v_tail_3922_, v_sz_3930_, v___x_3931_, v___x_3929_, v___y_3918_, v___y_3919_);
v___y_3932_ = _res.v0;
v___y_3933_ = _res.v1;
}
if (v___y_3933_ == 0)
{
lean_object* v_fst_3934_; 
v_fst_3934_ = lean_ctor_get(v___y_3932_, 0);
if (!lean_is_scalar(v_fst_3934_))
{
lean_object* v_val_3937_; uint8_t v_tag_3938_; 
lean_inc_ref(v_fst_3934_);
lean_dec(v___y_3932_);
v_val_3937_ = lean_ctor_get(v_fst_3934_, 0);
lean_inc(v_val_3937_);
lean_dec_ref_known(v_fst_3934_, 1);
v_tag_3938_ = 0;
struct lean_results_1 _res = {v_val_3937_, v_tag_3938_};
return _res;
}
else
{
lean_object* v_snd_3935_; uint8_t v_tag_3936_; 
v_snd_3935_ = lean_ctor_get(v___y_3932_, 1);
lean_inc(v_snd_3935_);
lean_dec(v___y_3932_);
v_tag_3936_ = 0;
struct lean_results_1 _res = {v_snd_3935_, v_tag_3936_};
return _res;
}
}
else
{
uint8_t v_tag_3939_; 
v_tag_3939_ = 1;
struct lean_results_1 _res = {v___y_3932_, v_tag_3939_};
return _res;
}
}
}
else
{
uint8_t v_tag_3940_; 
lean_dec(v_stx_3913_);
lean_dec_ref(v___x_3911_);
v_tag_3940_ = 1;
struct lean_results_1 _res = {v___y_3923_, v_tag_3940_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2___boxed(lean_object* v___x_3941_, lean_object* v___x_3942_, lean_object* v_stx_3943_, lean_object* v___x_3944_, lean_object* v___x_3945_, lean_object* v_t_3946_, lean_object* v_init_3947_, lean_object* v___y_3948_, lean_object* v___y_3949_, lean_object* v___y_3950_){
_start:
{
lean_object* v_res_3951_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2(v___x_3941_, v___x_3942_, v_stx_3943_, v___x_3944_, v___x_3945_, v_t_3946_, v_init_3947_, v___y_3948_, v___y_3949_);
v_res_3951_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3951_, 0, _res.v0);
}
lean_dec(v___y_3949_);
lean_dec_ref(v___y_3948_);
lean_dec_ref(v_t_3946_);
lean_dec_ref(v___x_3945_);
lean_dec_ref(v___x_3944_);
lean_dec(v___x_3942_);
return v_res_3951_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___lam__0___closed__1(void){
_start:
{
lean_object* v___x_3953_; lean_object* v___x_3954_; 
v___x_3953_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___lam__0___closed__0));
v___x_3954_ = l_Lean_stringToMessageData(v___x_3953_);
return v___x_3954_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___lam__0___closed__5(void){
_start:
{
lean_object* v___x_3958_; lean_object* v___x_3959_; 
v___x_3958_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___lam__0___closed__4));
v___x_3959_ = l_Lean_stringToMessageData(v___x_3958_);
return v___x_3959_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___lam__0___closed__7(void){
_start:
{
lean_object* v___x_3961_; lean_object* v___x_3962_; 
v___x_3961_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___lam__0___closed__6));
v___x_3962_ = l_Lean_stringToMessageData(v___x_3961_);
return v___x_3962_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___lam__0___closed__9(void){
_start:
{
lean_object* v___x_3964_; lean_object* v___x_3965_; 
v___x_3964_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___lam__0___closed__8));
v___x_3965_ = l_Lean_stringToMessageData(v___x_3964_);
return v___x_3965_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___lam__0(lean_object* v_stx_3966_, lean_object* v___y_3967_, lean_object* v___y_3968_){
_start:
{
lean_object* v___x_3973_; lean_object* v___x_3974_; lean_object* v_scopes_3975_; lean_object* v___x_3976_; lean_object* v_opts_3977_; lean_object* v___y_3979_; lean_object* v___y_3980_; lean_object* v___y_3981_; lean_object* v___y_3982_; uint8_t v___y_3995_; lean_object* v___y_3996_; lean_object* v___y_3997_; lean_object* v___y_4003_; uint8_t v___y_4004_; lean_object* v___y_4005_; lean_object* v___y_4006_; lean_object* v___y_4013_; uint8_t v___y_4014_; uint8_t v___y_4015_; lean_object* v___y_4016_; lean_object* v___y_4017_; lean_object* v___y_4026_; uint8_t v___y_4027_; uint8_t v___y_4028_; uint8_t v___y_4029_; lean_object* v___y_4030_; lean_object* v___y_4031_; uint8_t v___y_4040_; uint8_t v___y_4041_; uint8_t v___y_4042_; uint8_t v___y_4077_; lean_object* v___x_4084_; uint8_t v___x_4085_; 
v___x_3973_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_3974_ = lean_st_ref_get(v___y_3968_);
v_scopes_3975_ = lean_ctor_get(v___x_3974_, 2);
lean_inc(v_scopes_3975_);
lean_dec(v___x_3974_);
v___x_3976_ = l_List_head_x21___redArg(v___x_3973_, v_scopes_3975_);
lean_dec(v_scopes_3975_);
v_opts_3977_ = lean_ctor_get(v___x_3976_, 1);
lean_inc_ref(v_opts_3977_);
lean_dec(v___x_3976_);
v___x_4084_ = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTry_onEmptyProof;
v___x_4085_ = l_Lean_Option_get___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__0(v_opts_3977_, v___x_4084_);
if (v___x_4085_ == 0)
{
lean_object* v___x_4086_; uint8_t v___x_4087_; 
v___x_4086_ = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_tactic_tryOnEmptyBy;
v___x_4087_ = l_Lean_Option_get___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__0(v_opts_3977_, v___x_4086_);
v___y_4077_ = v___x_4087_;
goto v___jp_4076_;
}
else
{
v___y_4077_ = v___x_4085_;
goto v___jp_4076_;
}
v___jp_3970_:
{
lean_object* v___x_3971_; uint8_t v_tag_3972_; 
v___x_3971_ = lean_box(0);
v_tag_3972_ = 0;
struct lean_results_1 _res = {v___x_3971_, v_tag_3972_};
return _res;
}
v___jp_3978_:
{
lean_object* v___x_3983_; lean_object* v_line_3984_; lean_object* v___x_3985_; lean_object* v_messages_3986_; lean_object* v___x_3987_; lean_object* v___y_3988_; uint8_t v___y_3989_; lean_object* v___x_3990_; lean_object* v___y_3991_; uint8_t v___y_3992_; 
lean_inc_ref_n(v___y_3979_, 2);
v___x_3983_ = l_Lean_FileMap_toPosition(v___y_3979_, v___y_3982_);
lean_dec(v___y_3982_);
v_line_3984_ = lean_ctor_get(v___x_3983_, 0);
lean_inc(v_line_3984_);
lean_dec_ref(v___x_3983_);
v___x_3985_ = lean_st_ref_get(v___y_3980_);
v_messages_3986_ = lean_ctor_get(v___x_3985_, 1);
lean_inc_ref(v_messages_3986_);
lean_dec(v___x_3985_);
v___x_3987_ = l_Lean_MessageLog_reportedPlusUnreported(v_messages_3986_);
{
struct lean_results_1 _res = l_Lean_Elab_getInfoTrees___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__0___redArg(v___y_3980_);
v___y_3988_ = _res.v0;
v___y_3989_ = _res.v1;
}
v___x_3990_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook_spec__2(v___y_3979_, v_line_3984_, v_stx_3966_, v_opts_3977_, v___x_3987_, v___y_3988_, v___x_3990_, v___y_3981_, v___y_3980_);
v___y_3991_ = _res.v0;
v___y_3992_ = _res.v1;
}
lean_dec(v___y_3988_);
lean_dec_ref(v___x_3987_);
lean_dec_ref(v_opts_3977_);
lean_dec(v_line_3984_);
if (v___y_3992_ == 0)
{
uint8_t v_tag_3993_; 
lean_dec(v___y_3991_);
v_tag_3993_ = 0;
struct lean_results_1 _res = {v___x_3990_, v_tag_3993_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_3991_, v___y_3992_};
return _res;
}
}
v___jp_3994_:
{
lean_object* v_fileMap_3998_; lean_object* v___x_3999_; 
v_fileMap_3998_ = lean_ctor_get(v___y_3996_, 1);
v___x_3999_ = l_Lean_Syntax_getPos_x3f(v_stx_3966_, v___y_3995_);
if (!lean_is_scalar(v___x_3999_))
{
lean_object* v_val_4001_; 
v_val_4001_ = lean_ctor_get(v___x_3999_, 0);
lean_inc(v_val_4001_);
lean_dec_ref_known(v___x_3999_, 1);
v___y_3979_ = v_fileMap_3998_;
v___y_3980_ = v___y_3997_;
v___y_3981_ = v___y_3996_;
v___y_3982_ = v_val_4001_;
goto v___jp_3978_;
}
else
{
lean_object* v___x_4000_; 
v___x_4000_ = lean_unsigned_to_nat(0u);
v___y_3979_ = v_fileMap_3998_;
v___y_3980_ = v___y_3997_;
v___y_3981_ = v___y_3996_;
v___y_3982_ = v___x_4000_;
goto v___jp_3978_;
}
}
v___jp_4002_:
{
lean_object* v___x_4007_; lean_object* v___x_4008_; lean_object* v___x_4009_; lean_object* v___y_4010_; uint8_t v___y_4011_; 
lean_inc_ref(v___y_4006_);
v___x_4007_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4007_, 0, v___y_4006_);
v___x_4008_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4008_, 0, v___x_4007_);
v___x_4009_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4009_, 0, v___y_4005_);
lean_ctor_set(v___x_4009_, 1, v___x_4008_);
lean_inc(v___y_4003_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4(v___y_4003_, v___x_4009_, v___y_3967_, v___y_3968_);
v___y_4010_ = _res.v0;
v___y_4011_ = _res.v1;
}
if (v___y_4011_ == 0)
{
lean_dec(v___y_4010_);
v___y_3995_ = v___y_4004_;
v___y_3996_ = v___y_3967_;
v___y_3997_ = v___y_3968_;
goto v___jp_3994_;
}
else
{
lean_dec_ref(v_opts_3977_);
lean_dec(v_stx_3966_);
struct lean_results_1 _res = {v___y_4010_, v___y_4011_};
return _res;
}
}
v___jp_4012_:
{
lean_object* v___x_4018_; lean_object* v___x_4019_; lean_object* v___x_4020_; lean_object* v___x_4021_; lean_object* v___x_4022_; 
lean_inc_ref(v___y_4017_);
v___x_4018_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4018_, 0, v___y_4017_);
v___x_4019_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4019_, 0, v___x_4018_);
v___x_4020_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4020_, 0, v___y_4016_);
lean_ctor_set(v___x_4020_, 1, v___x_4019_);
v___x_4021_ = lean_obj_once(&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___lam__0___closed__1, &l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___lam__0___closed__1_once, _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___lam__0___closed__1);
v___x_4022_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4022_, 0, v___x_4020_);
lean_ctor_set(v___x_4022_, 1, v___x_4021_);
if (v___y_4015_ == 0)
{
lean_object* v___x_4023_; 
v___x_4023_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___lam__0___closed__2));
v___y_4003_ = v___y_4013_;
v___y_4004_ = v___y_4014_;
v___y_4005_ = v___x_4022_;
v___y_4006_ = v___x_4023_;
goto v___jp_4002_;
}
else
{
lean_object* v___x_4024_; 
v___x_4024_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___lam__0___closed__3));
v___y_4003_ = v___y_4013_;
v___y_4004_ = v___y_4014_;
v___y_4005_ = v___x_4022_;
v___y_4006_ = v___x_4024_;
goto v___jp_4002_;
}
}
v___jp_4025_:
{
lean_object* v___x_4032_; lean_object* v___x_4033_; lean_object* v___x_4034_; lean_object* v___x_4035_; lean_object* v___x_4036_; 
lean_inc_ref(v___y_4031_);
v___x_4032_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4032_, 0, v___y_4031_);
v___x_4033_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4033_, 0, v___x_4032_);
lean_inc_ref(v___y_4030_);
v___x_4034_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4034_, 0, v___y_4030_);
lean_ctor_set(v___x_4034_, 1, v___x_4033_);
v___x_4035_ = lean_obj_once(&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___lam__0___closed__5, &l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___lam__0___closed__5_once, _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___lam__0___closed__5);
v___x_4036_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4036_, 0, v___x_4034_);
lean_ctor_set(v___x_4036_, 1, v___x_4035_);
if (v___y_4027_ == 0)
{
lean_object* v___x_4037_; 
v___x_4037_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___lam__0___closed__2));
v___y_4013_ = v___y_4026_;
v___y_4014_ = v___y_4028_;
v___y_4015_ = v___y_4029_;
v___y_4016_ = v___x_4036_;
v___y_4017_ = v___x_4037_;
goto v___jp_4012_;
}
else
{
lean_object* v___x_4038_; 
v___x_4038_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___lam__0___closed__3));
v___y_4013_ = v___y_4026_;
v___y_4014_ = v___y_4028_;
v___y_4015_ = v___y_4029_;
v___y_4016_ = v___x_4036_;
v___y_4017_ = v___x_4038_;
goto v___jp_4012_;
}
}
v___jp_4039_:
{
lean_object* v___y_4043_; uint8_t v___y_4044_; uint8_t v___x_4045_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_hasNonUnsolvedGoalError(v_stx_3966_, v___y_3967_, v___y_3968_);
v___y_4043_ = _res.v0;
v___y_4044_ = _res.v1;
}
v___x_4045_ = lean_unbox(v___y_4043_);
if (v___x_4045_ == 0)
{
lean_object* v___x_4046_; lean_object* v___x_4047_; lean_object* v___x_4048_; lean_object* v___x_4049_; lean_object* v_scopes_4050_; lean_object* v___x_4051_; lean_object* v_opts_4052_; uint8_t v_hasTrace_4053_; 
v___x_4046_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__0_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2_));
v___x_4047_ = l_Lean_inheritedTraceOptions;
v___x_4048_ = lean_st_ref_get(v___x_4047_);
v___x_4049_ = lean_st_ref_get(v___y_3968_);
v_scopes_4050_ = lean_ctor_get(v___x_4049_, 2);
lean_inc(v_scopes_4050_);
lean_dec(v___x_4049_);
v___x_4051_ = l_List_head_x21___redArg(v___x_3973_, v_scopes_4050_);
lean_dec(v_scopes_4050_);
v_opts_4052_ = lean_ctor_get(v___x_4051_, 1);
lean_inc_ref(v_opts_4052_);
lean_dec(v___x_4051_);
v_hasTrace_4053_ = lean_ctor_get_uint8(v_opts_4052_, sizeof(void*)*1);
if (v_hasTrace_4053_ == 0)
{
uint8_t v___x_4054_; 
lean_dec_ref(v_opts_4052_);
lean_dec(v___x_4048_);
v___x_4054_ = lean_unbox(v___y_4043_);
lean_dec(v___y_4043_);
v___y_3995_ = v___x_4054_;
v___y_3996_ = v___y_3967_;
v___y_3997_ = v___y_3968_;
goto v___jp_3994_;
}
else
{
lean_object* v___x_4055_; uint8_t v___x_4056_; 
v___x_4055_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__3);
v___x_4056_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___x_4048_, v_opts_4052_, v___x_4055_);
lean_dec_ref(v_opts_4052_);
lean_dec(v___x_4048_);
if (v___x_4056_ == 0)
{
uint8_t v___x_4057_; 
v___x_4057_ = lean_unbox(v___y_4043_);
lean_dec(v___y_4043_);
v___y_3995_ = v___x_4057_;
v___y_3996_ = v___y_3967_;
v___y_3997_ = v___y_3968_;
goto v___jp_3994_;
}
else
{
lean_object* v___x_4058_; 
v___x_4058_ = lean_obj_once(&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___lam__0___closed__7, &l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___lam__0___closed__7_once, _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___lam__0___closed__7);
if (v___y_4040_ == 0)
{
lean_object* v___x_4059_; uint8_t v___x_4060_; 
v___x_4059_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___lam__0___closed__2));
v___x_4060_ = lean_unbox(v___y_4043_);
lean_dec(v___y_4043_);
v___y_4026_ = v___x_4046_;
v___y_4027_ = v___y_4041_;
v___y_4028_ = v___x_4060_;
v___y_4029_ = v___y_4042_;
v___y_4030_ = v___x_4058_;
v___y_4031_ = v___x_4059_;
goto v___jp_4025_;
}
else
{
lean_object* v___x_4061_; uint8_t v___x_4062_; 
v___x_4061_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___lam__0___closed__3));
v___x_4062_ = lean_unbox(v___y_4043_);
lean_dec(v___y_4043_);
v___y_4026_ = v___x_4046_;
v___y_4027_ = v___y_4041_;
v___y_4028_ = v___x_4062_;
v___y_4029_ = v___y_4042_;
v___y_4030_ = v___x_4058_;
v___y_4031_ = v___x_4061_;
goto v___jp_4025_;
}
}
}
}
else
{
lean_object* v___x_4063_; lean_object* v___x_4064_; lean_object* v___x_4065_; lean_object* v___x_4066_; lean_object* v_scopes_4067_; lean_object* v___x_4068_; lean_object* v_opts_4069_; uint8_t v_hasTrace_4070_; 
lean_dec(v___y_4043_);
lean_dec_ref(v_opts_3977_);
lean_dec(v_stx_3966_);
v___x_4063_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn___closed__0_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2_));
v___x_4064_ = l_Lean_inheritedTraceOptions;
v___x_4065_ = lean_st_ref_get(v___x_4064_);
v___x_4066_ = lean_st_ref_get(v___y_3968_);
v_scopes_4067_ = lean_ctor_get(v___x_4066_, 2);
lean_inc(v_scopes_4067_);
lean_dec(v___x_4066_);
v___x_4068_ = l_List_head_x21___redArg(v___x_3973_, v_scopes_4067_);
lean_dec(v_scopes_4067_);
v_opts_4069_ = lean_ctor_get(v___x_4068_, 1);
lean_inc_ref(v_opts_4069_);
lean_dec(v___x_4068_);
v_hasTrace_4070_ = lean_ctor_get_uint8(v_opts_4069_, sizeof(void*)*1);
if (v_hasTrace_4070_ == 0)
{
lean_dec_ref(v_opts_4069_);
lean_dec(v___x_4065_);
goto v___jp_3970_;
}
else
{
lean_object* v___x_4071_; uint8_t v___x_4072_; 
v___x_4071_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__5_spec__9_spec__13___closed__3);
v___x_4072_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___x_4065_, v_opts_4069_, v___x_4071_);
lean_dec_ref(v_opts_4069_);
lean_dec(v___x_4065_);
if (v___x_4072_ == 0)
{
goto v___jp_3970_;
}
else
{
lean_object* v___x_4073_; lean_object* v___y_4074_; uint8_t v___y_4075_; 
v___x_4073_ = lean_obj_once(&l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___lam__0___closed__9, &l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___lam__0___closed__9_once, _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___lam__0___closed__9);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__4(v___x_4063_, v___x_4073_, v___y_3967_, v___y_3968_);
v___y_4074_ = _res.v0;
v___y_4075_ = _res.v1;
}
if (v___y_4075_ == 0)
{
lean_dec(v___y_4074_);
goto v___jp_3970_;
}
else
{
struct lean_results_1 _res = {v___y_4074_, v___y_4075_};
return _res;
}
}
}
}
}
v___jp_4076_:
{
lean_object* v___x_4078_; uint8_t v___x_4079_; lean_object* v___x_4080_; uint8_t v___x_4081_; 
v___x_4078_ = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTry_onUnsolvedGoal;
v___x_4079_ = l_Lean_Option_get___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__0(v_opts_3977_, v___x_4078_);
v___x_4080_ = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTry_onSorry;
v___x_4081_ = l_Lean_Option_get___at___00__private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_collectTriggerPoints_spec__0(v_opts_3977_, v___x_4080_);
if (v___y_4077_ == 0)
{
if (v___x_4079_ == 0)
{
if (v___x_4081_ == 0)
{
lean_object* v___x_4082_; uint8_t v_tag_4083_; 
lean_dec_ref(v_opts_3977_);
lean_dec(v_stx_3966_);
v___x_4082_ = lean_box(0);
v_tag_4083_ = 0;
struct lean_results_1 _res = {v___x_4082_, v_tag_4083_};
return _res;
}
else
{
v___y_4040_ = v___y_4077_;
v___y_4041_ = v___x_4079_;
v___y_4042_ = v___x_4081_;
goto v___jp_4039_;
}
}
else
{
v___y_4040_ = v___y_4077_;
v___y_4041_ = v___x_4079_;
v___y_4042_ = v___x_4081_;
goto v___jp_4039_;
}
}
else
{
v___y_4040_ = v___y_4077_;
v___y_4041_ = v___x_4079_;
v___y_4042_ = v___x_4081_;
goto v___jp_4039_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___lam__0___boxed(lean_object* v_stx_4088_, lean_object* v___y_4089_, lean_object* v___y_4090_, lean_object* v___y_4091_){
_start:
{
lean_object* v_res_4092_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook___lam__0(v_stx_4088_, v___y_4089_, v___y_4090_);
v_res_4092_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4092_, 0, _res.v0);
}
lean_dec(v___y_4090_);
lean_dec_ref(v___y_4089_);
return v_res_4092_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn_00___x40_Lean_Elab_Tactic_AutoTry_2389746878____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_4105_; 
v___x_4105_ = ((lean_object*)(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTryHook));
return l_Lean_Elab_Command_addLinter(v___x_4105_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn_00___x40_Lean_Elab_Tactic_AutoTry_2389746878____hygCtx___hyg_2____boxed(lean_object* v_a_4108_){
_start:
{
lean_object* v_res_4109_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn_00___x40_Lean_Elab_Tactic_AutoTry_2389746878____hygCtx___hyg_2_();
v_res_4109_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4109_, 0, _res.v0);
}
return v_res_4109_;
}
}
lean_object* runtime_initialize_Init_Try(uint8_t builtin);
lean_object* runtime_initialize_Lean_Linter_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_InfoTree_Util(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Tactic_Try(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Tactic_Meta(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_BuiltinTerm(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_Tactic_AutoTry(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Try(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Linter_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_InfoTree_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_Try(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_Meta(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_BuiltinTerm(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn_00___x40_Lean_Elab_Tactic_AutoTry_3400009768____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTry_onEmptyProof = lean_io_result_get_value(res);
lean_mark_persistent(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTry_onEmptyProof);
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn_00___x40_Lean_Elab_Tactic_AutoTry_1181904795____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_tactic_tryOnEmptyBy = lean_io_result_get_value(res);
lean_mark_persistent(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_tactic_tryOnEmptyBy);
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn_00___x40_Lean_Elab_Tactic_AutoTry_419759358____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTry_onUnsolvedGoal = lean_io_result_get_value(res);
lean_mark_persistent(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTry_onUnsolvedGoal);
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn_00___x40_Lean_Elab_Tactic_AutoTry_3925664777____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTry_onSorry = lean_io_result_get_value(res);
lean_mark_persistent(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTry_onSorry);
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn_00___x40_Lean_Elab_Tactic_AutoTry_1514339415____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_debug_autoTry_showEdits = lean_io_result_get_value(res);
lean_mark_persistent(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_debug_autoTry_showEdits);
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn_00___x40_Lean_Elab_Tactic_AutoTry_938150806____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_computeAppendSep___boxed__const__1 = _init_l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_computeAppendSep___boxed__const__1();
lean_mark_persistent(l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_computeAppendSep___boxed__const__1);
res = l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_initFn_00___x40_Lean_Elab_Tactic_AutoTry_2389746878____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_Tactic_AutoTry(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Try(uint8_t builtin);
lean_object* initialize_Lean_Linter_Basic(uint8_t builtin);
lean_object* initialize_Lean_Elab_InfoTree_Util(uint8_t builtin);
lean_object* initialize_Lean_Elab_Tactic_Try(uint8_t builtin);
lean_object* initialize_Lean_Elab_Tactic_Meta(uint8_t builtin);
lean_object* initialize_Lean_Elab_BuiltinTerm(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_Tactic_AutoTry(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Try(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Linter_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_InfoTree_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Tactic_Try(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Tactic_Meta(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_BuiltinTerm(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_AutoTry(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_Tactic_AutoTry(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_Tactic_AutoTry(builtin);
}
#ifdef __cplusplus
}
#endif
