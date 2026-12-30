// Lean compiler output
// Module: Lean.Linter.Deprecated
// Imports: public import Lean.Meta.Basic import Lean.Linter.Init import Lean.Elab.InfoTree.Main import Lean.ExtraModUses public import Lean.Meta.Hint import Init.Data.List.MapIdx import Init.Omega import Std.Time.Format import Std.Time.Zoned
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
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getSubstring_x3f(lean_object*, uint8_t, uint8_t);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getRange_x3f(lean_object*, uint8_t);
lean_object* lean_string_utf8_extract(lean_object*, lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
extern lean_object* l_Lean_Syntax_instInhabitedRange_default;
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_register_option(lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Core_shouldCheckDeprecated___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
extern lean_object* l_Lean_Linter_linterSetsExt;
extern lean_object* l_Lean_Linter_instInhabitedLinterSetsState_default;
lean_object* l_Lean_instInhabitedPersistentEnvExtensionState___redArg(lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_Linter_getLinterValue(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_MessageLog_add(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_FileMap_toPosition(lean_object*, lean_object*);
uint8_t l_Lean_MessageData_hasTag(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getTailPos_x3f(lean_object*, uint8_t);
lean_object* l_Lean_Syntax_getPos_x3f(lean_object*, uint8_t);
uint8_t l_Lean_instBEqMessageSeverity_beq(uint8_t, uint8_t);
extern lean_object* l_Lean_warningAsError;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
uint8_t l_Lean_MessageData_hasSyntheticSorry(lean_object*);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
struct lean_results_1 l_Lean_registerParametricAttributeExt___redArg(lean_object*, uint8_t, lean_object*, uint8_t);
lean_object* lean_get_current_time();
lean_object* l_Std_Time_TimeZone_ZoneRules_fixedOffsetZone(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Time_TimeZone_ZoneRules_timezoneAt(lean_object*, lean_object*);
lean_object* lean_int_mul(lean_object*, lean_object*);
lean_object* lean_int_add(lean_object*, lean_object*);
lean_object* l_Std_Time_Duration_ofNanoseconds(lean_object*);
lean_object* l_Std_Time_PlainDateTime_ofWallTime(lean_object*);
lean_object* lean_mk_thunk(lean_object*);
lean_object* lean_thunk_get_own(lean_object*);
struct lean_results_1 l_Std_Time_Database_defaultGetLocalZoneRules();
lean_object* l_Std_Time_TimeZone_ZoneRules_findLocalTimeTypeForTimestamp(lean_object*, lean_object*);
lean_object* l_Std_Time_TimeZone_LocalTimeType_getTimeZone(lean_object*);
lean_object* l_Std_Time_PlainDate_toLeanDateString(lean_object*);
lean_object* l_Lean_Syntax_ofRange(lean_object*, uint8_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 l_Lean_MessageData_hint(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
extern lean_object* l_Lean_MessageData_nil;
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* l_Lean_TSyntax_getString(lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* l_Lean_MessageData_hint_x27(lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_Environment_findConstVal_x3f(lean_object*, lean_object*, uint8_t);
uint64_t l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* l_Lean_mkLevelParam(lean_object*);
lean_object* l_Lean_ConstantVal_instantiateTypeLevelParams(lean_object*, lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEqGuarded(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
extern lean_object* l_Lean_instInhabitedEffectiveImport_default;
extern lean_object* l___private_Lean_ExtraModUses_0__Lean_extraModUses;
lean_object* l_Lean_PersistentHashMap_empty___redArg();
lean_object* lean_thunk_pure(lean_object*);
uint64_t l_Lean_instHashableExtraModUse_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqExtraModUse_beq(lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
extern lean_object* l_Lean_indirectModUseExt;
lean_object* l_Std_HashMap_instInhabited___redArg();
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
uint8_t l_Lean_isMarkedMeta(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_note(lean_object*);
lean_object* l_Lean_extractMacroScopes(lean_object*);
lean_object* l_Lean_MacroScopesView_review(lean_object*);
uint8_t l_Lean_LocalDecl_isAuxDecl(lean_object*);
lean_object* l_Lean_LocalDecl_userName(lean_object*);
lean_object* l_Lean_LocalDecl_fvarId(lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
uint8_t l_Lean_Name_isPrefixOf(lean_object*, lean_object*);
lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_go(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_MacroScopesView_isSuffixOf(lean_object*, lean_object*);
lean_object* l_Lean_privateToUserName_x3f(lean_object*);
lean_object* l_Lean_LocalDecl_toExpr(lean_object*);
uint8_t l_List_isEmpty___redArg(lean_object*);
lean_object* l_Lean_ResolveName_resolveGlobalName(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_isPrivateName(lean_object*);
extern lean_object* l_Lean_ResolveName_backward_privateInPublic_warn;
lean_object* l_Lean_privateToUserName(lean_object*);
lean_object* l_Lean_Name_revIter(lean_object*);
lean_object* l_Lean_Name_appendCore(lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
uint8_t l_Lean_Name_hasMacroScopes(lean_object*);
extern lean_object* l_Lean_rootNamespace;
lean_object* l_Lean_getRevAliases(lean_object*, lean_object*);
lean_object* lean_array_mk(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_Name_getPrefix(lean_object*);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
struct lean_results_1 l_Lean_Elab_realizeGlobalConstNoOverloadWithInfo(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerParametricAttributeForExt___redArg(lean_object*, lean_object*);
lean_object* l_Lean_ParametricAttribute_getParam_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_isProtected(lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
struct lean_results_1 l_Lean_ParametricAttribute_setParam___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_throwError___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_setEnv___redArg(lean_object*, lean_object*);
lean_object* l_Lean_getStructureInfo_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Environment_findAsync_x3f(lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_instBEqConstantKind_beq(uint8_t, uint8_t);
lean_object* l_Lean_AsyncConstantInfo_toConstantInfo(lean_object*);
lean_object* l_Lean_Environment_getProjectionFnInfo_x3f(lean_object*, lean_object*);
lean_object* l_Rat_ofInt(lean_object*);
lean_object* l_Lean_Syntax_getHeadInfo(lean_object*);
struct lean_results_1 l_Lean_isAutomationAttrGuardedBy(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
extern lean_object* l_Lean_Core_checkDeprecatedAtRef;
lean_object* lean_st_ref_swap(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "linter"};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "deprecated"};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__2_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(186, 218, 113, 226, 101, 176, 32, 79)}};
static const lean_ctor_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__2_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__2_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(227, 99, 57, 49, 46, 156, 253, 187)}};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__2_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__2_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__3_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "if true, generate deprecation warnings"};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__3_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__3_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__3_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__5_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__5_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__5_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__6_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Linter"};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__6_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__6_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__5_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__6_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(200, 24, 215, 162, 183, 90, 3, 112)}};
static const lean_ctor_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(53, 243, 121, 207, 53, 172, 203, 87)}};
static const lean_ctor_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__value_aux_2),((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(248, 165, 85, 201, 27, 48, 185, 203)}};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_linter_deprecated;
static const lean_string_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Linter_Deprecated_651724526____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "deprecatedTarget"};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Linter_Deprecated_651724526____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Linter_Deprecated_651724526____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_Deprecated_651724526____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(186, 218, 113, 226, 101, 176, 32, 79)}};
static const lean_ctor_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_Deprecated_651724526____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_Deprecated_651724526____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(227, 99, 57, 49, 46, 156, 253, 187)}};
static const lean_ctor_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_Deprecated_651724526____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_Deprecated_651724526____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Linter_Deprecated_651724526____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(204, 166, 165, 234, 53, 174, 145, 27)}};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_Deprecated_651724526____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_Deprecated_651724526____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__2_00___x40_Lean_Linter_Deprecated_651724526____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 97, .m_capacity = 97, .m_length = 96, .m_data = "if true, warn when a `@[deprecated]` attribute points at a declaration that is itself deprecated"};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__2_00___x40_Lean_Linter_Deprecated_651724526____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__2_00___x40_Lean_Linter_Deprecated_651724526____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__3_00___x40_Lean_Linter_Deprecated_651724526____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__2_00___x40_Lean_Linter_Deprecated_651724526____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__3_00___x40_Lean_Linter_Deprecated_651724526____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__3_00___x40_Lean_Linter_Deprecated_651724526____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_Deprecated_651724526____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__5_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_Deprecated_651724526____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_Deprecated_651724526____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__6_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(200, 24, 215, 162, 183, 90, 3, 112)}};
static const lean_ctor_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_Deprecated_651724526____hygCtx___hyg_4__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_Deprecated_651724526____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(53, 243, 121, 207, 53, 172, 203, 87)}};
static const lean_ctor_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_Deprecated_651724526____hygCtx___hyg_4__value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_Deprecated_651724526____hygCtx___hyg_4__value_aux_2),((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(248, 165, 85, 201, 27, 48, 185, 203)}};
static const lean_ctor_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_Deprecated_651724526____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_Deprecated_651724526____hygCtx___hyg_4__value_aux_3),((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Linter_Deprecated_651724526____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(147, 187, 162, 70, 72, 196, 181, 236)}};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_Deprecated_651724526____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_Deprecated_651724526____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_651724526____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_651724526____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_linter_deprecated_deprecatedTarget;
static const lean_string_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Linter_Deprecated_448960154____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "automationAttr"};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Linter_Deprecated_448960154____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Linter_Deprecated_448960154____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_Deprecated_448960154____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(186, 218, 113, 226, 101, 176, 32, 79)}};
static const lean_ctor_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_Deprecated_448960154____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_Deprecated_448960154____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(227, 99, 57, 49, 46, 156, 253, 187)}};
static const lean_ctor_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_Deprecated_448960154____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_Deprecated_448960154____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Linter_Deprecated_448960154____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(217, 84, 237, 209, 188, 30, 211, 88)}};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_Deprecated_448960154____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_Deprecated_448960154____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__2_00___x40_Lean_Linter_Deprecated_448960154____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 156, .m_capacity = 156, .m_length = 155, .m_data = "if true, warn when a deprecated declaration is tagged with an attribute such as `simp` or `grind` that lets automation use it without a deprecation warning"};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__2_00___x40_Lean_Linter_Deprecated_448960154____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__2_00___x40_Lean_Linter_Deprecated_448960154____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__3_00___x40_Lean_Linter_Deprecated_448960154____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__2_00___x40_Lean_Linter_Deprecated_448960154____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__3_00___x40_Lean_Linter_Deprecated_448960154____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__3_00___x40_Lean_Linter_Deprecated_448960154____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_Deprecated_448960154____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__5_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_Deprecated_448960154____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_Deprecated_448960154____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__6_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(200, 24, 215, 162, 183, 90, 3, 112)}};
static const lean_ctor_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_Deprecated_448960154____hygCtx___hyg_4__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_Deprecated_448960154____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(53, 243, 121, 207, 53, 172, 203, 87)}};
static const lean_ctor_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_Deprecated_448960154____hygCtx___hyg_4__value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_Deprecated_448960154____hygCtx___hyg_4__value_aux_2),((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(248, 165, 85, 201, 27, 48, 185, 203)}};
static const lean_ctor_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_Deprecated_448960154____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_Deprecated_448960154____hygCtx___hyg_4__value_aux_3),((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Linter_Deprecated_448960154____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(198, 7, 73, 175, 190, 222, 124, 201)}};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_Deprecated_448960154____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_Deprecated_448960154____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_448960154____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_448960154____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_linter_deprecated_automationAttr;
static const lean_ctor_object l_Lean_Linter_instInhabitedDeprecationEntry_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Linter_instInhabitedDeprecationEntry_default___closed__0 = (const lean_object*)&l_Lean_Linter_instInhabitedDeprecationEntry_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Linter_instInhabitedDeprecationEntry_default = (const lean_object*)&l_Lean_Linter_instInhabitedDeprecationEntry_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Linter_instInhabitedDeprecationEntry = (const lean_object*)&l_Lean_Linter_instInhabitedDeprecationEntry_default___closed__0_value;
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Int_cast___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate_spec__2(lean_object*);
static lean_once_cell_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___lam__0___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___closed__0;
static const lean_string_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "UTC"};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___closed__1 = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___closed__1_value;
static const lean_ctor_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___closed__1_value)}};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___closed__2 = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___closed__2_value;
static lean_once_cell_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate();
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate_spec__0(lean_object*);
static const lean_string_object l_Lean_Linter_mkSinceHint___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "Try this: "};
static const lean_object* l_Lean_Linter_mkSinceHint___lam__0___closed__0 = (const lean_object*)&l_Lean_Linter_mkSinceHint___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Linter_mkSinceHint___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_mkSinceHint___lam__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Linter_mkSinceHint___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "(since := \""};
static const lean_object* l_Lean_Linter_mkSinceHint___closed__0 = (const lean_object*)&l_Lean_Linter_mkSinceHint___closed__0_value;
static const lean_string_object l_Lean_Linter_mkSinceHint___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "\")"};
static const lean_object* l_Lean_Linter_mkSinceHint___closed__1 = (const lean_object*)&l_Lean_Linter_mkSinceHint___closed__1_value;
static const lean_string_object l_Lean_Linter_mkSinceHint___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Add the current date:"};
static const lean_object* l_Lean_Linter_mkSinceHint___closed__2 = (const lean_object*)&l_Lean_Linter_mkSinceHint___closed__2_value;
static const lean_ctor_object l_Lean_Linter_mkSinceHint___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Linter_mkSinceHint___closed__2_value)}};
static const lean_object* l_Lean_Linter_mkSinceHint___closed__3 = (const lean_object*)&l_Lean_Linter_mkSinceHint___closed__3_value;
static const lean_ctor_object l_Lean_Linter_mkSinceHint___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Linter_mkSinceHint___closed__3_value)}};
static const lean_object* l_Lean_Linter_mkSinceHint___closed__4 = (const lean_object*)&l_Lean_Linter_mkSinceHint___closed__4_value;
static const lean_string_object l_Lean_Linter_mkSinceHint___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l_Lean_Linter_mkSinceHint___closed__5 = (const lean_object*)&l_Lean_Linter_mkSinceHint___closed__5_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_mkSinceHint(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_mkSinceHint___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_mapIdx_go___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_areTypesReduciblyDefEq_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "_deprecated"};
static const lean_object* l_List_mapIdx_go___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_areTypesReduciblyDefEq_spec__0___closed__0 = (const lean_object*)&l_List_mapIdx_go___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_areTypesReduciblyDefEq_spec__0___closed__0_value;
static const lean_ctor_object l_List_mapIdx_go___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_areTypesReduciblyDefEq_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_mapIdx_go___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_areTypesReduciblyDefEq_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(123, 51, 129, 56, 173, 194, 28, 188)}};
static const lean_object* l_List_mapIdx_go___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_areTypesReduciblyDefEq_spec__0___closed__1 = (const lean_object*)&l_List_mapIdx_go___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_areTypesReduciblyDefEq_spec__0___closed__1_value;
LEAN_EXPORT lean_object* l_List_mapIdx_go___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_areTypesReduciblyDefEq_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapIdx_go___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_areTypesReduciblyDefEq_spec__0___boxed(lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_areTypesReduciblyDefEq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_areTypesReduciblyDefEq___closed__0 = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_areTypesReduciblyDefEq___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Linter_Deprecated_0__Lean_Linter_areTypesReduciblyDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_areTypesReduciblyDefEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__0;
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__8(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__8___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__1___closed__0_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Try this: +typeChanged"};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__1___closed__0_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__1___closed__0_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__1_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__1_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__2_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__2_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__2;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__4;
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0___closed__0_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0___closed__1 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0___closed__1_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "unsolvedGoals"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0___closed__2 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0___closed__2_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "synthPlaceholder"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0___closed__3 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0___closed__3_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0___closed__4 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0___closed__4_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "inductionWithNoAlts"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0___closed__5 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0___closed__5_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "_namedError"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0___closed__6 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0___closed__6_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0___closed__7 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0___closed__7_value;
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15_spec__20___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15_spec__20___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9___redArg___boxed(lean_object*, lean_object*);
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__10___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__10___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__10___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__10(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__0;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__1;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__2;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__3;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__4;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__5;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "extraModUses"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__6 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__6_value;
static const lean_ctor_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__6_value),LEAN_SCALAR_PTR_LITERAL(27, 95, 70, 98, 97, 66, 56, 109)}};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__7 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__7_value;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = " extra mod use "};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__8 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__8_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__9;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " of "};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__10 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__10_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__11;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__12;
static const lean_ctor_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0___closed__7_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__13 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__13_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__14;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "recording "};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__15 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__15_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__16;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__17;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "regular"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__18 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__18_value;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "meta"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__19 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__19_value;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "private"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__20 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__20_value;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "public"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__21 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__21_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__5(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6_spec__13___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6_spec__13___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6___redArg___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__0;
static lean_once_cell_t l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__1;
static lean_once_cell_t l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__2;
static lean_once_cell_t l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__3;
static const lean_array_object l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__4 = (const lean_object*)&l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__45___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__45___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49_spec__51_spec__53(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49_spec__51_spec__53___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49_spec__51___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49_spec__51___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49_spec__51___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49_spec__51(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49_spec__51___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Private declaration `"};
static const lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__0 = (const lean_object*)&l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__0_value;
static lean_once_cell_t l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__1;
static const lean_string_object l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 167, .m_capacity = 167, .m_length = 166, .m_data = "` accessed publicly; this is allowed only because the `backward.privateInPublic` option is enabled. \n\nDisable `backward.privateInPublic.warn` to silence this warning."};
static const lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__2 = (const lean_object*)&l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__2_value;
static lean_once_cell_t l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_find_x3f___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__40(lean_object*);
LEAN_EXPORT lean_object* l_List_find_x3f___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__40___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22___lam__0___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25___closed__0 = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25___closed__0_value;
static const lean_closure_object l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22___lam__0___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49_spec__51___closed__0_value)} };
static const lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25___closed__1 = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22_spec__28___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22_spec__28___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22___closed__0 = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_firstM_go___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__23(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_firstM_go___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__23___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__24(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__24___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15___closed__0 = (const lean_object*)&l_Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__26___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__26___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__22___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__22___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__26___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__26___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__27_spec__32___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__27_spec__32___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__29___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__29___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__30_spec__36___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__30(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__30___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__30_spec__36___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_any___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__33(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_any___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__33___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__43_spec__47_spec__50(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__43_spec__47_spec__50___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__43_spec__47(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__43_spec__47___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__43(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__43___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__42___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__42___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7___lam__0___boxed, .m_arity = 7, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7___closed__0 = (const lean_object*)&l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__0_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 134, .m_capacity = 134, .m_length = 133, .m_data = "`[deprecated]` attribute should specify the date or library version at which the deprecation was introduced, using `(since := \"...\")`"};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__0_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__0_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__1_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__1_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__2_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 83, .m_capacity = 83, .m_length = 82, .m_data = "`[deprecated]` attribute should specify either a new name or a deprecation message"};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__2_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__2_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__3_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__2_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value)}};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__3_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__3_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__4_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__3_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value)}};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__4_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__4_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__5_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "The updated constant has a different type:"};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__5_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__5_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__6_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__6_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__7_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "\ninstead of"};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__7_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__7_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__8_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__8_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__9_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 372, .m_capacity = 372, .m_length = 371, .m_data = "\n\nThis suggests that addressing the deprecation might be more involved than simply replacing the old name with the new name. This is often expected, but sometimes it indicates that the deprecation is in favor of the wrong declaration, or that there is a mistake in one of the statements.\n\nIf the type difference is intentional, use `+typeChanged` to silence this warning."};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__9_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__9_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__10_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__10_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__11_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "Add `+typeChanged` to silence this warning."};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__11_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__11_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__12_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__11_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value)}};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__12_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__12_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__13_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__12_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value)}};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__13_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__13_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__14_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__14_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__15_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "Invalid `[deprecated]` attribute syntax"};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__15_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__15_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__17_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Add `+typeChanged`:"};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__17_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__17_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__18_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__17_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value)}};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__18_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__18_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__19_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__18_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value)}};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__19_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__19_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__20_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = " +typeChanged"};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__20_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__20_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__21_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__20_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value)}};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__21_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__21_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__22_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "+typeChanged"};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__22_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__22_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__23_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__22_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value)}};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__23_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__23_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__24_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__23_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value)}};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__24_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__24_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__25_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__24_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value)}};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__25_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__25_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__27_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__27_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_;
static const lean_array_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__28_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__28_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__28_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__29_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__29_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__31_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__31_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__32_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__32_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__33_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__33_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__34_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__34_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__35_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__35_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__36_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 88, .m_capacity = 88, .m_length = 87, .m_data = "The `+typeChanged` marker is not needed because the updated constant has the same type."};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__36_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__36_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__37_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__36_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value)}};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__37_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__37_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__38_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__37_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value)}};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__38_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__38_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__39_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 47, .m_capacity = 47, .m_length = 46, .m_data = "This warning can be disabled with `set_option "};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__39_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__39_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__40_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__40_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__41_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = " false`"};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__41_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__41_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__42_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__42_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__43_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__43_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__43_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__45_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 63, .m_capacity = 63, .m_length = 62, .m_data = "` is itself deprecated, but without an explicit replacement; `"};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__45_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__45_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__46_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__46_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__47_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 59, .m_capacity = 59, .m_length = 58, .m_data = "` is being deprecated in favor of a deprecated declaration"};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__47_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__47_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__48_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__48_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__49_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "` is itself deprecated in favor of `"};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__49_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__49_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__50_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__50_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__51_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "`; consider deprecating `"};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__51_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__51_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__52_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__52_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__53_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "` in favor of `"};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__53_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__53_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__54_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__54_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__55_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "` instead"};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__55_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__55_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__56_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__56_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__57_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Deprecate in favor of `"};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__57_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__57_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__58_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__58_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__59_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "` instead:"};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__59_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__59_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__60_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__60_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__61_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "Invalid `[deprecated]` attribute: `"};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__61_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__61_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__62_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__62_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__63_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "` cannot be deprecated in favor of itself"};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__63_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__63_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__64_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__64_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2____boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__1_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2____boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__2_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__2_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2____boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__2_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__2_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__3_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "deprecatedAttr"};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__3_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__3_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__5_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__6_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(200, 24, 215, 162, 183, 90, 3, 112)}};
static const lean_ctor_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value_aux_1),((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__3_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(85, 246, 23, 143, 159, 138, 155, 162)}};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__5_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(78, 182, 79, 155, 204, 118, 39, 140)}};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__5_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__5_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__6_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "mark declaration as deprecated"};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__6_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__6_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 8, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__5_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__6_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6_spec__13(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6_spec__13___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__22(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__22___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22_spec__28(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22_spec__28___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15_spec__20(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15_spec__20___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__26(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__26___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__29(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__29___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__27_spec__32(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__27_spec__32___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__30_spec__36(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__30_spec__36___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__45(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__45___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__42(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__42___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_deprecatedAttr;
LEAN_EXPORT lean_object* l_Lean_Linter_setDeprecated___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_setDeprecated___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_setDeprecated(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Linter_isDeprecated(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_isDeprecated___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_MessageData_isDeprecationWarning___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_isDeprecationWarning___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_MessageData_isDeprecationWarning___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_MessageData_isDeprecationWarning___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_MessageData_isDeprecationWarning___closed__0 = (const lean_object*)&l_Lean_MessageData_isDeprecationWarning___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_MessageData_isDeprecationWarning(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_isDeprecationWarning___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_getDeprecatedNewName(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_getDeprecatedNewName___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_none_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_none_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_ident_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_ident_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_custom_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_custom_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Linter_mkReplacementHint___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Replace the deprecated name:"};
static const lean_object* l_Lean_Linter_mkReplacementHint___redArg___closed__0 = (const lean_object*)&l_Lean_Linter_mkReplacementHint___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Linter_mkReplacementHint___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_mkReplacementHint___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_mkReplacementHint___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_mkReplacementHint___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_mkReplacementHint(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_mkReplacementHint___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_beq___at___00List_beq___at___00Lean_Linter_mkIdentHint_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_beq___at___00List_beq___at___00Lean_Linter_mkIdentHint_spec__0_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_beq___at___00Lean_Linter_mkIdentHint_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_beq___at___00Lean_Linter_mkIdentHint_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_mkIdentHint(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_mkIdentHint___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Linter_checkDeprecated_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Linter_checkDeprecated___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "` has been deprecated"};
static const lean_object* l_Lean_Linter_checkDeprecated___closed__0 = (const lean_object*)&l_Lean_Linter_checkDeprecated___closed__0_value;
static lean_once_cell_t l_Lean_Linter_checkDeprecated___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_checkDeprecated___closed__1;
static const lean_string_object l_Lean_Linter_checkDeprecated___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = ": Use `"};
static const lean_object* l_Lean_Linter_checkDeprecated___closed__2 = (const lean_object*)&l_Lean_Linter_checkDeprecated___closed__2_value;
static lean_once_cell_t l_Lean_Linter_checkDeprecated___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_checkDeprecated___closed__3;
static const lean_string_object l_Lean_Linter_checkDeprecated___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 58, .m_capacity = 58, .m_length = 57, .m_data = "` is protected. References to this constant must include "};
static const lean_object* l_Lean_Linter_checkDeprecated___closed__4 = (const lean_object*)&l_Lean_Linter_checkDeprecated___closed__4_value;
static lean_once_cell_t l_Lean_Linter_checkDeprecated___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_checkDeprecated___closed__5;
static const lean_string_object l_Lean_Linter_checkDeprecated___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "its prefix `"};
static const lean_object* l_Lean_Linter_checkDeprecated___closed__6 = (const lean_object*)&l_Lean_Linter_checkDeprecated___closed__6_value;
static lean_once_cell_t l_Lean_Linter_checkDeprecated___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_checkDeprecated___closed__7;
static const lean_string_object l_Lean_Linter_checkDeprecated___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "` even when inside its namespace."};
static const lean_object* l_Lean_Linter_checkDeprecated___closed__8 = (const lean_object*)&l_Lean_Linter_checkDeprecated___closed__8_value;
static lean_once_cell_t l_Lean_Linter_checkDeprecated___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_checkDeprecated___closed__9;
static const lean_ctor_object l_Lean_Linter_checkDeprecated___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___closed__0_value)}};
static const lean_object* l_Lean_Linter_checkDeprecated___closed__10 = (const lean_object*)&l_Lean_Linter_checkDeprecated___closed__10_value;
static const lean_ctor_object l_Lean_Linter_checkDeprecated___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Linter_checkDeprecated___closed__10_value)}};
static const lean_object* l_Lean_Linter_checkDeprecated___closed__11 = (const lean_object*)&l_Lean_Linter_checkDeprecated___closed__11_value;
static const lean_string_object l_Lean_Linter_checkDeprecated___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 86, .m_capacity = 86, .m_length = 85, .m_data = "The updated constant is in a different namespace. Dot notation may need to be changed"};
static const lean_object* l_Lean_Linter_checkDeprecated___closed__12 = (const lean_object*)&l_Lean_Linter_checkDeprecated___closed__12_value;
static lean_once_cell_t l_Lean_Linter_checkDeprecated___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_checkDeprecated___closed__13;
static const lean_string_object l_Lean_Linter_checkDeprecated___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "."};
static const lean_object* l_Lean_Linter_checkDeprecated___closed__14 = (const lean_object*)&l_Lean_Linter_checkDeprecated___closed__14_value;
static lean_once_cell_t l_Lean_Linter_checkDeprecated___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_checkDeprecated___closed__15;
static const lean_string_object l_Lean_Linter_checkDeprecated___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = " (e.g., from `x."};
static const lean_object* l_Lean_Linter_checkDeprecated___closed__16 = (const lean_object*)&l_Lean_Linter_checkDeprecated___closed__16_value;
static lean_once_cell_t l_Lean_Linter_checkDeprecated___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_checkDeprecated___closed__17;
static const lean_string_object l_Lean_Linter_checkDeprecated___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "` to `"};
static const lean_object* l_Lean_Linter_checkDeprecated___closed__18 = (const lean_object*)&l_Lean_Linter_checkDeprecated___closed__18_value;
static lean_once_cell_t l_Lean_Linter_checkDeprecated___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_checkDeprecated___closed__19;
static const lean_string_object l_Lean_Linter_checkDeprecated___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " x`)"};
static const lean_object* l_Lean_Linter_checkDeprecated___closed__20 = (const lean_object*)&l_Lean_Linter_checkDeprecated___closed__20_value;
static lean_once_cell_t l_Lean_Linter_checkDeprecated___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_checkDeprecated___closed__21;
static const lean_string_object l_Lean_Linter_checkDeprecated___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "at least the last component `"};
static const lean_object* l_Lean_Linter_checkDeprecated___closed__22 = (const lean_object*)&l_Lean_Linter_checkDeprecated___closed__22_value;
static lean_once_cell_t l_Lean_Linter_checkDeprecated___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_checkDeprecated___closed__23;
static const lean_string_object l_Lean_Linter_checkDeprecated___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "` of "};
static const lean_object* l_Lean_Linter_checkDeprecated___closed__24 = (const lean_object*)&l_Lean_Linter_checkDeprecated___closed__24_value;
static lean_once_cell_t l_Lean_Linter_checkDeprecated___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_checkDeprecated___closed__25;
static const lean_string_object l_Lean_Linter_checkDeprecated___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ": "};
static const lean_object* l_Lean_Linter_checkDeprecated___closed__26 = (const lean_object*)&l_Lean_Linter_checkDeprecated___closed__26_value;
static lean_once_cell_t l_Lean_Linter_checkDeprecated___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_checkDeprecated___closed__27;
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_checkDeprecated(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_checkDeprecated___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Linter_checkDeprecated_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_checkDeprecatedAt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_checkDeprecatedAt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Linter_mkListRemovalSuggestion_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Linter_mkListRemovalSuggestion_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Linter_mkListRemovalSuggestion___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___closed__0_value)}};
static const lean_object* l_Lean_Linter_mkListRemovalSuggestion___redArg___closed__0 = (const lean_object*)&l_Lean_Linter_mkListRemovalSuggestion___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Linter_mkListRemovalSuggestion___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*6 + 0, .m_other = 6, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Linter_mkListRemovalSuggestion___redArg___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Linter_mkListRemovalSuggestion___redArg___closed__1 = (const lean_object*)&l_Lean_Linter_mkListRemovalSuggestion___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_mkListRemovalSuggestion___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_mkListRemovalSuggestion___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_mkListRemovalSuggestion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_mkListRemovalSuggestion___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_ownerType_x3f_spec__0(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_ownerType_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_ownerType_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_ownerType_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Linter_checkDeprecatedAutomationAttr___lam__0(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_checkDeprecatedAutomationAttr___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Linter_checkDeprecatedAutomationAttr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "` is deprecated, but the `["};
static const lean_object* l_Lean_Linter_checkDeprecatedAutomationAttr___closed__0 = (const lean_object*)&l_Lean_Linter_checkDeprecatedAutomationAttr___closed__0_value;
static lean_once_cell_t l_Lean_Linter_checkDeprecatedAutomationAttr___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_checkDeprecatedAutomationAttr___closed__1;
static const lean_string_object l_Lean_Linter_checkDeprecatedAutomationAttr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "]` attribute lets automation use it without a deprecation warning"};
static const lean_object* l_Lean_Linter_checkDeprecatedAutomationAttr___closed__2 = (const lean_object*)&l_Lean_Linter_checkDeprecatedAutomationAttr___closed__2_value;
static lean_once_cell_t l_Lean_Linter_checkDeprecatedAutomationAttr___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_checkDeprecatedAutomationAttr___closed__3;
static const lean_string_object l_Lean_Linter_checkDeprecatedAutomationAttr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 136, .m_capacity = 136, .m_length = 135, .m_data = "Removing the attribute may break proofs that rely on it. If it needs to be kept for now, this warning can be disabled with `set_option "};
static const lean_object* l_Lean_Linter_checkDeprecatedAutomationAttr___closed__4 = (const lean_object*)&l_Lean_Linter_checkDeprecatedAutomationAttr___closed__4_value;
static lean_once_cell_t l_Lean_Linter_checkDeprecatedAutomationAttr___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_checkDeprecatedAutomationAttr___closed__5;
static const lean_string_object l_Lean_Linter_checkDeprecatedAutomationAttr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = " false in`"};
static const lean_object* l_Lean_Linter_checkDeprecatedAutomationAttr___closed__6 = (const lean_object*)&l_Lean_Linter_checkDeprecatedAutomationAttr___closed__6_value;
static lean_once_cell_t l_Lean_Linter_checkDeprecatedAutomationAttr___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_checkDeprecatedAutomationAttr___closed__7;
static const lean_string_object l_Lean_Linter_checkDeprecatedAutomationAttr___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Remove the attribute:"};
static const lean_object* l_Lean_Linter_checkDeprecatedAutomationAttr___closed__8 = (const lean_object*)&l_Lean_Linter_checkDeprecatedAutomationAttr___closed__8_value;
static lean_once_cell_t l_Lean_Linter_checkDeprecatedAutomationAttr___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_checkDeprecatedAutomationAttr___closed__9;
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_checkDeprecatedAutomationAttr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_checkDeprecatedAutomationAttr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__0_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 24, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 1, 1, 0),LEAN_SCALAR_PTR_LITERAL(1, 1, 0, 1, 1, 1, 2, 1),LEAN_SCALAR_PTR_LITERAL(1, 1, 1, 0, 1, 0, 0, 0)}};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__0_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__0_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__1_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static uint64_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__1_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__2_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__2_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2____boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))} };
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__spec__0(lean_object* v_name_1_, lean_object* v_decl_2_, lean_object* v_ref_3_){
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
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_16_, lean_object* v_decl_17_, lean_object* v_ref_18_, lean_object* v_a_19_){
_start:
{
lean_object* v_res_20_; 
{
struct lean_results_1 _res = l_Lean_Option_register___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__spec__0(v_name_16_, v_decl_17_, v_ref_18_);
v_res_20_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_20_, 0, _res.v0);
}
lean_dec_ref(v_decl_17_);
return v_res_20_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___x_42_; 
v___x_40_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__2_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4_));
v___x_41_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4_));
v___x_42_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__spec__0(v___x_40_, v___x_41_, v___x_42_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4____boxed(lean_object* v_a_45_){
_start:
{
lean_object* v_res_46_; 
{
struct lean_results_1 _res = l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4_();
v_res_46_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_46_, 0, _res.v0);
}
return v_res_46_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_651724526____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_65_; lean_object* v___x_66_; lean_object* v___x_67_; 
v___x_65_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_Deprecated_651724526____hygCtx___hyg_4_));
v___x_66_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__3_00___x40_Lean_Linter_Deprecated_651724526____hygCtx___hyg_4_));
v___x_67_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_Deprecated_651724526____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__spec__0(v___x_65_, v___x_66_, v___x_67_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_651724526____hygCtx___hyg_4____boxed(lean_object* v_a_70_){
_start:
{
lean_object* v_res_71_; 
{
struct lean_results_1 _res = l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_651724526____hygCtx___hyg_4_();
v_res_71_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_71_, 0, _res.v0);
}
return v_res_71_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_448960154____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_90_; lean_object* v___x_91_; lean_object* v___x_92_; 
v___x_90_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_Deprecated_448960154____hygCtx___hyg_4_));
v___x_91_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__3_00___x40_Lean_Linter_Deprecated_448960154____hygCtx___hyg_4_));
v___x_92_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_Deprecated_448960154____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__spec__0(v___x_90_, v___x_91_, v___x_92_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_448960154____hygCtx___hyg_4____boxed(lean_object* v_a_95_){
_start:
{
lean_object* v_res_96_; 
{
struct lean_results_1 _res = l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_448960154____hygCtx___hyg_4_();
v_res_96_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_96_, 0, _res.v0);
}
return v_res_96_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate_spec__1(lean_object* v_a_101_){
_start:
{
lean_object* v___x_102_; 
v___x_102_ = lean_nat_to_int(v_a_101_);
return v___x_102_;
}
}
LEAN_EXPORT lean_object* l_Int_cast___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate_spec__2(lean_object* v_a_103_){
_start:
{
lean_object* v___x_104_; 
v___x_104_ = l_Rat_ofInt(v_a_103_);
return v___x_104_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___lam__0___closed__0(void){
_start:
{
lean_object* v___x_105_; lean_object* v___x_106_; 
v___x_105_ = lean_unsigned_to_nat(1000000000u);
v___x_106_ = lean_nat_to_int(v___x_105_);
return v___x_106_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___lam__0(lean_object* v_tz_107_, lean_object* v_a_108_, lean_object* v___x_109_, lean_object* v_x_110_){
_start:
{
lean_object* v_offset_111_; lean_object* v_second_112_; lean_object* v_nano_113_; lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v___x_116_; lean_object* v_nanos_117_; lean_object* v___x_118_; lean_object* v_nanos_119_; lean_object* v___x_120_; lean_object* v___x_121_; lean_object* v___x_122_; 
v_offset_111_ = lean_ctor_get(v_tz_107_, 0);
v_second_112_ = lean_ctor_get(v_a_108_, 0);
v_nano_113_ = lean_ctor_get(v_a_108_, 1);
v___x_114_ = lean_nat_to_int(v___x_109_);
v___x_115_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___lam__0___closed__0, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___lam__0___closed__0_once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___lam__0___closed__0);
v___x_116_ = lean_int_mul(v_second_112_, v___x_115_);
v_nanos_117_ = lean_int_add(v___x_116_, v_nano_113_);
lean_dec(v___x_116_);
v___x_118_ = lean_int_mul(v_offset_111_, v___x_115_);
v_nanos_119_ = lean_int_add(v___x_118_, v___x_114_);
lean_dec(v___x_114_);
lean_dec(v___x_118_);
v___x_120_ = lean_int_add(v_nanos_117_, v_nanos_119_);
lean_dec(v_nanos_119_);
lean_dec(v_nanos_117_);
v___x_121_ = l_Std_Time_Duration_ofNanoseconds(v___x_120_);
lean_dec(v___x_120_);
v___x_122_ = l_Std_Time_PlainDateTime_ofWallTime(v___x_121_);
return v___x_122_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___lam__0___boxed(lean_object* v_tz_123_, lean_object* v_a_124_, lean_object* v___x_125_, lean_object* v_x_126_){
_start:
{
lean_object* v_res_127_; 
v_res_127_ = l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___lam__0(v_tz_123_, v_a_124_, v___x_125_, v_x_126_);
lean_dec_ref(v_a_124_);
lean_dec_ref(v_tz_123_);
return v_res_127_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___closed__0(void){
_start:
{
lean_object* v___x_128_; lean_object* v___x_129_; 
v___x_128_ = lean_unsigned_to_nat(0u);
v___x_129_ = lean_nat_to_int(v___x_128_);
return v___x_129_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___closed__3(void){
_start:
{
lean_object* v___x_133_; lean_object* v___x_134_; lean_object* v___x_135_; 
v___x_133_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___closed__2));
v___x_134_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___closed__0, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___closed__0_once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___closed__0);
v___x_135_ = l_Std_Time_TimeZone_ZoneRules_fixedOffsetZone(v___x_134_, v___x_133_, v___x_133_);
return v___x_135_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate(){
_start:
{
lean_object* v___x_150_; 
v___x_150_ = lean_get_current_time();
if (lean_ptr_tag(v___x_150_) == 0)
{
lean_object* v_a_151_; lean_object* v___y_152_; uint8_t v___y_153_; 
v_a_151_ = lean_ctor_get(v___x_150_, 0);
lean_inc(v_a_151_);
lean_dec_ref_known(v___x_150_, 1);
{
struct lean_results_1 _res = l_Std_Time_Database_defaultGetLocalZoneRules();
v___y_152_ = _res.v0;
v___y_153_ = _res.v1;
}
if (v___y_153_ == 0)
{
lean_object* v___x_154_; lean_object* v___x_155_; lean_object* v_offset_156_; lean_object* v_second_157_; lean_object* v_nano_158_; lean_object* v___x_159_; lean_object* v___x_160_; lean_object* v___x_161_; lean_object* v_nanos_162_; lean_object* v___x_163_; lean_object* v_nanos_164_; lean_object* v___x_165_; lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v_date_168_; uint8_t v_tag_169_; 
v___x_154_ = l_Std_Time_TimeZone_ZoneRules_findLocalTimeTypeForTimestamp(v___y_152_, v_a_151_);
v___x_155_ = l_Std_Time_TimeZone_LocalTimeType_getTimeZone(v___x_154_);
lean_dec_ref(v___x_154_);
v_offset_156_ = lean_ctor_get(v___x_155_, 0);
lean_inc(v_offset_156_);
lean_dec_ref(v___x_155_);
v_second_157_ = lean_ctor_get(v_a_151_, 0);
lean_inc(v_second_157_);
v_nano_158_ = lean_ctor_get(v_a_151_, 1);
lean_inc(v_nano_158_);
lean_dec(v_a_151_);
v___x_159_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___closed__0, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___closed__0_once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___closed__0);
v___x_160_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___lam__0___closed__0, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___lam__0___closed__0_once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___lam__0___closed__0);
v___x_161_ = lean_int_mul(v_second_157_, v___x_160_);
lean_dec(v_second_157_);
v_nanos_162_ = lean_int_add(v___x_161_, v_nano_158_);
lean_dec(v_nano_158_);
lean_dec(v___x_161_);
v___x_163_ = lean_int_mul(v_offset_156_, v___x_160_);
lean_dec(v_offset_156_);
v_nanos_164_ = lean_int_add(v___x_163_, v___x_159_);
lean_dec(v___x_163_);
v___x_165_ = lean_int_add(v_nanos_162_, v_nanos_164_);
lean_dec(v_nanos_164_);
lean_dec(v_nanos_162_);
v___x_166_ = l_Std_Time_Duration_ofNanoseconds(v___x_165_);
lean_dec(v___x_165_);
v___x_167_ = l_Std_Time_PlainDateTime_ofWallTime(v___x_166_);
v_date_168_ = lean_ctor_get(v___x_167_, 0);
lean_inc_ref(v_date_168_);
lean_dec_ref(v___x_167_);
v_tag_169_ = 0;
struct lean_results_1 _res = {v_date_168_, v_tag_169_};
return _res;
}
else
{
lean_dec(v___y_152_);
lean_dec(v_a_151_);
goto v___jp_137_;
}
}
else
{
lean_dec_ref_known(v___x_150_, 1);
goto v___jp_137_;
}
v___jp_137_:
{
lean_object* v___x_138_; 
v___x_138_ = lean_get_current_time();
if (lean_ptr_tag(v___x_138_) == 0)
{
lean_object* v_a_139_; lean_object* v___x_140_; lean_object* v___x_141_; lean_object* v_tz_142_; lean_object* v___f_143_; lean_object* v___x_144_; lean_object* v___x_145_; lean_object* v_date_146_; uint8_t v_tag_147_; 
v_a_139_ = lean_ctor_get(v___x_138_, 0);
lean_inc(v_a_139_);
lean_dec_ref_known(v___x_138_, 1);
v___x_140_ = lean_unsigned_to_nat(0u);
v___x_141_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___closed__3, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___closed__3_once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___closed__3);
v_tz_142_ = l_Std_Time_TimeZone_ZoneRules_timezoneAt(v___x_141_, v_a_139_);
v___f_143_ = lean_alloc_closure((void*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___lam__0___boxed), 4, 3);
lean_closure_set(v___f_143_, 0, v_tz_142_);
lean_closure_set(v___f_143_, 1, v_a_139_);
lean_closure_set(v___f_143_, 2, v___x_140_);
v___x_144_ = lean_mk_thunk(v___f_143_);
v___x_145_ = lean_thunk_get_own(v___x_144_);
lean_dec_ref(v___x_144_);
v_date_146_ = lean_ctor_get(v___x_145_, 0);
lean_inc_ref(v_date_146_);
lean_dec(v___x_145_);
v_tag_147_ = 0;
struct lean_results_1 _res = {v_date_146_, v_tag_147_};
return _res;
}
else
{
lean_object* v_a_148_; uint8_t v_tag_149_; 
v_a_148_ = lean_ctor_get(v___x_138_, 0);
lean_inc(v_a_148_);
lean_dec_ref_known(v___x_138_, 1);
v_tag_149_ = 1;
struct lean_results_1 _res = {v_a_148_, v_tag_149_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___boxed(lean_object* v_a_170_){
_start:
{
lean_object* v_res_171_; 
{
struct lean_results_1 _res = l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate();
v_res_171_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_171_, 0, _res.v0);
}
return v_res_171_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate_spec__0(lean_object* v_a_172_){
_start:
{
lean_object* v___x_173_; lean_object* v___x_174_; 
v___x_173_ = lean_nat_to_int(v_a_172_);
v___x_174_ = l_Rat_ofInt(v___x_173_);
return v___x_174_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_mkSinceHint___lam__0(lean_object* v___x_176_, lean_object* v_x_177_){
_start:
{
lean_object* v___x_178_; lean_object* v___x_179_; 
v___x_178_ = ((lean_object*)(l_Lean_Linter_mkSinceHint___lam__0___closed__0));
v___x_179_ = lean_string_append(v___x_178_, v___x_176_);
return v___x_179_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_mkSinceHint___lam__0___boxed(lean_object* v___x_180_, lean_object* v_x_181_){
_start:
{
lean_object* v_res_182_; 
v_res_182_ = l_Lean_Linter_mkSinceHint___lam__0(v___x_180_, v_x_181_);
lean_dec_ref(v_x_181_);
lean_dec_ref(v___x_180_);
return v_res_182_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_mkSinceHint(lean_object* v_stx_191_, lean_object* v_a_192_, lean_object* v_a_193_){
_start:
{
uint8_t v___x_195_; lean_object* v___x_196_; 
v___x_195_ = 1;
v___x_196_ = l_Lean_Syntax_getTailPos_x3f(v_stx_191_, v___x_195_);
if (lean_obj_tag(v___x_196_) == 1)
{
lean_object* v_val_197_; lean_object* v___x_199_; uint8_t v_isShared_200_; uint8_t v_isSharedCheck_239_; 
v_val_197_ = lean_ctor_get(v___x_196_, 0);
v_isSharedCheck_239_ = !lean_is_exclusive(v___x_196_);
if (v_isSharedCheck_239_ == 0)
{
v___x_199_ = v___x_196_;
v_isShared_200_ = v_isSharedCheck_239_;
goto v_resetjp_198_;
}
else
{
lean_inc(v_val_197_);
lean_dec(v___x_196_);
v___x_199_ = lean_box(0);
v_isShared_200_ = v_isSharedCheck_239_;
goto v_resetjp_198_;
}
v_resetjp_198_:
{
lean_object* v_ref_201_; lean_object* v___y_202_; uint8_t v___y_203_; 
v_ref_201_ = lean_ctor_get(v_a_192_, 2);
{
struct lean_results_1 _res = l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate();
v___y_202_ = _res.v0;
v___y_203_ = _res.v1;
}
if (v___y_203_ == 0)
{
lean_object* v___x_204_; lean_object* v___x_205_; lean_object* v___x_206_; lean_object* v___x_207_; lean_object* v___x_208_; lean_object* v___f_209_; lean_object* v___x_210_; lean_object* v___x_211_; lean_object* v___x_212_; lean_object* v___x_213_; lean_object* v___x_214_; lean_object* v___x_215_; lean_object* v___x_216_; lean_object* v___x_218_; 
v___x_204_ = ((lean_object*)(l_Lean_Linter_mkSinceHint___closed__0));
v___x_205_ = l_Std_Time_PlainDate_toLeanDateString(v___y_202_);
v___x_206_ = lean_string_append(v___x_204_, v___x_205_);
lean_dec_ref(v___x_205_);
v___x_207_ = ((lean_object*)(l_Lean_Linter_mkSinceHint___closed__1));
v___x_208_ = lean_string_append(v___x_206_, v___x_207_);
lean_inc_ref(v___x_208_);
v___f_209_ = lean_alloc_closure((void*)(l_Lean_Linter_mkSinceHint___lam__0___boxed), 2, 1);
lean_closure_set(v___f_209_, 0, v___x_208_);
v___x_210_ = ((lean_object*)(l_Lean_Linter_mkSinceHint___closed__4));
v___x_211_ = ((lean_object*)(l_Lean_Linter_mkSinceHint___closed__5));
v___x_212_ = lean_string_append(v___x_211_, v___x_208_);
v___x_213_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_213_, 0, v___x_212_);
v___x_214_ = lean_box(0);
v___x_215_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_215_, 0, v___x_208_);
v___x_216_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_216_, 0, v___x_215_);
if (v_isShared_200_ == 0)
{
lean_ctor_set(v___x_199_, 0, v___x_216_);
v___x_218_ = v___x_199_;
goto v_reusejp_217_;
}
else
{
lean_object* v_reuseFailAlloc_233_; 
v_reuseFailAlloc_233_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_233_, 0, v___x_216_);
v___x_218_ = v_reuseFailAlloc_233_;
goto v_reusejp_217_;
}
v_reusejp_217_:
{
lean_object* v___x_219_; lean_object* v___x_220_; lean_object* v___x_221_; lean_object* v___x_222_; lean_object* v___x_223_; uint8_t v___x_224_; lean_object* v___x_225_; lean_object* v___x_226_; lean_object* v___x_227_; lean_object* v___x_228_; lean_object* v___x_229_; uint8_t v___x_230_; lean_object* v___y_231_; uint8_t v___y_232_; 
v___x_219_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_219_, 0, v___f_209_);
v___x_220_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_220_, 0, v___x_213_);
lean_ctor_set(v___x_220_, 1, v___x_214_);
lean_ctor_set(v___x_220_, 2, v___x_214_);
lean_ctor_set(v___x_220_, 3, v___x_214_);
lean_ctor_set(v___x_220_, 4, v___x_218_);
lean_ctor_set(v___x_220_, 5, v___x_219_);
lean_inc(v_val_197_);
v___x_221_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_221_, 0, v_val_197_);
lean_ctor_set(v___x_221_, 1, v_val_197_);
v___x_222_ = l_Lean_Syntax_ofRange(v___x_221_, v___x_195_);
v___x_223_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_223_, 0, v___x_222_);
v___x_224_ = 4;
v___x_225_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_225_, 0, v___x_220_);
lean_ctor_set(v___x_225_, 1, v___x_223_);
lean_ctor_set(v___x_225_, 2, v___x_214_);
lean_ctor_set_uint8(v___x_225_, sizeof(void*)*3, v___x_224_);
v___x_226_ = lean_unsigned_to_nat(1u);
v___x_227_ = lean_mk_empty_array_with_capacity(v___x_226_);
v___x_228_ = lean_array_push(v___x_227_, v___x_225_);
v___x_229_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_229_, 0, v_stx_191_);
v___x_230_ = 0;
{
struct lean_results_1 _res = l_Lean_MessageData_hint(v___x_210_, v___x_228_, v___x_229_, v___x_214_, v___x_230_, v_a_192_, v_a_193_);
v___y_231_ = _res.v0;
v___y_232_ = _res.v1;
}
lean_dec_ref(v___x_228_);
struct lean_results_1 _res = {v___y_231_, v___y_232_};
return _res;
}
}
else
{
lean_object* v___x_234_; lean_object* v___x_235_; lean_object* v___x_236_; lean_object* v___x_237_; uint8_t v_tag_238_; 
lean_del_object(v___x_199_);
lean_dec(v_val_197_);
lean_dec(v_stx_191_);
v___x_234_ = lean_io_error_to_string(v___y_202_);
v___x_235_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_235_, 0, v___x_234_);
v___x_236_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_236_, 0, v___x_235_);
lean_inc(v_ref_201_);
v___x_237_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_237_, 0, v_ref_201_);
lean_ctor_set(v___x_237_, 1, v___x_236_);
v_tag_238_ = 1;
struct lean_results_1 _res = {v___x_237_, v_tag_238_};
return _res;
}
}
}
else
{
lean_object* v___x_240_; uint8_t v_tag_241_; 
lean_dec(v___x_196_);
lean_dec(v_stx_191_);
v___x_240_ = l_Lean_MessageData_nil;
v_tag_241_ = 0;
struct lean_results_1 _res = {v___x_240_, v_tag_241_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_mkSinceHint___boxed(lean_object* v_stx_242_, lean_object* v_a_243_, lean_object* v_a_244_, lean_object* v_a_245_){
_start:
{
lean_object* v_res_246_; 
{
struct lean_results_1 _res = l_Lean_Linter_mkSinceHint(v_stx_242_, v_a_243_, v_a_244_);
v_res_246_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_246_, 0, _res.v0);
}
lean_dec(v_a_244_);
lean_dec_ref(v_a_243_);
return v_res_246_;
}
}
LEAN_EXPORT lean_object* l_List_mapIdx_go___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_areTypesReduciblyDefEq_spec__0(lean_object* v_a_250_, lean_object* v_a_251_){
_start:
{
if (!lean_is_scalar(v_a_250_))
{
lean_object* v_tail_253_; lean_object* v___x_254_; lean_object* v___x_255_; lean_object* v___x_256_; lean_object* v___x_257_; lean_object* v___x_258_; 
v_tail_253_ = lean_ctor_get(v_a_250_, 1);
v___x_254_ = lean_array_get_size(v_a_251_);
v___x_255_ = ((lean_object*)(l_List_mapIdx_go___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_areTypesReduciblyDefEq_spec__0___closed__1));
v___x_256_ = l_Lean_Name_num___override(v___x_255_, v___x_254_);
v___x_257_ = l_Lean_mkLevelParam(v___x_256_);
v___x_258_ = lean_array_push(v_a_251_, v___x_257_);
v_a_250_ = v_tail_253_;
v_a_251_ = v___x_258_;
goto _start;
}
else
{
lean_object* v___x_252_; 
v___x_252_ = lean_array_to_list(v_a_251_);
return v___x_252_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapIdx_go___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_areTypesReduciblyDefEq_spec__0___boxed(lean_object* v_a_260_, lean_object* v_a_261_){
_start:
{
lean_object* v_res_262_; 
v_res_262_ = l_List_mapIdx_go___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_areTypesReduciblyDefEq_spec__0(v_a_260_, v_a_261_);
lean_dec(v_a_260_);
return v_res_262_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Linter_Deprecated_0__Lean_Linter_areTypesReduciblyDefEq(lean_object* v_decl_u2081_265_, lean_object* v_decl_u2082_266_, lean_object* v_a_267_, lean_object* v_a_268_, lean_object* v_a_269_, lean_object* v_a_270_){
_start:
{
lean_object* v___y_273_; lean_object* v_levelParams_278_; lean_object* v_levelParams_279_; lean_object* v___x_280_; lean_object* v___x_281_; uint8_t v___x_282_; 
v_levelParams_278_ = lean_ctor_get(v_decl_u2081_265_, 1);
v_levelParams_279_ = lean_ctor_get(v_decl_u2082_266_, 1);
v___x_280_ = l_List_lengthTR___redArg(v_levelParams_278_);
v___x_281_ = l_List_lengthTR___redArg(v_levelParams_279_);
v___x_282_ = lean_nat_dec_eq(v___x_280_, v___x_281_);
lean_dec(v___x_281_);
lean_dec(v___x_280_);
if (v___x_282_ == 0)
{
uint8_t v_tag_283_; lean_object* v___x_284_; 
v_tag_283_ = 0;
v___x_284_ = lean_box(v___x_282_);
struct lean_results_1 _res = {v___x_284_, v_tag_283_};
return _res;
}
else
{
lean_object* v___x_285_; uint8_t v_transparency_286_; lean_object* v___x_287_; lean_object* v_levels_288_; lean_object* v_type_u2081_289_; lean_object* v_type_u2082_290_; uint8_t v___x_291_; uint8_t v___x_292_; 
v___x_285_ = l_Lean_Meta_Context_config(v_a_267_);
v_transparency_286_ = lean_ctor_get_uint8(v___x_285_, 9);
lean_dec_ref(v___x_285_);
v___x_287_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_areTypesReduciblyDefEq___closed__0));
v_levels_288_ = l_List_mapIdx_go___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_areTypesReduciblyDefEq_spec__0(v_levelParams_278_, v___x_287_);
v_type_u2081_289_ = l_Lean_ConstantVal_instantiateTypeLevelParams(v_decl_u2081_265_, v_levels_288_);
v_type_u2082_290_ = l_Lean_ConstantVal_instantiateTypeLevelParams(v_decl_u2082_266_, v_levels_288_);
lean_dec(v_levels_288_);
v___x_291_ = 2;
v___x_292_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_286_, v___x_291_);
if (v___x_292_ == 0)
{
lean_object* v_keyedConfig_293_; uint8_t v_trackZetaDelta_294_; lean_object* v_zetaDeltaSet_295_; lean_object* v_lctx_296_; lean_object* v_localInstances_297_; lean_object* v_defEqCtx_x3f_298_; lean_object* v_synthPendingDepth_299_; lean_object* v_customCanUnfoldPredicate_x3f_300_; uint8_t v_univApprox_301_; uint8_t v_inTypeClassResolution_302_; uint8_t v_cacheInferType_303_; lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v___x_306_; 
v_keyedConfig_293_ = lean_ctor_get(v_a_267_, 0);
v_trackZetaDelta_294_ = lean_ctor_get_uint8(v_a_267_, sizeof(void*)*7);
v_zetaDeltaSet_295_ = lean_ctor_get(v_a_267_, 1);
v_lctx_296_ = lean_ctor_get(v_a_267_, 2);
v_localInstances_297_ = lean_ctor_get(v_a_267_, 3);
v_defEqCtx_x3f_298_ = lean_ctor_get(v_a_267_, 4);
v_synthPendingDepth_299_ = lean_ctor_get(v_a_267_, 5);
v_customCanUnfoldPredicate_x3f_300_ = lean_ctor_get(v_a_267_, 6);
v_univApprox_301_ = lean_ctor_get_uint8(v_a_267_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_302_ = lean_ctor_get_uint8(v_a_267_, sizeof(void*)*7 + 2);
v_cacheInferType_303_ = lean_ctor_get_uint8(v_a_267_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_293_);
v___x_304_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_291_, v_keyedConfig_293_);
lean_inc(v_customCanUnfoldPredicate_x3f_300_);
lean_inc(v_synthPendingDepth_299_);
lean_inc(v_defEqCtx_x3f_298_);
lean_inc_ref(v_localInstances_297_);
lean_inc_ref(v_lctx_296_);
lean_inc(v_zetaDeltaSet_295_);
v___x_305_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_305_, 0, v___x_304_);
lean_ctor_set(v___x_305_, 1, v_zetaDeltaSet_295_);
lean_ctor_set(v___x_305_, 2, v_lctx_296_);
lean_ctor_set(v___x_305_, 3, v_localInstances_297_);
lean_ctor_set(v___x_305_, 4, v_defEqCtx_x3f_298_);
lean_ctor_set(v___x_305_, 5, v_synthPendingDepth_299_);
lean_ctor_set(v___x_305_, 6, v_customCanUnfoldPredicate_x3f_300_);
lean_ctor_set_uint8(v___x_305_, sizeof(void*)*7, v_trackZetaDelta_294_);
lean_ctor_set_uint8(v___x_305_, sizeof(void*)*7 + 1, v_univApprox_301_);
lean_ctor_set_uint8(v___x_305_, sizeof(void*)*7 + 2, v_inTypeClassResolution_302_);
lean_ctor_set_uint8(v___x_305_, sizeof(void*)*7 + 3, v_cacheInferType_303_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEqGuarded(v_type_u2081_289_, v_type_u2082_290_, v___x_305_, v_a_268_, v_a_269_, v_a_270_);
v___x_306_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_306_, 0, _res.v0);
}
lean_dec_ref_known(v___x_305_, 7);
v___y_273_ = v___x_306_;
goto v___jp_272_;
}
else
{
lean_object* v___x_307_; 
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEqGuarded(v_type_u2081_289_, v_type_u2082_290_, v_a_267_, v_a_268_, v_a_269_, v_a_270_);
v___x_307_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_307_, 0, _res.v0);
}
v___y_273_ = v___x_307_;
goto v___jp_272_;
}
}
v___jp_272_:
{
if (lean_ptr_tag(v___y_273_) == 0)
{
lean_object* v_a_274_; uint8_t v_tag_275_; 
v_a_274_ = lean_ctor_get(v___y_273_, 0);
lean_inc(v_a_274_);
lean_dec_ref_known(v___y_273_, 1);
v_tag_275_ = 0;
struct lean_results_1 _res = {v_a_274_, v_tag_275_};
return _res;
}
else
{
lean_object* v_a_276_; uint8_t v_tag_277_; 
v_a_276_ = lean_ctor_get(v___y_273_, 0);
lean_inc(v_a_276_);
lean_dec_ref_known(v___y_273_, 1);
v_tag_277_ = 1;
struct lean_results_1 _res = {v_a_276_, v_tag_277_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_areTypesReduciblyDefEq___boxed(lean_object* v_decl_u2081_308_, lean_object* v_decl_u2082_309_, lean_object* v_a_310_, lean_object* v_a_311_, lean_object* v_a_312_, lean_object* v_a_313_, lean_object* v_a_314_){
_start:
{
lean_object* v_res_315_; 
{
struct lean_results_1 _res = l___private_Lean_Linter_Deprecated_0__Lean_Linter_areTypesReduciblyDefEq(v_decl_u2081_308_, v_decl_u2082_309_, v_a_310_, v_a_311_, v_a_312_, v_a_313_);
v_res_315_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_315_, 0, _res.v0);
}
lean_dec(v_a_313_);
lean_dec_ref(v_a_312_);
lean_dec(v_a_311_);
lean_dec_ref(v_a_310_);
lean_dec_ref(v_decl_u2082_309_);
lean_dec_ref(v_decl_u2081_308_);
return v_res_315_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__0(void){
_start:
{
lean_object* v___x_316_; 
v___x_316_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_316_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__1(void){
_start:
{
lean_object* v___x_317_; lean_object* v___x_318_; 
v___x_317_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__0);
v___x_318_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_318_, 0, v___x_317_);
return v___x_318_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg(){
_start:
{
lean_object* v___x_320_; 
v___x_320_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__1);
return v___x_320_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___boxed(lean_object* v___dummy_321_){
_start:
{
lean_object* v_res_322_; 
v_res_322_ = l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg();
return v_res_322_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___closed__0(void){
_start:
{
lean_object* v___x_323_; 
v___x_323_ = l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg();
return v___x_323_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4(lean_object* v_00_u03b2_324_){
_start:
{
lean_object* v___x_325_; 
v___x_325_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___closed__0);
return v___x_325_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6(lean_object* v_opts_326_, lean_object* v_opt_327_){
_start:
{
lean_object* v_name_328_; lean_object* v_defValue_329_; lean_object* v_map_330_; lean_object* v___x_331_; 
v_name_328_ = lean_ctor_get(v_opt_327_, 0);
v_defValue_329_ = lean_ctor_get(v_opt_327_, 1);
v_map_330_ = lean_ctor_get(v_opts_326_, 0);
v___x_331_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_330_, v_name_328_);
if (!lean_is_scalar(v___x_331_))
{
lean_object* v_val_333_; 
v_val_333_ = lean_ctor_get(v___x_331_, 0);
lean_inc(v_val_333_);
lean_dec_ref_known(v___x_331_, 1);
if (lean_obj_tag(v_val_333_) == 1)
{
uint8_t v_v_334_; 
v_v_334_ = lean_ctor_get_uint8(v_val_333_, 0);
lean_dec_ref_known(v_val_333_, 0);
return v_v_334_;
}
else
{
uint8_t v___x_335_; 
lean_dec(v_val_333_);
v___x_335_ = lean_unbox(v_defValue_329_);
return v___x_335_;
}
}
else
{
uint8_t v___x_332_; 
v___x_332_ = lean_unbox(v_defValue_329_);
return v___x_332_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6___boxed(lean_object* v_opts_336_, lean_object* v_opt_337_){
_start:
{
uint8_t v_res_338_; lean_object* v_r_339_; 
v_res_338_ = l_Lean_Option_get___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6(v_opts_336_, v_opt_337_);
lean_dec_ref(v_opt_337_);
lean_dec_ref(v_opts_336_);
v_r_339_ = lean_box(v_res_338_);
return v_r_339_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__8(lean_object* v_x_340_, lean_object* v_x_341_){
_start:
{
if (!lean_is_scalar(v_x_340_))
{
if (!lean_is_scalar(v_x_341_))
{
lean_object* v_val_345_; lean_object* v_val_346_; uint8_t v___x_347_; 
v_val_345_ = lean_ctor_get(v_x_340_, 0);
v_val_346_ = lean_ctor_get(v_x_341_, 0);
v___x_347_ = lean_name_eq(v_val_345_, v_val_346_);
return v___x_347_;
}
else
{
uint8_t v___x_344_; 
v___x_344_ = 0;
return v___x_344_;
}
}
else
{
if (!lean_is_scalar(v_x_341_))
{
uint8_t v___x_343_; 
v___x_343_ = 0;
return v___x_343_;
}
else
{
uint8_t v___x_342_; 
v___x_342_ = 1;
return v___x_342_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__8___boxed(lean_object* v_x_348_, lean_object* v_x_349_){
_start:
{
uint8_t v_res_350_; lean_object* v_r_351_; 
v_res_350_ = l_instBEqOption_beq___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__8(v_x_348_, v_x_349_);
lean_dec(v_x_349_);
lean_dec(v_x_348_);
v_r_351_ = lean_box(v_res_350_);
return v_r_351_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(lean_object* v_env_352_, lean_object* v_n_353_, lean_object* v_x_354_){
_start:
{
uint8_t v___x_355_; uint8_t v___x_356_; 
v___x_355_ = 1;
v___x_356_ = l_Lean_Environment_contains(v_env_352_, v_n_353_, v___x_355_);
return v___x_356_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2____boxed(lean_object* v_env_357_, lean_object* v_n_358_, lean_object* v_x_359_){
_start:
{
uint8_t v_res_360_; lean_object* v_r_361_; 
v_res_360_ = l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(v_env_357_, v_n_358_, v_x_359_);
lean_dec_ref(v_x_359_);
lean_dec(v_n_358_);
lean_dec_ref(v_env_357_);
v_r_361_ = lean_box(v_res_360_);
return v_r_361_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__1_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(lean_object* v_x_363_){
_start:
{
lean_object* v___x_364_; 
v___x_364_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__1___closed__0_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
return v___x_364_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__1_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2____boxed(lean_object* v_x_365_){
_start:
{
lean_object* v_res_366_; 
v_res_366_ = l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__1_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(v_x_365_);
lean_dec_ref(v_x_365_);
return v_res_366_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__2_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(lean_object* v_x_367_, lean_object* v_x_368_, lean_object* v_x_369_, lean_object* v___y_370_){
_start:
{
lean_object* v___x_372_; uint8_t v_tag_373_; 
v___x_372_ = lean_box(0);
v_tag_373_ = 0;
struct lean_results_1 _res = {v___x_372_, v_tag_373_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__2_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2____boxed(lean_object* v_x_374_, lean_object* v_x_375_, lean_object* v_x_376_, lean_object* v___y_377_, lean_object* v___y_378_){
_start:
{
lean_object* v_res_379_; 
{
struct lean_results_1 _res = l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__2_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(v_x_374_, v_x_375_, v_x_376_, v___y_377_);
v_res_379_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_379_, 0, _res.v0);
}
lean_dec(v___y_377_);
lean_dec_ref(v_x_376_);
lean_dec_ref(v_x_375_);
lean_dec(v_x_374_);
return v_res_379_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__0(void){
_start:
{
lean_object* v___x_380_; lean_object* v___x_381_; 
v___x_380_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__0);
v___x_381_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_381_, 0, v___x_380_);
return v___x_381_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__1(void){
_start:
{
lean_object* v___x_382_; lean_object* v___x_383_; lean_object* v___x_384_; 
v___x_382_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__0);
v___x_383_ = lean_unsigned_to_nat(0u);
v___x_384_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_384_, 0, v___x_383_);
lean_ctor_set(v___x_384_, 1, v___x_383_);
lean_ctor_set(v___x_384_, 2, v___x_383_);
lean_ctor_set(v___x_384_, 3, v___x_383_);
lean_ctor_set(v___x_384_, 4, v___x_382_);
lean_ctor_set(v___x_384_, 5, v___x_382_);
lean_ctor_set(v___x_384_, 6, v___x_382_);
lean_ctor_set(v___x_384_, 7, v___x_382_);
lean_ctor_set(v___x_384_, 8, v___x_382_);
lean_ctor_set(v___x_384_, 9, v___x_382_);
lean_ctor_set(v___x_384_, 10, v___x_382_);
return v___x_384_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__2(void){
_start:
{
lean_object* v___x_385_; lean_object* v___x_386_; lean_object* v___x_387_; 
v___x_385_ = lean_unsigned_to_nat(32u);
v___x_386_ = lean_mk_empty_array_with_capacity(v___x_385_);
v___x_387_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_387_, 0, v___x_386_);
return v___x_387_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3(void){
_start:
{
size_t v___x_388_; lean_object* v___x_389_; lean_object* v___x_390_; lean_object* v___x_391_; lean_object* v___x_392_; lean_object* v___x_393_; 
v___x_388_ = ((size_t)5ULL);
v___x_389_ = lean_unsigned_to_nat(0u);
v___x_390_ = lean_unsigned_to_nat(32u);
v___x_391_ = lean_mk_empty_array_with_capacity(v___x_390_);
v___x_392_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__2);
v___x_393_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_393_, 0, v___x_392_);
lean_ctor_set(v___x_393_, 1, v___x_391_);
lean_ctor_set(v___x_393_, 2, v___x_389_);
lean_ctor_set(v___x_393_, 3, v___x_389_);
lean_ctor_set_usize(v___x_393_, 4, v___x_388_);
return v___x_393_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__4(void){
_start:
{
lean_object* v___x_394_; lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v___x_397_; 
v___x_394_ = lean_box(1);
v___x_395_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3);
v___x_396_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__0);
v___x_397_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_397_, 0, v___x_396_);
lean_ctor_set(v___x_397_, 1, v___x_395_);
lean_ctor_set(v___x_397_, 2, v___x_394_);
return v___x_397_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0(lean_object* v_msgData_398_, lean_object* v___y_399_, lean_object* v___y_400_){
_start:
{
lean_object* v___x_402_; lean_object* v_toCold_403_; lean_object* v_env_404_; lean_object* v_options_405_; uint8_t v___x_406_; lean_object* v_env_407_; lean_object* v___x_408_; lean_object* v___x_409_; lean_object* v___x_410_; lean_object* v___x_411_; uint8_t v_tag_412_; 
v___x_402_ = lean_st_ref_get(v___y_400_);
v_toCold_403_ = lean_ctor_get(v___y_399_, 0);
v_env_404_ = lean_ctor_get(v___x_402_, 0);
lean_inc_ref(v_env_404_);
lean_dec(v___x_402_);
v_options_405_ = lean_ctor_get(v_toCold_403_, 2);
v___x_406_ = 0;
v_env_407_ = l_Lean_Environment_setRecordingDeps(v_env_404_, v___x_406_);
v___x_408_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__1);
v___x_409_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__4);
lean_inc_ref(v_options_405_);
v___x_410_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_410_, 0, v_env_407_);
lean_ctor_set(v___x_410_, 1, v___x_408_);
lean_ctor_set(v___x_410_, 2, v___x_409_);
lean_ctor_set(v___x_410_, 3, v_options_405_);
v___x_411_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_411_, 0, v___x_410_);
lean_ctor_set(v___x_411_, 1, v_msgData_398_);
v_tag_412_ = 0;
struct lean_results_1 _res = {v___x_411_, v_tag_412_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object* v_msgData_413_, lean_object* v___y_414_, lean_object* v___y_415_, lean_object* v___y_416_){
_start:
{
lean_object* v_res_417_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0(v_msgData_413_, v___y_414_, v___y_415_);
v_res_417_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_417_, 0, _res.v0);
}
lean_dec(v___y_415_);
lean_dec_ref(v___y_414_);
return v_res_417_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0(uint8_t v_suppressElabErrors_426_, lean_object* v_x_427_){
_start:
{
if (lean_obj_tag(v_x_427_) == 1)
{
lean_object* v_pre_428_; 
v_pre_428_ = lean_ctor_get(v_x_427_, 0);
switch(lean_obj_tag(v_pre_428_))
{
case 1:
{
lean_object* v_pre_429_; 
v_pre_429_ = lean_ctor_get(v_pre_428_, 0);
switch(lean_obj_tag(v_pre_429_))
{
case 0:
{
lean_object* v_str_430_; lean_object* v_str_431_; lean_object* v___x_432_; uint8_t v___x_433_; 
v_str_430_ = lean_ctor_get(v_x_427_, 1);
v_str_431_ = lean_ctor_get(v_pre_428_, 1);
v___x_432_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0___closed__0));
v___x_433_ = lean_string_dec_eq(v_str_431_, v___x_432_);
if (v___x_433_ == 0)
{
lean_object* v___x_434_; uint8_t v___x_435_; 
v___x_434_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0___closed__1));
v___x_435_ = lean_string_dec_eq(v_str_431_, v___x_434_);
if (v___x_435_ == 0)
{
return v___x_435_;
}
else
{
lean_object* v___x_436_; uint8_t v___x_437_; 
v___x_436_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0___closed__2));
v___x_437_ = lean_string_dec_eq(v_str_430_, v___x_436_);
if (v___x_437_ == 0)
{
return v___x_437_;
}
else
{
return v_suppressElabErrors_426_;
}
}
}
else
{
lean_object* v___x_438_; uint8_t v___x_439_; 
v___x_438_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0___closed__3));
v___x_439_ = lean_string_dec_eq(v_str_430_, v___x_438_);
if (v___x_439_ == 0)
{
return v___x_439_;
}
else
{
return v_suppressElabErrors_426_;
}
}
}
case 1:
{
lean_object* v_pre_440_; 
v_pre_440_ = lean_ctor_get(v_pre_429_, 0);
if (lean_obj_tag(v_pre_440_) == 0)
{
lean_object* v_str_441_; lean_object* v_str_442_; lean_object* v_str_443_; lean_object* v___x_444_; uint8_t v___x_445_; 
v_str_441_ = lean_ctor_get(v_x_427_, 1);
v_str_442_ = lean_ctor_get(v_pre_428_, 1);
v_str_443_ = lean_ctor_get(v_pre_429_, 1);
v___x_444_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0___closed__4));
v___x_445_ = lean_string_dec_eq(v_str_443_, v___x_444_);
if (v___x_445_ == 0)
{
return v___x_445_;
}
else
{
lean_object* v___x_446_; uint8_t v___x_447_; 
v___x_446_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0___closed__5));
v___x_447_ = lean_string_dec_eq(v_str_442_, v___x_446_);
if (v___x_447_ == 0)
{
return v___x_447_;
}
else
{
lean_object* v___x_448_; uint8_t v___x_449_; 
v___x_448_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0___closed__6));
v___x_449_ = lean_string_dec_eq(v_str_441_, v___x_448_);
if (v___x_449_ == 0)
{
return v___x_449_;
}
else
{
return v_suppressElabErrors_426_;
}
}
}
}
else
{
uint8_t v___x_450_; 
v___x_450_ = 0;
return v___x_450_;
}
}
default: 
{
uint8_t v___x_451_; 
v___x_451_ = 0;
return v___x_451_;
}
}
}
case 0:
{
lean_object* v_str_452_; lean_object* v___x_453_; uint8_t v___x_454_; 
v_str_452_ = lean_ctor_get(v_x_427_, 1);
v___x_453_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0___closed__7));
v___x_454_ = lean_string_dec_eq(v_str_452_, v___x_453_);
if (v___x_454_ == 0)
{
return v___x_454_;
}
else
{
return v_suppressElabErrors_426_;
}
}
default: 
{
uint8_t v___x_455_; 
v___x_455_ = 0;
return v___x_455_;
}
}
}
else
{
uint8_t v___x_456_; 
v___x_456_ = 0;
return v___x_456_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0___boxed(lean_object* v_suppressElabErrors_457_, lean_object* v_x_458_){
_start:
{
uint8_t v_suppressElabErrors_boxed_459_; uint8_t v_res_460_; lean_object* v_r_461_; 
v_suppressElabErrors_boxed_459_ = lean_unbox(v_suppressElabErrors_457_);
v_res_460_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0(v_suppressElabErrors_boxed_459_, v_x_458_);
lean_dec(v_x_458_);
v_r_461_ = lean_box(v_res_460_);
return v_r_461_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6(lean_object* v_ref_463_, lean_object* v_msgData_464_, uint8_t v_severity_465_, uint8_t v_isSilent_466_, lean_object* v___y_467_, lean_object* v___y_468_){
_start:
{
lean_object* v___y_471_; uint8_t v___y_472_; uint8_t v___y_473_; lean_object* v___y_474_; lean_object* v___y_475_; lean_object* v___y_476_; lean_object* v___y_477_; lean_object* v_toCold_478_; lean_object* v___y_479_; lean_object* v___y_508_; lean_object* v___y_509_; uint8_t v___y_510_; uint8_t v___y_511_; uint8_t v___y_512_; lean_object* v___y_513_; lean_object* v___y_514_; lean_object* v___y_515_; uint8_t v___y_529_; lean_object* v___y_530_; lean_object* v___y_531_; lean_object* v___y_532_; uint8_t v___y_533_; uint8_t v___y_534_; lean_object* v___y_535_; uint8_t v___y_539_; uint8_t v___y_540_; uint8_t v___x_550_; uint8_t v___y_552_; uint8_t v___x_558_; 
v___x_550_ = 2;
v___x_558_ = l_Lean_instBEqMessageSeverity_beq(v_severity_465_, v___x_550_);
if (v___x_558_ == 0)
{
v___y_552_ = v___x_558_;
goto v___jp_551_;
}
else
{
uint8_t v___x_559_; 
lean_inc_ref(v_msgData_464_);
v___x_559_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_464_);
if (v___x_559_ == 0)
{
v___y_552_ = v___x_559_;
goto v___jp_551_;
}
else
{
lean_object* v___x_560_; uint8_t v_tag_561_; 
lean_dec_ref(v_msgData_464_);
v___x_560_ = lean_box(0);
v_tag_561_ = 0;
struct lean_results_1 _res = {v___x_560_, v_tag_561_};
return _res;
}
}
v___jp_470_:
{
lean_object* v_currNamespace_480_; lean_object* v_openDecls_481_; lean_object* v___x_482_; lean_object* v___x_483_; lean_object* v___x_484_; lean_object* v___x_485_; lean_object* v_env_486_; lean_object* v_nextMacroScope_487_; lean_object* v_ngen_488_; lean_object* v_auxDeclNGen_489_; lean_object* v_traceState_490_; lean_object* v_cache_491_; lean_object* v_recordedDeps_492_; lean_object* v_messages_493_; lean_object* v_infoState_494_; lean_object* v_snapshotTasks_495_; lean_object* v___x_497_; uint8_t v_isShared_498_; uint8_t v_isSharedCheck_506_; 
v_currNamespace_480_ = lean_ctor_get(v_toCold_478_, 4);
v_openDecls_481_ = lean_ctor_get(v_toCold_478_, 5);
lean_inc(v_openDecls_481_);
lean_inc(v_currNamespace_480_);
v___x_482_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_482_, 0, v_currNamespace_480_);
lean_ctor_set(v___x_482_, 1, v_openDecls_481_);
v___x_483_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_483_, 0, v___x_482_);
lean_ctor_set(v___x_483_, 1, v___y_477_);
lean_inc_ref(v___y_471_);
lean_inc_ref(v___y_476_);
v___x_484_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_484_, 0, v___y_476_);
lean_ctor_set(v___x_484_, 1, v___y_475_);
lean_ctor_set(v___x_484_, 2, v___y_474_);
lean_ctor_set(v___x_484_, 3, v___y_471_);
lean_ctor_set(v___x_484_, 4, v___x_483_);
lean_ctor_set_uint8(v___x_484_, sizeof(void*)*5, v___y_473_);
lean_ctor_set_uint8(v___x_484_, sizeof(void*)*5 + 1, v___y_472_);
lean_ctor_set_uint8(v___x_484_, sizeof(void*)*5 + 2, v_isSilent_466_);
v___x_485_ = lean_st_ref_take(v___y_479_);
v_env_486_ = lean_ctor_get(v___x_485_, 0);
v_nextMacroScope_487_ = lean_ctor_get(v___x_485_, 1);
v_ngen_488_ = lean_ctor_get(v___x_485_, 2);
v_auxDeclNGen_489_ = lean_ctor_get(v___x_485_, 3);
v_traceState_490_ = lean_ctor_get(v___x_485_, 4);
v_cache_491_ = lean_ctor_get(v___x_485_, 5);
v_recordedDeps_492_ = lean_ctor_get(v___x_485_, 6);
v_messages_493_ = lean_ctor_get(v___x_485_, 7);
v_infoState_494_ = lean_ctor_get(v___x_485_, 8);
v_snapshotTasks_495_ = lean_ctor_get(v___x_485_, 9);
v_isSharedCheck_506_ = !lean_is_exclusive(v___x_485_);
if (v_isSharedCheck_506_ == 0)
{
v___x_497_ = v___x_485_;
v_isShared_498_ = v_isSharedCheck_506_;
goto v_resetjp_496_;
}
else
{
lean_inc(v_snapshotTasks_495_);
lean_inc(v_infoState_494_);
lean_inc(v_messages_493_);
lean_inc(v_recordedDeps_492_);
lean_inc(v_cache_491_);
lean_inc(v_traceState_490_);
lean_inc(v_auxDeclNGen_489_);
lean_inc(v_ngen_488_);
lean_inc(v_nextMacroScope_487_);
lean_inc(v_env_486_);
lean_dec(v___x_485_);
v___x_497_ = lean_box(0);
v_isShared_498_ = v_isSharedCheck_506_;
goto v_resetjp_496_;
}
v_resetjp_496_:
{
lean_object* v___x_499_; lean_object* v___x_500_; lean_object* v___x_502_; 
v___x_499_ = lean_box(0);
v___x_500_ = l_Lean_MessageLog_add(v___x_484_, v_messages_493_);
if (v_isShared_498_ == 0)
{
lean_ctor_set(v___x_497_, 7, v___x_500_);
v___x_502_ = v___x_497_;
goto v_reusejp_501_;
}
else
{
lean_object* v_reuseFailAlloc_505_; 
v_reuseFailAlloc_505_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_505_, 0, v_env_486_);
lean_ctor_set(v_reuseFailAlloc_505_, 1, v_nextMacroScope_487_);
lean_ctor_set(v_reuseFailAlloc_505_, 2, v_ngen_488_);
lean_ctor_set(v_reuseFailAlloc_505_, 3, v_auxDeclNGen_489_);
lean_ctor_set(v_reuseFailAlloc_505_, 4, v_traceState_490_);
lean_ctor_set(v_reuseFailAlloc_505_, 5, v_cache_491_);
lean_ctor_set(v_reuseFailAlloc_505_, 6, v_recordedDeps_492_);
lean_ctor_set(v_reuseFailAlloc_505_, 7, v___x_500_);
lean_ctor_set(v_reuseFailAlloc_505_, 8, v_infoState_494_);
lean_ctor_set(v_reuseFailAlloc_505_, 9, v_snapshotTasks_495_);
v___x_502_ = v_reuseFailAlloc_505_;
goto v_reusejp_501_;
}
v_reusejp_501_:
{
lean_object* v___x_503_; uint8_t v_tag_504_; 
v___x_503_ = lean_st_ref_put(v___y_479_, v___x_502_);
v_tag_504_ = 0;
struct lean_results_1 _res = {v___x_499_, v_tag_504_};
return _res;
}
}
}
v___jp_507_:
{
lean_object* v_fileName_516_; lean_object* v_fileMap_517_; lean_object* v___x_518_; lean_object* v___y_519_; uint8_t v___y_520_; lean_object* v___x_521_; lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v___x_524_; 
v_fileName_516_ = lean_ctor_get(v___y_514_, 0);
v_fileMap_517_ = lean_ctor_get(v___y_514_, 1);
v___x_518_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_464_);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0(v___x_518_, v___y_467_, v___y_468_);
v___y_519_ = _res.v0;
v___y_520_ = _res.v1;
}
lean_inc_ref_n(v_fileMap_517_, 2);
v___x_521_ = l_Lean_FileMap_toPosition(v_fileMap_517_, v___y_513_);
lean_dec(v___y_513_);
v___x_522_ = l_Lean_FileMap_toPosition(v_fileMap_517_, v___y_515_);
lean_dec(v___y_515_);
v___x_523_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_523_, 0, v___x_522_);
v___x_524_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___closed__0));
if (v___y_510_ == 0)
{
lean_dec_ref(v___y_508_);
v___y_471_ = v___x_524_;
v___y_472_ = v___y_511_;
v___y_473_ = v___y_512_;
v___y_474_ = v___x_523_;
v___y_475_ = v___x_521_;
v___y_476_ = v_fileName_516_;
v___y_477_ = v___y_519_;
v_toCold_478_ = v___y_509_;
v___y_479_ = v___y_468_;
goto v___jp_470_;
}
else
{
uint8_t v___x_525_; 
lean_inc(v___y_519_);
v___x_525_ = l_Lean_MessageData_hasTag(v___y_508_, v___y_519_);
if (v___x_525_ == 0)
{
lean_object* v___x_526_; uint8_t v_tag_527_; 
lean_dec_ref_known(v___x_523_, 1);
lean_dec_ref(v___x_521_);
lean_dec(v___y_519_);
v___x_526_ = lean_box(0);
v_tag_527_ = 0;
struct lean_results_1 _res = {v___x_526_, v_tag_527_};
return _res;
}
else
{
v___y_471_ = v___x_524_;
v___y_472_ = v___y_511_;
v___y_473_ = v___y_512_;
v___y_474_ = v___x_523_;
v___y_475_ = v___x_521_;
v___y_476_ = v_fileName_516_;
v___y_477_ = v___y_519_;
v_toCold_478_ = v___y_509_;
v___y_479_ = v___y_468_;
goto v___jp_470_;
}
}
}
v___jp_528_:
{
lean_object* v___x_536_; 
v___x_536_ = l_Lean_Syntax_getTailPos_x3f(v___y_532_, v___y_534_);
lean_dec(v___y_532_);
if (!lean_is_scalar(v___x_536_))
{
lean_object* v_val_537_; 
v_val_537_ = lean_ctor_get(v___x_536_, 0);
lean_inc(v_val_537_);
lean_dec_ref_known(v___x_536_, 1);
v___y_508_ = v___y_530_;
v___y_509_ = v___y_531_;
v___y_510_ = v___y_529_;
v___y_511_ = v___y_533_;
v___y_512_ = v___y_534_;
v___y_513_ = v___y_535_;
v___y_514_ = v___y_531_;
v___y_515_ = v_val_537_;
goto v___jp_507_;
}
else
{
lean_inc(v___y_535_);
v___y_508_ = v___y_530_;
v___y_509_ = v___y_531_;
v___y_510_ = v___y_529_;
v___y_511_ = v___y_533_;
v___y_512_ = v___y_534_;
v___y_513_ = v___y_535_;
v___y_514_ = v___y_531_;
v___y_515_ = v___y_535_;
goto v___jp_507_;
}
}
v___jp_538_:
{
lean_object* v_toCold_541_; lean_object* v_ref_542_; uint8_t v_suppressElabErrors_543_; lean_object* v___x_544_; lean_object* v___f_545_; lean_object* v_ref_546_; lean_object* v___x_547_; 
v_toCold_541_ = lean_ctor_get(v___y_467_, 0);
v_ref_542_ = lean_ctor_get(v___y_467_, 2);
v_suppressElabErrors_543_ = lean_ctor_get_uint8(v___y_467_, sizeof(void*)*3 + 2);
v___x_544_ = lean_box(v_suppressElabErrors_543_);
v___f_545_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0___boxed), 2, 1);
lean_closure_set(v___f_545_, 0, v___x_544_);
v_ref_546_ = l_Lean_replaceRef(v_ref_463_, v_ref_542_);
v___x_547_ = l_Lean_Syntax_getPos_x3f(v_ref_546_, v___y_539_);
if (!lean_is_scalar(v___x_547_))
{
lean_object* v_val_549_; 
v_val_549_ = lean_ctor_get(v___x_547_, 0);
lean_inc(v_val_549_);
lean_dec_ref_known(v___x_547_, 1);
v___y_529_ = v_suppressElabErrors_543_;
v___y_530_ = v___f_545_;
v___y_531_ = v_toCold_541_;
v___y_532_ = v_ref_546_;
v___y_533_ = v___y_540_;
v___y_534_ = v___y_539_;
v___y_535_ = v_val_549_;
goto v___jp_528_;
}
else
{
lean_object* v___x_548_; 
v___x_548_ = lean_unsigned_to_nat(0u);
v___y_529_ = v_suppressElabErrors_543_;
v___y_530_ = v___f_545_;
v___y_531_ = v_toCold_541_;
v___y_532_ = v_ref_546_;
v___y_533_ = v___y_540_;
v___y_534_ = v___y_539_;
v___y_535_ = v___x_548_;
goto v___jp_528_;
}
}
v___jp_551_:
{
uint8_t v___x_553_; uint8_t v___x_554_; 
v___x_553_ = 1;
v___x_554_ = l_Lean_instBEqMessageSeverity_beq(v_severity_465_, v___x_553_);
if (v___x_554_ == 0)
{
v___y_539_ = v___y_552_;
v___y_540_ = v_severity_465_;
goto v___jp_538_;
}
else
{
lean_object* v___x_555_; lean_object* v___x_556_; uint8_t v___x_557_; 
v___x_555_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_467_);
v___x_556_ = l_Lean_warningAsError;
v___x_557_ = l_Lean_Option_get___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6(v___x_555_, v___x_556_);
lean_dec_ref(v___x_555_);
if (v___x_557_ == 0)
{
v___y_539_ = v___y_552_;
v___y_540_ = v_severity_465_;
goto v___jp_538_;
}
else
{
v___y_539_ = v___y_552_;
v___y_540_ = v___x_550_;
goto v___jp_538_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___boxed(lean_object* v_ref_562_, lean_object* v_msgData_563_, lean_object* v_severity_564_, lean_object* v_isSilent_565_, lean_object* v___y_566_, lean_object* v___y_567_, lean_object* v___y_568_){
_start:
{
uint8_t v_severity_boxed_569_; uint8_t v_isSilent_boxed_570_; lean_object* v_res_571_; 
v_severity_boxed_569_ = lean_unbox(v_severity_564_);
v_isSilent_boxed_570_ = lean_unbox(v_isSilent_565_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6(v_ref_562_, v_msgData_563_, v_severity_boxed_569_, v_isSilent_boxed_570_, v___y_566_, v___y_567_);
v_res_571_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_571_, 0, _res.v0);
}
lean_dec(v___y_567_);
lean_dec_ref(v___y_566_);
lean_dec(v_ref_562_);
return v_res_571_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2(lean_object* v_msgData_572_, uint8_t v_severity_573_, uint8_t v_isSilent_574_, lean_object* v___y_575_, lean_object* v___y_576_){
_start:
{
lean_object* v_ref_578_; 
v_ref_578_ = lean_ctor_get(v___y_575_, 2);
return l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6(v_ref_578_, v_msgData_572_, v_severity_573_, v_isSilent_574_, v___y_575_, v___y_576_);
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2___boxed(lean_object* v_msgData_581_, lean_object* v_severity_582_, lean_object* v_isSilent_583_, lean_object* v___y_584_, lean_object* v___y_585_, lean_object* v___y_586_){
_start:
{
uint8_t v_severity_boxed_587_; uint8_t v_isSilent_boxed_588_; lean_object* v_res_589_; 
v_severity_boxed_587_ = lean_unbox(v_severity_582_);
v_isSilent_boxed_588_ = lean_unbox(v_isSilent_583_);
{
struct lean_results_1 _res = l_Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2(v_msgData_581_, v_severity_boxed_587_, v_isSilent_boxed_588_, v___y_584_, v___y_585_);
v_res_589_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_589_, 0, _res.v0);
}
lean_dec(v___y_585_);
lean_dec_ref(v___y_584_);
return v_res_589_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1(lean_object* v_msgData_590_, lean_object* v___y_591_, lean_object* v___y_592_){
_start:
{
uint8_t v___x_594_; uint8_t v___x_595_; 
v___x_594_ = 1;
v___x_595_ = 0;
return l_Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2(v_msgData_590_, v___x_594_, v___x_595_, v___y_591_, v___y_592_);
}
}
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1___boxed(lean_object* v_msgData_598_, lean_object* v___y_599_, lean_object* v___y_600_, lean_object* v___y_601_){
_start:
{
lean_object* v_res_602_; 
{
struct lean_results_1 _res = l_Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1(v_msgData_598_, v___y_599_, v___y_600_);
v_res_602_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_602_, 0, _res.v0);
}
lean_dec(v___y_600_);
lean_dec_ref(v___y_599_);
return v_res_602_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___lam__0(lean_object* v_addEntryFn_603_, lean_object* v_entry_604_, lean_object* v_s_605_){
_start:
{
lean_object* v_importedEntries_606_; lean_object* v_state_607_; lean_object* v___x_609_; uint8_t v_isShared_610_; uint8_t v_isSharedCheck_615_; 
v_importedEntries_606_ = lean_ctor_get(v_s_605_, 0);
v_state_607_ = lean_ctor_get(v_s_605_, 1);
v_isSharedCheck_615_ = !lean_is_exclusive(v_s_605_);
if (v_isSharedCheck_615_ == 0)
{
v___x_609_ = v_s_605_;
v_isShared_610_ = v_isSharedCheck_615_;
goto v_resetjp_608_;
}
else
{
lean_inc(v_state_607_);
lean_inc(v_importedEntries_606_);
lean_dec(v_s_605_);
v___x_609_ = lean_box(0);
v_isShared_610_ = v_isSharedCheck_615_;
goto v_resetjp_608_;
}
v_resetjp_608_:
{
lean_object* v_state_611_; lean_object* v___x_613_; 
v_state_611_ = lean_apply_2(v_addEntryFn_603_, v_state_607_, v_entry_604_);
if (v_isShared_610_ == 0)
{
lean_ctor_set(v___x_609_, 1, v_state_611_);
v___x_613_ = v___x_609_;
goto v_reusejp_612_;
}
else
{
lean_object* v_reuseFailAlloc_614_; 
v_reuseFailAlloc_614_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_614_, 0, v_importedEntries_606_);
lean_ctor_set(v_reuseFailAlloc_614_, 1, v_state_611_);
v___x_613_ = v_reuseFailAlloc_614_;
goto v_reusejp_612_;
}
v_reusejp_612_:
{
return v___x_613_;
}
}
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15_spec__20___redArg(lean_object* v_keys_616_, lean_object* v_k_617_, uint8_t v_miss_618_, size_t v_i_619_){
_start:
{
size_t v___x_620_; uint8_t v___x_621_; 
v___x_620_ = lean_array_size(v_keys_616_);
v___x_621_ = lean_usize_dec_lt(v_i_619_, v___x_620_);
if (v___x_621_ == 0)
{
return v_miss_618_;
}
else
{
lean_object* v_key_622_; uint8_t v___x_623_; 
v_key_622_ = lean_array_uget_borrowed(v_keys_616_, v_i_619_);
v___x_623_ = l_Lean_instBEqExtraModUse_beq(v_k_617_, v_key_622_);
if (v___x_623_ == 0)
{
size_t v___x_624_; size_t v___x_625_; 
v___x_624_ = ((size_t)1ULL);
v___x_625_ = lean_usize_add(v_i_619_, v___x_624_);
v_i_619_ = v___x_625_;
goto _start;
}
else
{
return v___x_623_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15_spec__20___redArg___boxed(lean_object* v_keys_627_, lean_object* v_k_628_, lean_object* v_miss_629_, lean_object* v_i_630_){
_start:
{
uint8_t v_miss_boxed_631_; size_t v_i_boxed_632_; uint8_t v_res_633_; lean_object* v_r_634_; 
v_miss_boxed_631_ = lean_unbox(v_miss_629_);
v_i_boxed_632_ = lean_unbox_usize(v_i_630_);
lean_dec(v_i_630_);
v_res_633_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15_spec__20___redArg(v_keys_627_, v_k_628_, v_miss_boxed_631_, v_i_boxed_632_);
lean_dec_ref(v_k_628_);
lean_dec_ref(v_keys_627_);
v_r_634_ = lean_box(v_res_633_);
return v_r_634_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15___redArg(lean_object* v_x_635_, size_t v_x_636_, lean_object* v_x_637_){
_start:
{
if (lean_ptr_tag(v_x_635_) == 0)
{
lean_object* v_es_638_; lean_object* v___x_639_; size_t v___x_640_; size_t v___x_641_; lean_object* v_j_642_; lean_object* v___x_643_; 
v_es_638_ = lean_ctor_get(v_x_635_, 0);
v___x_639_ = lean_box(2);
v___x_640_ = ((size_t)31ULL);
v___x_641_ = lean_usize_land(v_x_636_, v___x_640_);
v_j_642_ = lean_usize_to_nat(v___x_641_);
v___x_643_ = lean_array_get_borrowed(v___x_639_, v_es_638_, v_j_642_);
lean_dec(v_j_642_);
switch(lean_obj_tag(v___x_643_))
{
case 0:
{
lean_object* v_key_644_; uint8_t v___x_645_; 
v_key_644_ = lean_ctor_get(v___x_643_, 0);
v___x_645_ = l_Lean_instBEqExtraModUse_beq(v_x_637_, v_key_644_);
return v___x_645_;
}
case 1:
{
lean_object* v_node_646_; size_t v___x_647_; size_t v___x_648_; 
v_node_646_ = lean_ctor_get(v___x_643_, 0);
v___x_647_ = ((size_t)5ULL);
v___x_648_ = lean_usize_shift_right(v_x_636_, v___x_647_);
v_x_635_ = v_node_646_;
v_x_636_ = v___x_648_;
goto _start;
}
case 2:
{
uint8_t v___x_650_; 
v___x_650_ = 0;
return v___x_650_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_651_; uint8_t v___x_652_; size_t v_i_653_; uint8_t v___x_654_; 
v_ks_651_ = lean_ctor_get(v_x_635_, 0);
v___x_652_ = 0;
v_i_653_ = ((size_t)0ULL);
v___x_654_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15_spec__20___redArg(v_ks_651_, v_x_637_, v___x_652_, v_i_653_);
return v___x_654_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15___redArg___boxed(lean_object* v_x_655_, lean_object* v_x_656_, lean_object* v_x_657_){
_start:
{
size_t v_x_37921__boxed_658_; uint8_t v_res_659_; lean_object* v_r_660_; 
v_x_37921__boxed_658_ = lean_unbox_usize(v_x_656_);
lean_dec(v_x_656_);
v_res_659_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15___redArg(v_x_655_, v_x_37921__boxed_658_, v_x_657_);
lean_dec_ref(v_x_657_);
lean_dec_ref(v_x_655_);
v_r_660_ = lean_box(v_res_659_);
return v_r_660_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9___redArg(lean_object* v_x_661_, lean_object* v_x_662_){
_start:
{
uint64_t v___x_663_; size_t v___x_664_; uint8_t v___x_665_; 
v___x_663_ = l_Lean_instHashableExtraModUse_hash(v_x_662_);
v___x_664_ = lean_uint64_to_usize(v___x_663_);
v___x_665_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15___redArg(v_x_661_, v___x_664_, v_x_662_);
return v___x_665_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9___redArg___boxed(lean_object* v_x_666_, lean_object* v_x_667_){
_start:
{
uint8_t v_res_668_; lean_object* v_r_669_; 
v_res_668_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9___redArg(v_x_666_, v_x_667_);
lean_dec_ref(v_x_667_);
lean_dec_ref(v_x_666_);
v_r_669_ = lean_box(v_res_668_);
return v_r_669_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__10(lean_object* v_cls_672_, lean_object* v_msg_673_, lean_object* v___y_674_, lean_object* v___y_675_){
_start:
{
lean_object* v_ref_677_; lean_object* v___y_678_; uint8_t v___y_679_; lean_object* v___x_680_; lean_object* v_traceState_681_; lean_object* v_env_682_; lean_object* v_nextMacroScope_683_; lean_object* v_ngen_684_; lean_object* v_auxDeclNGen_685_; lean_object* v_cache_686_; lean_object* v_recordedDeps_687_; lean_object* v_messages_688_; lean_object* v_infoState_689_; lean_object* v_snapshotTasks_690_; lean_object* v___x_692_; uint8_t v_isShared_693_; uint8_t v_isSharedCheck_718_; 
v_ref_677_ = lean_ctor_get(v___y_674_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0(v_msg_673_, v___y_674_, v___y_675_);
v___y_678_ = _res.v0;
v___y_679_ = _res.v1;
}
v___x_680_ = lean_st_ref_take(v___y_675_);
v_traceState_681_ = lean_ctor_get(v___x_680_, 4);
v_env_682_ = lean_ctor_get(v___x_680_, 0);
v_nextMacroScope_683_ = lean_ctor_get(v___x_680_, 1);
v_ngen_684_ = lean_ctor_get(v___x_680_, 2);
v_auxDeclNGen_685_ = lean_ctor_get(v___x_680_, 3);
v_cache_686_ = lean_ctor_get(v___x_680_, 5);
v_recordedDeps_687_ = lean_ctor_get(v___x_680_, 6);
v_messages_688_ = lean_ctor_get(v___x_680_, 7);
v_infoState_689_ = lean_ctor_get(v___x_680_, 8);
v_snapshotTasks_690_ = lean_ctor_get(v___x_680_, 9);
v_isSharedCheck_718_ = !lean_is_exclusive(v___x_680_);
if (v_isSharedCheck_718_ == 0)
{
v___x_692_ = v___x_680_;
v_isShared_693_ = v_isSharedCheck_718_;
goto v_resetjp_691_;
}
else
{
lean_inc(v_snapshotTasks_690_);
lean_inc(v_infoState_689_);
lean_inc(v_messages_688_);
lean_inc(v_recordedDeps_687_);
lean_inc(v_cache_686_);
lean_inc(v_traceState_681_);
lean_inc(v_auxDeclNGen_685_);
lean_inc(v_ngen_684_);
lean_inc(v_nextMacroScope_683_);
lean_inc(v_env_682_);
lean_dec(v___x_680_);
v___x_692_ = lean_box(0);
v_isShared_693_ = v_isSharedCheck_718_;
goto v_resetjp_691_;
}
v_resetjp_691_:
{
uint64_t v_tid_694_; lean_object* v_traces_695_; lean_object* v___x_697_; uint8_t v_isShared_698_; uint8_t v_isSharedCheck_717_; 
v_tid_694_ = lean_ctor_get_uint64(v_traceState_681_, sizeof(void*)*1);
v_traces_695_ = lean_ctor_get(v_traceState_681_, 0);
v_isSharedCheck_717_ = !lean_is_exclusive(v_traceState_681_);
if (v_isSharedCheck_717_ == 0)
{
v___x_697_ = v_traceState_681_;
v_isShared_698_ = v_isSharedCheck_717_;
goto v_resetjp_696_;
}
else
{
lean_inc(v_traces_695_);
lean_dec(v_traceState_681_);
v___x_697_ = lean_box(0);
v_isShared_698_ = v_isSharedCheck_717_;
goto v_resetjp_696_;
}
v_resetjp_696_:
{
lean_object* v___x_699_; lean_object* v___x_700_; double v___x_701_; uint8_t v___x_702_; lean_object* v___x_703_; lean_object* v___x_704_; lean_object* v___x_705_; lean_object* v___x_706_; lean_object* v___x_707_; lean_object* v___x_708_; lean_object* v___x_710_; 
v___x_699_ = lean_box(0);
v___x_700_ = lean_box(0);
v___x_701_ = lean_float_of_bits(0ULL);
v___x_702_ = 0;
v___x_703_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___closed__0));
v___x_704_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_704_, 0, v_cls_672_);
lean_ctor_set(v___x_704_, 1, v___x_700_);
lean_ctor_set(v___x_704_, 2, v___x_703_);
lean_ctor_set_float(v___x_704_, sizeof(void*)*3, v___x_701_);
lean_ctor_set_float(v___x_704_, sizeof(void*)*3 + 8, v___x_701_);
lean_ctor_set_uint8(v___x_704_, sizeof(void*)*3 + 16, v___x_702_);
v___x_705_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__10___closed__0));
v___x_706_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_706_, 0, v___x_704_);
lean_ctor_set(v___x_706_, 1, v___y_678_);
lean_ctor_set(v___x_706_, 2, v___x_705_);
lean_inc(v_ref_677_);
v___x_707_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_707_, 0, v_ref_677_);
lean_ctor_set(v___x_707_, 1, v___x_706_);
v___x_708_ = l_Lean_PersistentArray_push___redArg(v_traces_695_, v___x_707_);
if (v_isShared_698_ == 0)
{
lean_ctor_set(v___x_697_, 0, v___x_708_);
v___x_710_ = v___x_697_;
goto v_reusejp_709_;
}
else
{
lean_object* v_reuseFailAlloc_716_; 
v_reuseFailAlloc_716_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_716_, 0, v___x_708_);
lean_ctor_set_uint64(v_reuseFailAlloc_716_, sizeof(void*)*1, v_tid_694_);
v___x_710_ = v_reuseFailAlloc_716_;
goto v_reusejp_709_;
}
v_reusejp_709_:
{
lean_object* v___x_712_; 
if (v_isShared_693_ == 0)
{
lean_ctor_set(v___x_692_, 4, v___x_710_);
v___x_712_ = v___x_692_;
goto v_reusejp_711_;
}
else
{
lean_object* v_reuseFailAlloc_715_; 
v_reuseFailAlloc_715_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_715_, 0, v_env_682_);
lean_ctor_set(v_reuseFailAlloc_715_, 1, v_nextMacroScope_683_);
lean_ctor_set(v_reuseFailAlloc_715_, 2, v_ngen_684_);
lean_ctor_set(v_reuseFailAlloc_715_, 3, v_auxDeclNGen_685_);
lean_ctor_set(v_reuseFailAlloc_715_, 4, v___x_710_);
lean_ctor_set(v_reuseFailAlloc_715_, 5, v_cache_686_);
lean_ctor_set(v_reuseFailAlloc_715_, 6, v_recordedDeps_687_);
lean_ctor_set(v_reuseFailAlloc_715_, 7, v_messages_688_);
lean_ctor_set(v_reuseFailAlloc_715_, 8, v_infoState_689_);
lean_ctor_set(v_reuseFailAlloc_715_, 9, v_snapshotTasks_690_);
v___x_712_ = v_reuseFailAlloc_715_;
goto v_reusejp_711_;
}
v_reusejp_711_:
{
lean_object* v___x_713_; uint8_t v_tag_714_; 
v___x_713_ = lean_st_ref_put(v___y_675_, v___x_712_);
v_tag_714_ = 0;
struct lean_results_1 _res = {v___x_699_, v_tag_714_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__10___boxed(lean_object* v_cls_719_, lean_object* v_msg_720_, lean_object* v___y_721_, lean_object* v___y_722_, lean_object* v___y_723_){
_start:
{
lean_object* v_res_724_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__10(v_cls_719_, v_msg_720_, v___y_721_, v___y_722_);
v_res_724_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_724_, 0, _res.v0);
}
lean_dec(v___y_722_);
lean_dec_ref(v___y_721_);
return v_res_724_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__0(void){
_start:
{
lean_object* v___x_725_; lean_object* v___x_726_; 
v___x_725_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__0);
v___x_726_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_726_, 0, v___x_725_);
return v___x_726_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__1(void){
_start:
{
lean_object* v___x_727_; lean_object* v___x_728_; 
v___x_727_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__0, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__0_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__0);
v___x_728_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_728_, 0, v___x_727_);
lean_ctor_set(v___x_728_, 1, v___x_727_);
return v___x_728_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__2(void){
_start:
{
lean_object* v___x_729_; 
v___x_729_ = l_Lean_PersistentHashMap_empty___redArg();
return v___x_729_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__3(void){
_start:
{
lean_object* v___x_730_; lean_object* v___x_731_; 
v___x_730_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__2, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__2_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__2);
v___x_731_ = lean_thunk_pure(v___x_730_);
return v___x_731_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__4(void){
_start:
{
lean_object* v___x_732_; lean_object* v___x_733_; lean_object* v___x_734_; 
v___x_732_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__3, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__3_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__3);
v___x_733_ = lean_box(0);
v___x_734_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_734_, 0, v___x_733_);
lean_ctor_set(v___x_734_, 1, v___x_732_);
return v___x_734_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__5(void){
_start:
{
lean_object* v___x_735_; lean_object* v___x_736_; 
v___x_735_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__4, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__4_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__4);
v___x_736_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_735_);
return v___x_736_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__9(void){
_start:
{
lean_object* v___x_741_; lean_object* v___x_742_; 
v___x_741_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__8));
v___x_742_ = l_Lean_stringToMessageData(v___x_741_);
return v___x_742_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__11(void){
_start:
{
lean_object* v___x_744_; lean_object* v___x_745_; 
v___x_744_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__10));
v___x_745_ = l_Lean_stringToMessageData(v___x_744_);
return v___x_745_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__12(void){
_start:
{
lean_object* v___x_746_; lean_object* v___x_747_; 
v___x_746_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___closed__0));
v___x_747_ = l_Lean_stringToMessageData(v___x_746_);
return v___x_747_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__14(void){
_start:
{
lean_object* v_cls_750_; lean_object* v___x_751_; lean_object* v___x_752_; 
v_cls_750_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__7));
v___x_751_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__13));
v___x_752_ = l_Lean_Name_append(v___x_751_, v_cls_750_);
return v___x_752_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__16(void){
_start:
{
lean_object* v___x_754_; lean_object* v___x_755_; 
v___x_754_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__15));
v___x_755_ = l_Lean_stringToMessageData(v___x_754_);
return v___x_755_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__17(void){
_start:
{
lean_object* v___x_756_; lean_object* v___x_757_; 
v___x_756_ = ((lean_object*)(l_Lean_Linter_mkSinceHint___closed__5));
v___x_757_ = l_Lean_stringToMessageData(v___x_756_);
return v___x_757_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4(lean_object* v_mod_762_, uint8_t v_isMeta_763_, lean_object* v_hint_764_, lean_object* v___y_765_, lean_object* v___y_766_){
_start:
{
lean_object* v___y_769_; lean_object* v___y_770_; lean_object* v___y_771_; lean_object* v___y_772_; lean_object* v___y_773_; lean_object* v___y_774_; lean_object* v___y_775_; lean_object* v___y_776_; lean_object* v___y_777_; lean_object* v___y_778_; lean_object* v___y_779_; lean_object* v___x_784_; lean_object* v_env_785_; uint8_t v_isExporting_786_; lean_object* v_entry_787_; lean_object* v___x_788_; lean_object* v_env_789_; lean_object* v___x_790_; lean_object* v_toEnvExtension_791_; lean_object* v_addEntryFn_792_; lean_object* v___x_793_; lean_object* v___x_794_; uint8_t v___x_795_; lean_object* v___x_796_; lean_object* v___x_797_; lean_object* v_state_798_; lean_object* v___x_800_; uint8_t v_isShared_801_; uint8_t v_isSharedCheck_874_; 
v___x_784_ = lean_st_ref_get(v___y_766_);
v_env_785_ = lean_ctor_get(v___x_784_, 0);
lean_inc_ref(v_env_785_);
lean_dec(v___x_784_);
v_isExporting_786_ = lean_ctor_get_uint8(v_env_785_, sizeof(void*)*13);
lean_dec_ref(v_env_785_);
lean_inc(v_mod_762_);
v_entry_787_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v_entry_787_, 0, v_mod_762_);
lean_ctor_set_uint8(v_entry_787_, sizeof(void*)*1, v_isExporting_786_);
lean_ctor_set_uint8(v_entry_787_, sizeof(void*)*1 + 1, v_isMeta_763_);
v___x_788_ = lean_st_ref_get(v___y_766_);
v_env_789_ = lean_ctor_get(v___x_788_, 0);
lean_inc_ref(v_env_789_);
lean_dec(v___x_788_);
v___x_790_ = l___private_Lean_ExtraModUses_0__Lean_extraModUses;
v_toEnvExtension_791_ = lean_ctor_get(v___x_790_, 0);
v_addEntryFn_792_ = lean_ctor_get(v___x_790_, 3);
v___x_793_ = lean_box(1);
v___x_794_ = lean_box(0);
v___x_795_ = 0;
v___x_796_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__5, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__5_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__5);
v___x_797_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_796_, v_toEnvExtension_791_, v_env_789_, v___x_793_, v___x_794_, v___x_795_);
lean_dec_ref(v_env_789_);
v_state_798_ = lean_ctor_get(v___x_797_, 1);
v_isSharedCheck_874_ = !lean_is_exclusive(v___x_797_);
if (v_isSharedCheck_874_ == 0)
{
lean_object* v_unused_875_; 
v_unused_875_ = lean_ctor_get(v___x_797_, 0);
lean_dec(v_unused_875_);
v___x_800_ = v___x_797_;
v_isShared_801_ = v_isSharedCheck_874_;
goto v_resetjp_799_;
}
else
{
lean_inc(v_state_798_);
lean_dec(v___x_797_);
v___x_800_ = lean_box(0);
v_isShared_801_ = v_isSharedCheck_874_;
goto v_resetjp_799_;
}
v___jp_768_:
{
lean_object* v___x_780_; lean_object* v___x_781_; lean_object* v___x_782_; uint8_t v_tag_783_; 
v___x_780_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__1, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__1_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__1);
v___x_781_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_781_, 0, v___y_779_);
lean_ctor_set(v___x_781_, 1, v___y_776_);
lean_ctor_set(v___x_781_, 2, v___y_769_);
lean_ctor_set(v___x_781_, 3, v___y_778_);
lean_ctor_set(v___x_781_, 4, v___y_777_);
lean_ctor_set(v___x_781_, 5, v___x_780_);
lean_ctor_set(v___x_781_, 6, v___y_771_);
lean_ctor_set(v___x_781_, 7, v___y_775_);
lean_ctor_set(v___x_781_, 8, v___y_770_);
lean_ctor_set(v___x_781_, 9, v___y_773_);
v___x_782_ = lean_st_ref_put(v___y_774_, v___x_781_);
v_tag_783_ = 0;
struct lean_results_1 _res = {v___y_772_, v_tag_783_};
return _res;
}
v_resetjp_799_:
{
lean_object* v_snd_802_; lean_object* v___x_804_; uint8_t v_isShared_805_; uint8_t v_isSharedCheck_872_; 
v_snd_802_ = lean_ctor_get(v_state_798_, 1);
v_isSharedCheck_872_ = !lean_is_exclusive(v_state_798_);
if (v_isSharedCheck_872_ == 0)
{
lean_object* v_unused_873_; 
v_unused_873_ = lean_ctor_get(v_state_798_, 0);
lean_dec(v_unused_873_);
v___x_804_ = v_state_798_;
v_isShared_805_ = v_isSharedCheck_872_;
goto v_resetjp_803_;
}
else
{
lean_inc(v_snd_802_);
lean_dec(v_state_798_);
v___x_804_ = lean_box(0);
v_isShared_805_ = v_isSharedCheck_872_;
goto v_resetjp_803_;
}
v_resetjp_803_:
{
lean_object* v___x_806_; uint8_t v___x_807_; 
v___x_806_ = lean_thunk_get_own(v_snd_802_);
lean_dec(v_snd_802_);
v___x_807_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9___redArg(v___x_806_, v_entry_787_);
lean_dec(v___x_806_);
if (v___x_807_ == 0)
{
lean_object* v_toCold_808_; lean_object* v_options_809_; lean_object* v_inheritedTraceOptions_810_; uint8_t v_hasTrace_811_; lean_object* v___f_812_; uint8_t v___x_813_; lean_object* v___y_815_; 
v_toCold_808_ = lean_ctor_get(v___y_765_, 0);
v_options_809_ = lean_ctor_get(v_toCold_808_, 2);
v_inheritedTraceOptions_810_ = lean_ctor_get(v_toCold_808_, 11);
v_hasTrace_811_ = lean_ctor_get_uint8(v_options_809_, sizeof(void*)*1);
lean_inc(v_addEntryFn_792_);
v___f_812_ = lean_alloc_closure((void*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___lam__0), 3, 2);
lean_closure_set(v___f_812_, 0, v_addEntryFn_792_);
lean_closure_set(v___f_812_, 1, v_entry_787_);
v___x_813_ = 1;
if (v_hasTrace_811_ == 0)
{
lean_del_object(v___x_804_);
lean_del_object(v___x_800_);
lean_dec(v_hint_764_);
lean_dec(v_mod_762_);
v___y_815_ = v___y_766_;
goto v___jp_814_;
}
else
{
lean_object* v_cls_832_; lean_object* v___y_834_; lean_object* v___y_835_; lean_object* v___y_842_; lean_object* v___y_843_; lean_object* v___x_857_; uint8_t v___x_858_; 
v_cls_832_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__7));
v___x_857_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__14, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__14_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__14);
v___x_858_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_810_, v_options_809_, v___x_857_);
if (v___x_858_ == 0)
{
lean_del_object(v___x_804_);
lean_del_object(v___x_800_);
lean_dec(v_hint_764_);
lean_dec(v_mod_762_);
v___y_815_ = v___y_766_;
goto v___jp_814_;
}
else
{
lean_object* v___x_859_; lean_object* v___y_861_; 
v___x_859_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__16, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__16_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__16);
if (v_isExporting_786_ == 0)
{
lean_object* v___x_868_; 
v___x_868_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__20));
v___y_861_ = v___x_868_;
goto v___jp_860_;
}
else
{
lean_object* v___x_869_; 
v___x_869_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__21));
v___y_861_ = v___x_869_;
goto v___jp_860_;
}
v___jp_860_:
{
lean_object* v___x_862_; lean_object* v___x_863_; lean_object* v___x_864_; lean_object* v___x_865_; 
lean_inc_ref(v___y_861_);
v___x_862_ = l_Lean_stringToMessageData(v___y_861_);
v___x_863_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_863_, 0, v___x_859_);
lean_ctor_set(v___x_863_, 1, v___x_862_);
v___x_864_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__17, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__17_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__17);
v___x_865_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_865_, 0, v___x_863_);
lean_ctor_set(v___x_865_, 1, v___x_864_);
if (v_isMeta_763_ == 0)
{
lean_object* v___x_866_; 
v___x_866_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__18));
v___y_842_ = v___x_865_;
v___y_843_ = v___x_866_;
goto v___jp_841_;
}
else
{
lean_object* v___x_867_; 
v___x_867_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__19));
v___y_842_ = v___x_865_;
v___y_843_ = v___x_867_;
goto v___jp_841_;
}
}
}
v___jp_833_:
{
lean_object* v___x_837_; 
if (v_isShared_805_ == 0)
{
lean_ctor_set_tag(v___x_804_, 8);
lean_ctor_set(v___x_804_, 1, v___y_835_);
lean_ctor_set(v___x_804_, 0, v___y_834_);
v___x_837_ = v___x_804_;
goto v_reusejp_836_;
}
else
{
lean_object* v_reuseFailAlloc_840_; 
v_reuseFailAlloc_840_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_840_, 0, v___y_834_);
lean_ctor_set(v_reuseFailAlloc_840_, 1, v___y_835_);
v___x_837_ = v_reuseFailAlloc_840_;
goto v_reusejp_836_;
}
v_reusejp_836_:
{
lean_object* v___y_838_; uint8_t v___y_839_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__10(v_cls_832_, v___x_837_, v___y_765_, v___y_766_);
v___y_838_ = _res.v0;
v___y_839_ = _res.v1;
}
if (v___y_839_ == 0)
{
lean_dec(v___y_838_);
v___y_815_ = v___y_766_;
goto v___jp_814_;
}
else
{
lean_dec_ref(v___f_812_);
struct lean_results_1 _res = {v___y_838_, v___y_839_};
return _res;
}
}
}
v___jp_841_:
{
lean_object* v___x_844_; lean_object* v___x_846_; 
lean_inc_ref(v___y_843_);
v___x_844_ = l_Lean_stringToMessageData(v___y_843_);
if (v_isShared_801_ == 0)
{
lean_ctor_set_tag(v___x_800_, 8);
lean_ctor_set(v___x_800_, 1, v___x_844_);
lean_ctor_set(v___x_800_, 0, v___y_842_);
v___x_846_ = v___x_800_;
goto v_reusejp_845_;
}
else
{
lean_object* v_reuseFailAlloc_856_; 
v_reuseFailAlloc_856_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_856_, 0, v___y_842_);
lean_ctor_set(v_reuseFailAlloc_856_, 1, v___x_844_);
v___x_846_ = v_reuseFailAlloc_856_;
goto v_reusejp_845_;
}
v_reusejp_845_:
{
lean_object* v___x_847_; lean_object* v___x_848_; lean_object* v___x_849_; lean_object* v___x_850_; uint8_t v___x_851_; 
v___x_847_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__9, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__9_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__9);
v___x_848_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_848_, 0, v___x_846_);
lean_ctor_set(v___x_848_, 1, v___x_847_);
v___x_849_ = l_Lean_MessageData_ofName(v_mod_762_);
v___x_850_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_850_, 0, v___x_848_);
lean_ctor_set(v___x_850_, 1, v___x_849_);
v___x_851_ = l_Lean_Name_isAnonymous(v_hint_764_);
if (v___x_851_ == 0)
{
lean_object* v___x_852_; lean_object* v___x_853_; lean_object* v___x_854_; 
v___x_852_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__11, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__11_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__11);
v___x_853_ = l_Lean_MessageData_ofName(v_hint_764_);
v___x_854_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_854_, 0, v___x_852_);
lean_ctor_set(v___x_854_, 1, v___x_853_);
v___y_834_ = v___x_850_;
v___y_835_ = v___x_854_;
goto v___jp_833_;
}
else
{
lean_object* v___x_855_; 
lean_dec(v_hint_764_);
v___x_855_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__12, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__12_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__12);
v___y_834_ = v___x_850_;
v___y_835_ = v___x_855_;
goto v___jp_833_;
}
}
}
}
v___jp_814_:
{
lean_object* v___x_816_; lean_object* v_env_817_; lean_object* v_nextMacroScope_818_; lean_object* v_ngen_819_; lean_object* v_auxDeclNGen_820_; lean_object* v_traceState_821_; lean_object* v_recordedDeps_822_; lean_object* v_messages_823_; lean_object* v_infoState_824_; lean_object* v_snapshotTasks_825_; lean_object* v_asyncMode_826_; uint8_t v_logWrites_827_; lean_object* v___x_828_; 
v___x_816_ = lean_st_ref_take(v___y_815_);
v_env_817_ = lean_ctor_get(v___x_816_, 0);
lean_inc_ref(v_env_817_);
v_nextMacroScope_818_ = lean_ctor_get(v___x_816_, 1);
lean_inc(v_nextMacroScope_818_);
v_ngen_819_ = lean_ctor_get(v___x_816_, 2);
lean_inc_ref(v_ngen_819_);
v_auxDeclNGen_820_ = lean_ctor_get(v___x_816_, 3);
lean_inc_ref(v_auxDeclNGen_820_);
v_traceState_821_ = lean_ctor_get(v___x_816_, 4);
lean_inc_ref(v_traceState_821_);
v_recordedDeps_822_ = lean_ctor_get(v___x_816_, 6);
lean_inc_ref(v_recordedDeps_822_);
v_messages_823_ = lean_ctor_get(v___x_816_, 7);
lean_inc_ref(v_messages_823_);
v_infoState_824_ = lean_ctor_get(v___x_816_, 8);
lean_inc_ref(v_infoState_824_);
v_snapshotTasks_825_ = lean_ctor_get(v___x_816_, 9);
lean_inc_ref(v_snapshotTasks_825_);
lean_dec(v___x_816_);
v_asyncMode_826_ = lean_ctor_get(v_toEnvExtension_791_, 2);
v_logWrites_827_ = lean_ctor_get_uint8(v_toEnvExtension_791_, sizeof(void*)*6);
v___x_828_ = lean_box(0);
if (v_logWrites_827_ == 0)
{
lean_object* v___x_829_; 
lean_inc_ref(v_toEnvExtension_791_);
v___x_829_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_791_, v_env_817_, v___f_812_, v_asyncMode_826_, v___x_794_, v___x_813_);
v___y_769_ = v_ngen_819_;
v___y_770_ = v_infoState_824_;
v___y_771_ = v_recordedDeps_822_;
v___y_772_ = v___x_828_;
v___y_773_ = v_snapshotTasks_825_;
v___y_774_ = v___y_815_;
v___y_775_ = v_messages_823_;
v___y_776_ = v_nextMacroScope_818_;
v___y_777_ = v_traceState_821_;
v___y_778_ = v_auxDeclNGen_820_;
v___y_779_ = v___x_829_;
goto v___jp_768_;
}
else
{
lean_object* v___x_830_; lean_object* v___x_831_; 
lean_inc_ref_n(v_toEnvExtension_791_, 2);
v___x_830_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_791_, v_env_817_);
lean_dec_ref(v_env_817_);
v___x_831_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_791_, v___x_830_, v___f_812_, v_asyncMode_826_, v___x_794_, v___x_813_);
v___y_769_ = v_ngen_819_;
v___y_770_ = v_infoState_824_;
v___y_771_ = v_recordedDeps_822_;
v___y_772_ = v___x_828_;
v___y_773_ = v_snapshotTasks_825_;
v___y_774_ = v___y_815_;
v___y_775_ = v_messages_823_;
v___y_776_ = v_nextMacroScope_818_;
v___y_777_ = v_traceState_821_;
v___y_778_ = v_auxDeclNGen_820_;
v___y_779_ = v___x_831_;
goto v___jp_768_;
}
}
}
else
{
lean_object* v___x_870_; uint8_t v_tag_871_; 
lean_del_object(v___x_804_);
lean_del_object(v___x_800_);
lean_dec_ref_known(v_entry_787_, 1);
lean_dec(v_hint_764_);
lean_dec(v_mod_762_);
v___x_870_ = lean_box(0);
v_tag_871_ = 0;
struct lean_results_1 _res = {v___x_870_, v_tag_871_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___boxed(lean_object* v_mod_876_, lean_object* v_isMeta_877_, lean_object* v_hint_878_, lean_object* v___y_879_, lean_object* v___y_880_, lean_object* v___y_881_){
_start:
{
uint8_t v_isMeta_boxed_882_; lean_object* v_res_883_; 
v_isMeta_boxed_882_ = lean_unbox(v_isMeta_877_);
{
struct lean_results_1 _res = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4(v_mod_876_, v_isMeta_boxed_882_, v_hint_878_, v___y_879_, v___y_880_);
v_res_883_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_883_, 0, _res.v0);
}
lean_dec(v___y_880_);
lean_dec_ref(v___y_879_);
return v_res_883_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__5(lean_object* v___x_884_, lean_object* v_declName_885_, lean_object* v_as_886_, size_t v_sz_887_, size_t v_i_888_, lean_object* v_b_889_, lean_object* v___y_890_, lean_object* v___y_891_){
_start:
{
uint8_t v___x_893_; 
v___x_893_ = lean_usize_dec_lt(v_i_888_, v_sz_887_);
if (v___x_893_ == 0)
{
uint8_t v_tag_894_; 
lean_dec(v_declName_885_);
v_tag_894_ = 0;
struct lean_results_1 _res = {v_b_889_, v_tag_894_};
return _res;
}
else
{
lean_object* v___x_895_; lean_object* v_modules_896_; lean_object* v___x_897_; lean_object* v_a_898_; lean_object* v___x_899_; lean_object* v_toImport_900_; lean_object* v_module_901_; lean_object* v___x_902_; uint8_t v___x_903_; lean_object* v___y_904_; uint8_t v___y_905_; 
v___x_895_ = l_Lean_Environment_header(v___x_884_);
v_modules_896_ = lean_ctor_get(v___x_895_, 3);
lean_inc_ref(v_modules_896_);
lean_dec_ref(v___x_895_);
v___x_897_ = l_Lean_instInhabitedEffectiveImport_default;
v_a_898_ = lean_array_uget_borrowed(v_as_886_, v_i_888_);
v___x_899_ = lean_array_get(v___x_897_, v_modules_896_, v_a_898_);
lean_dec_ref(v_modules_896_);
v_toImport_900_ = lean_ctor_get(v___x_899_, 0);
lean_inc_ref(v_toImport_900_);
lean_dec(v___x_899_);
v_module_901_ = lean_ctor_get(v_toImport_900_, 0);
lean_inc(v_module_901_);
lean_dec_ref(v_toImport_900_);
v___x_902_ = lean_box(0);
v___x_903_ = 0;
lean_inc(v_declName_885_);
{
struct lean_results_1 _res = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4(v_module_901_, v___x_903_, v_declName_885_, v___y_890_, v___y_891_);
v___y_904_ = _res.v0;
v___y_905_ = _res.v1;
}
if (v___y_905_ == 0)
{
size_t v___x_906_; size_t v___x_907_; 
lean_dec(v___y_904_);
v___x_906_ = ((size_t)1ULL);
v___x_907_ = lean_usize_add(v_i_888_, v___x_906_);
v_i_888_ = v___x_907_;
v_b_889_ = v___x_902_;
goto _start;
}
else
{
lean_dec(v_declName_885_);
struct lean_results_1 _res = {v___y_904_, v___y_905_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__5___boxed(lean_object* v___x_910_, lean_object* v_declName_911_, lean_object* v_as_912_, lean_object* v_sz_913_, lean_object* v_i_914_, lean_object* v_b_915_, lean_object* v___y_916_, lean_object* v___y_917_, lean_object* v___y_918_){
_start:
{
size_t v_sz_boxed_919_; size_t v_i_boxed_920_; lean_object* v_res_921_; 
v_sz_boxed_919_ = lean_unbox_usize(v_sz_913_);
lean_dec(v_sz_913_);
v_i_boxed_920_ = lean_unbox_usize(v_i_914_);
lean_dec(v_i_914_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__5(v___x_910_, v_declName_911_, v_as_912_, v_sz_boxed_919_, v_i_boxed_920_, v_b_915_, v___y_916_, v___y_917_);
v_res_921_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_921_, 0, _res.v0);
}
lean_dec(v___y_917_);
lean_dec_ref(v___y_916_);
lean_dec_ref(v_as_912_);
lean_dec_ref(v___x_910_);
return v_res_921_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6_spec__13___redArg(lean_object* v_a_922_, lean_object* v_x_923_){
_start:
{
if (!lean_is_scalar(v_x_923_))
{
lean_object* v_key_925_; lean_object* v_value_926_; lean_object* v_tail_927_; uint8_t v___x_928_; 
v_key_925_ = lean_ctor_get(v_x_923_, 0);
v_value_926_ = lean_ctor_get(v_x_923_, 1);
v_tail_927_ = lean_ctor_get(v_x_923_, 2);
v___x_928_ = lean_name_eq(v_key_925_, v_a_922_);
if (v___x_928_ == 0)
{
v_x_923_ = v_tail_927_;
goto _start;
}
else
{
lean_object* v___x_930_; 
lean_inc(v_value_926_);
v___x_930_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_930_, 0, v_value_926_);
return v___x_930_;
}
}
else
{
lean_object* v___x_924_; 
v___x_924_ = lean_box(0);
return v___x_924_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6_spec__13___redArg___boxed(lean_object* v_a_931_, lean_object* v_x_932_){
_start:
{
lean_object* v_res_933_; 
v_res_933_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6_spec__13___redArg(v_a_931_, v_x_932_);
lean_dec(v_x_932_);
lean_dec(v_a_931_);
return v_res_933_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6___redArg(lean_object* v_m_934_, lean_object* v_a_935_){
_start:
{
lean_object* v_buckets_936_; lean_object* v___x_937_; uint64_t v___y_939_; 
v_buckets_936_ = lean_ctor_get(v_m_934_, 1);
v___x_937_ = lean_array_get_size(v_buckets_936_);
if (lean_obj_tag(v_a_935_) == 0)
{
uint64_t v___x_953_; 
v___x_953_ = 1723ULL;
v___y_939_ = v___x_953_;
goto v___jp_938_;
}
else
{
uint64_t v_hash_954_; 
v_hash_954_ = lean_ctor_get_uint64(v_a_935_, sizeof(void*)*2);
v___y_939_ = v_hash_954_;
goto v___jp_938_;
}
v___jp_938_:
{
uint64_t v___x_940_; uint64_t v___x_941_; uint64_t v_fold_942_; uint64_t v___x_943_; uint64_t v___x_944_; uint64_t v___x_945_; size_t v___x_946_; size_t v___x_947_; size_t v___x_948_; size_t v___x_949_; size_t v___x_950_; lean_object* v___x_951_; lean_object* v___x_952_; 
v___x_940_ = 32ULL;
v___x_941_ = lean_uint64_shift_right(v___y_939_, v___x_940_);
v_fold_942_ = lean_uint64_xor(v___y_939_, v___x_941_);
v___x_943_ = 16ULL;
v___x_944_ = lean_uint64_shift_right(v_fold_942_, v___x_943_);
v___x_945_ = lean_uint64_xor(v_fold_942_, v___x_944_);
v___x_946_ = lean_uint64_to_usize(v___x_945_);
v___x_947_ = lean_usize_of_nat(v___x_937_);
v___x_948_ = ((size_t)1ULL);
v___x_949_ = lean_usize_sub(v___x_947_, v___x_948_);
v___x_950_ = lean_usize_land(v___x_946_, v___x_949_);
v___x_951_ = lean_array_uget_borrowed(v_buckets_936_, v___x_950_);
v___x_952_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6_spec__13___redArg(v_a_935_, v___x_951_);
return v___x_952_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6___redArg___boxed(lean_object* v_m_955_, lean_object* v_a_956_){
_start:
{
lean_object* v_res_957_; 
v_res_957_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6___redArg(v_m_955_, v_a_956_);
lean_dec(v_a_956_);
lean_dec_ref(v_m_955_);
return v_res_957_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__0(void){
_start:
{
lean_object* v___x_958_; 
v___x_958_ = l_Std_HashMap_instInhabited___redArg();
return v___x_958_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__1(void){
_start:
{
lean_object* v___x_959_; lean_object* v___x_960_; 
v___x_959_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__0, &l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__0_once, _init_l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__0);
v___x_960_ = lean_thunk_pure(v___x_959_);
return v___x_960_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__2(void){
_start:
{
lean_object* v___x_961_; lean_object* v___x_962_; lean_object* v___x_963_; 
v___x_961_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__1, &l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__1_once, _init_l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__1);
v___x_962_ = lean_box(0);
v___x_963_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_963_, 0, v___x_962_);
lean_ctor_set(v___x_963_, 1, v___x_961_);
return v___x_963_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__3(void){
_start:
{
lean_object* v___x_964_; lean_object* v___x_965_; 
v___x_964_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__2, &l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__2_once, _init_l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__2);
v___x_965_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_964_);
return v___x_965_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2(lean_object* v_declName_968_, uint8_t v_isMeta_969_, lean_object* v___y_970_, lean_object* v___y_971_){
_start:
{
lean_object* v___x_973_; lean_object* v_env_977_; lean_object* v___y_979_; lean_object* v___x_986_; 
v___x_973_ = lean_st_ref_get(v___y_971_);
v_env_977_ = lean_ctor_get(v___x_973_, 0);
lean_inc_ref(v_env_977_);
lean_dec(v___x_973_);
v___x_986_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_977_, v_declName_968_);
if (!lean_is_scalar(v___x_986_))
{
lean_object* v_val_987_; lean_object* v___x_988_; lean_object* v_modules_989_; lean_object* v___x_990_; uint8_t v___x_991_; 
v_val_987_ = lean_ctor_get(v___x_986_, 0);
lean_inc(v_val_987_);
lean_dec_ref_known(v___x_986_, 1);
v___x_988_ = l_Lean_Environment_header(v_env_977_);
v_modules_989_ = lean_ctor_get(v___x_988_, 3);
lean_inc_ref(v_modules_989_);
lean_dec_ref(v___x_988_);
v___x_990_ = lean_array_get_size(v_modules_989_);
v___x_991_ = lean_nat_dec_lt(v_val_987_, v___x_990_);
if (v___x_991_ == 0)
{
lean_dec_ref(v_modules_989_);
lean_dec(v_val_987_);
lean_dec_ref(v_env_977_);
lean_dec(v_declName_968_);
goto v___jp_974_;
}
else
{
lean_object* v___x_992_; lean_object* v___x_993_; uint8_t v___y_995_; 
v___x_992_ = lean_array_fget(v_modules_989_, v_val_987_);
lean_dec(v_val_987_);
lean_dec_ref(v_modules_989_);
v___x_993_ = lean_st_ref_get(v___y_971_);
if (v_isMeta_969_ == 0)
{
lean_dec(v___x_993_);
v___y_995_ = v_isMeta_969_;
goto v___jp_994_;
}
else
{
lean_object* v_env_1013_; lean_object* v___x_1014_; uint8_t v___x_1015_; 
v_env_1013_ = lean_ctor_get(v___x_993_, 0);
lean_inc_ref(v_env_1013_);
lean_dec(v___x_993_);
v___x_1014_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1013_, v_declName_968_);
lean_inc(v_declName_968_);
v___x_1015_ = l_Lean_isMarkedMeta(v_env_1013_, v_declName_968_, v___x_1014_);
lean_dec(v___x_1014_);
lean_dec_ref(v_env_1013_);
if (v___x_1015_ == 0)
{
v___y_995_ = v_isMeta_969_;
goto v___jp_994_;
}
else
{
uint8_t v___x_1016_; 
v___x_1016_ = 0;
v___y_995_ = v___x_1016_;
goto v___jp_994_;
}
}
v___jp_994_:
{
lean_object* v_toImport_996_; lean_object* v_module_997_; lean_object* v___y_998_; uint8_t v___y_999_; 
v_toImport_996_ = lean_ctor_get(v___x_992_, 0);
lean_inc_ref(v_toImport_996_);
lean_dec(v___x_992_);
v_module_997_ = lean_ctor_get(v_toImport_996_, 0);
lean_inc(v_module_997_);
lean_dec_ref(v_toImport_996_);
lean_inc(v_declName_968_);
{
struct lean_results_1 _res = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4(v_module_997_, v___y_995_, v_declName_968_, v___y_970_, v___y_971_);
v___y_998_ = _res.v0;
v___y_999_ = _res.v1;
}
if (v___y_999_ == 0)
{
lean_object* v___x_1000_; lean_object* v_toEnvExtension_1001_; lean_object* v___x_1002_; lean_object* v___x_1003_; uint8_t v___x_1004_; lean_object* v___x_1005_; lean_object* v___x_1006_; lean_object* v_state_1007_; lean_object* v_snd_1008_; lean_object* v___x_1009_; lean_object* v___x_1010_; 
lean_dec(v___y_998_);
v___x_1000_ = l_Lean_indirectModUseExt;
v_toEnvExtension_1001_ = lean_ctor_get(v___x_1000_, 0);
v___x_1002_ = lean_box(1);
v___x_1003_ = lean_box(0);
v___x_1004_ = 0;
v___x_1005_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__3, &l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__3_once, _init_l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__3);
v___x_1006_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1005_, v_toEnvExtension_1001_, v_env_977_, v___x_1002_, v___x_1003_, v___x_1004_);
v_state_1007_ = lean_ctor_get(v___x_1006_, 1);
lean_inc(v_state_1007_);
lean_dec(v___x_1006_);
v_snd_1008_ = lean_ctor_get(v_state_1007_, 1);
lean_inc(v_snd_1008_);
lean_dec(v_state_1007_);
v___x_1009_ = lean_thunk_get_own(v_snd_1008_);
lean_dec(v_snd_1008_);
v___x_1010_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6___redArg(v___x_1009_, v_declName_968_);
lean_dec(v___x_1009_);
if (!lean_is_scalar(v___x_1010_))
{
lean_object* v_val_1012_; 
v_val_1012_ = lean_ctor_get(v___x_1010_, 0);
lean_inc(v_val_1012_);
lean_dec_ref_known(v___x_1010_, 1);
v___y_979_ = v_val_1012_;
goto v___jp_978_;
}
else
{
lean_object* v___x_1011_; 
v___x_1011_ = ((lean_object*)(l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__4));
v___y_979_ = v___x_1011_;
goto v___jp_978_;
}
}
else
{
lean_dec_ref(v_env_977_);
lean_dec(v_declName_968_);
struct lean_results_1 _res = {v___y_998_, v___y_999_};
return _res;
}
}
}
}
else
{
lean_dec_ref(v_env_977_);
lean_dec(v_declName_968_);
goto v___jp_974_;
}
v___jp_974_:
{
lean_object* v___x_975_; uint8_t v_tag_976_; 
v___x_975_ = lean_box(0);
v_tag_976_ = 0;
struct lean_results_1 _res = {v___x_975_, v_tag_976_};
return _res;
}
v___jp_978_:
{
lean_object* v___x_980_; size_t v_sz_981_; size_t v___x_982_; lean_object* v___y_983_; uint8_t v___y_984_; 
v___x_980_ = lean_box(0);
v_sz_981_ = lean_array_size(v___y_979_);
v___x_982_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__5(v_env_977_, v_declName_968_, v___y_979_, v_sz_981_, v___x_982_, v___x_980_, v___y_970_, v___y_971_);
v___y_983_ = _res.v0;
v___y_984_ = _res.v1;
}
lean_dec_ref(v___y_979_);
lean_dec_ref(v_env_977_);
if (v___y_984_ == 0)
{
uint8_t v_tag_985_; 
lean_dec(v___y_983_);
v_tag_985_ = 0;
struct lean_results_1 _res = {v___x_980_, v_tag_985_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_983_, v___y_984_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___boxed(lean_object* v_declName_1017_, lean_object* v_isMeta_1018_, lean_object* v___y_1019_, lean_object* v___y_1020_, lean_object* v___y_1021_){
_start:
{
uint8_t v_isMeta_boxed_1022_; lean_object* v_res_1023_; 
v_isMeta_boxed_1022_ = lean_unbox(v_isMeta_1018_);
{
struct lean_results_1 _res = l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2(v_declName_1017_, v_isMeta_boxed_1022_, v___y_1019_, v___y_1020_);
v_res_1023_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1023_, 0, _res.v0);
}
lean_dec(v___y_1020_);
lean_dec_ref(v___y_1019_);
return v_res_1023_;
}
}
static lean_object* _init_l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11___redArg___closed__0(void){
_start:
{
lean_object* v___x_1024_; lean_object* v___x_1025_; 
v___x_1024_ = l_Lean_Linter_instInhabitedLinterSetsState_default;
v___x_1025_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_1024_);
return v___x_1025_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11___redArg(lean_object* v_o_1026_, lean_object* v___y_1027_){
_start:
{
lean_object* v___x_1029_; lean_object* v_env_1030_; lean_object* v___x_1031_; lean_object* v_toEnvExtension_1032_; lean_object* v_asyncMode_1033_; lean_object* v___x_1034_; uint8_t v___x_1035_; lean_object* v___x_1036_; lean_object* v___x_1037_; lean_object* v_state_1038_; lean_object* v_merged_1039_; lean_object* v___x_1041_; uint8_t v_isShared_1042_; uint8_t v_isSharedCheck_1047_; 
v___x_1029_ = lean_st_ref_get(v___y_1027_);
v_env_1030_ = lean_ctor_get(v___x_1029_, 0);
lean_inc_ref(v_env_1030_);
lean_dec(v___x_1029_);
v___x_1031_ = l_Lean_Linter_linterSetsExt;
v_toEnvExtension_1032_ = lean_ctor_get(v___x_1031_, 0);
v_asyncMode_1033_ = lean_ctor_get(v_toEnvExtension_1032_, 2);
v___x_1034_ = lean_box(0);
v___x_1035_ = 0;
v___x_1036_ = lean_obj_once(&l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11___redArg___closed__0, &l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11___redArg___closed__0_once, _init_l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11___redArg___closed__0);
v___x_1037_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1036_, v_toEnvExtension_1032_, v_env_1030_, v_asyncMode_1033_, v___x_1034_, v___x_1035_);
lean_dec_ref(v_env_1030_);
v_state_1038_ = lean_ctor_get(v___x_1037_, 1);
lean_inc(v_state_1038_);
lean_dec(v___x_1037_);
v_merged_1039_ = lean_ctor_get(v_state_1038_, 0);
v_isSharedCheck_1047_ = !lean_is_exclusive(v_state_1038_);
if (v_isSharedCheck_1047_ == 0)
{
lean_object* v_unused_1048_; 
v_unused_1048_ = lean_ctor_get(v_state_1038_, 1);
lean_dec(v_unused_1048_);
v___x_1041_ = v_state_1038_;
v_isShared_1042_ = v_isSharedCheck_1047_;
goto v_resetjp_1040_;
}
else
{
lean_inc(v_merged_1039_);
lean_dec(v_state_1038_);
v___x_1041_ = lean_box(0);
v_isShared_1042_ = v_isSharedCheck_1047_;
goto v_resetjp_1040_;
}
v_resetjp_1040_:
{
lean_object* v___x_1044_; 
if (v_isShared_1042_ == 0)
{
lean_ctor_set(v___x_1041_, 1, v_merged_1039_);
lean_ctor_set(v___x_1041_, 0, v_o_1026_);
v___x_1044_ = v___x_1041_;
goto v_reusejp_1043_;
}
else
{
lean_object* v_reuseFailAlloc_1046_; 
v_reuseFailAlloc_1046_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1046_, 0, v_o_1026_);
lean_ctor_set(v_reuseFailAlloc_1046_, 1, v_merged_1039_);
v___x_1044_ = v_reuseFailAlloc_1046_;
goto v_reusejp_1043_;
}
v_reusejp_1043_:
{
uint8_t v_tag_1045_; 
v_tag_1045_ = 0;
struct lean_results_1 _res = {v___x_1044_, v_tag_1045_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11___redArg___boxed(lean_object* v_o_1049_, lean_object* v___y_1050_, lean_object* v___y_1051_){
_start:
{
lean_object* v_res_1052_; 
{
struct lean_results_1 _res = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11___redArg(v_o_1049_, v___y_1050_);
v_res_1052_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1052_, 0, _res.v0);
}
lean_dec(v___y_1050_);
return v_res_1052_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5(lean_object* v___y_1053_, lean_object* v___y_1054_){
_start:
{
lean_object* v___x_1056_; 
v___x_1056_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1053_);
return l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11___redArg(v___x_1056_, v___y_1054_);
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5___boxed(lean_object* v___y_1059_, lean_object* v___y_1060_, lean_object* v___y_1061_){
_start:
{
lean_object* v_res_1062_; 
{
struct lean_results_1 _res = l_Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5(v___y_1059_, v___y_1060_);
v_res_1062_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1062_, 0, _res.v0);
}
lean_dec(v___y_1060_);
lean_dec_ref(v___y_1059_);
return v_res_1062_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8___redArg___closed__0(void){
_start:
{
lean_object* v___x_1063_; lean_object* v___x_1064_; 
v___x_1063_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__0);
v___x_1064_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1064_, 0, v___x_1063_);
return v___x_1064_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8___redArg(){
_start:
{
lean_object* v___x_1066_; 
v___x_1066_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8___redArg___closed__0);
return v___x_1066_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8___redArg___boxed(lean_object* v___dummy_1067_){
_start:
{
lean_object* v_res_1068_; 
v_res_1068_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8___redArg();
return v_res_1068_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___redArg(lean_object* v_msg_1069_, lean_object* v___y_1070_, lean_object* v___y_1071_){
_start:
{
lean_object* v_ref_1073_; lean_object* v___y_1074_; uint8_t v___y_1075_; lean_object* v___x_1076_; uint8_t v_tag_1077_; 
v_ref_1073_ = lean_ctor_get(v___y_1070_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0(v_msg_1069_, v___y_1070_, v___y_1071_);
v___y_1074_ = _res.v0;
v___y_1075_ = _res.v1;
}
lean_inc(v_ref_1073_);
v___x_1076_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1076_, 0, v_ref_1073_);
lean_ctor_set(v___x_1076_, 1, v___y_1074_);
v_tag_1077_ = 1;
struct lean_results_1 _res = {v___x_1076_, v_tag_1077_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___redArg___boxed(lean_object* v_msg_1078_, lean_object* v___y_1079_, lean_object* v___y_1080_, lean_object* v___y_1081_){
_start:
{
lean_object* v_res_1082_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___redArg(v_msg_1078_, v___y_1079_, v___y_1080_);
v_res_1082_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1082_, 0, _res.v0);
}
lean_dec(v___y_1080_);
lean_dec_ref(v___y_1079_);
return v_res_1082_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__45___redArg(lean_object* v_opt_1083_, lean_object* v___y_1084_){
_start:
{
lean_object* v___x_1086_; uint8_t v___x_1087_; lean_object* v___x_1088_; lean_object* v___x_1089_; uint8_t v_tag_1090_; 
v___x_1086_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1084_);
v___x_1087_ = l_Lean_Option_get___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6(v___x_1086_, v_opt_1083_);
lean_dec_ref(v___x_1086_);
v___x_1088_ = lean_box(v___x_1087_);
v___x_1089_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1089_, 0, v___x_1088_);
v_tag_1090_ = 0;
struct lean_results_1 _res = {v___x_1089_, v_tag_1090_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__45___redArg___boxed(lean_object* v_opt_1091_, lean_object* v___y_1092_, lean_object* v___y_1093_){
_start:
{
lean_object* v_res_1094_; 
{
struct lean_results_1 _res = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__45___redArg(v_opt_1091_, v___y_1092_);
v_res_1094_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1094_, 0, _res.v0);
}
lean_dec_ref(v___y_1092_);
lean_dec_ref(v_opt_1091_);
return v_res_1094_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49_spec__51_spec__53(lean_object* v_msgData_1095_, lean_object* v___y_1096_, lean_object* v___y_1097_, lean_object* v___y_1098_, lean_object* v___y_1099_){
_start:
{
lean_object* v___x_1101_; lean_object* v_env_1102_; uint8_t v___x_1103_; lean_object* v_env_1104_; lean_object* v___x_1105_; lean_object* v_toCold_1106_; lean_object* v_mctx_1107_; lean_object* v_lctx_1108_; lean_object* v_options_1109_; lean_object* v___x_1110_; lean_object* v___x_1111_; uint8_t v_tag_1112_; 
v___x_1101_ = lean_st_ref_get(v___y_1099_);
v_env_1102_ = lean_ctor_get(v___x_1101_, 0);
lean_inc_ref(v_env_1102_);
lean_dec(v___x_1101_);
v___x_1103_ = 0;
v_env_1104_ = l_Lean_Environment_setRecordingDeps(v_env_1102_, v___x_1103_);
v___x_1105_ = lean_st_ref_get(v___y_1097_);
v_toCold_1106_ = lean_ctor_get(v___y_1098_, 0);
v_mctx_1107_ = lean_ctor_get(v___x_1105_, 0);
lean_inc_ref(v_mctx_1107_);
lean_dec(v___x_1105_);
v_lctx_1108_ = lean_ctor_get(v___y_1096_, 2);
v_options_1109_ = lean_ctor_get(v_toCold_1106_, 2);
lean_inc_ref(v_options_1109_);
lean_inc_ref(v_lctx_1108_);
v___x_1110_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1110_, 0, v_env_1104_);
lean_ctor_set(v___x_1110_, 1, v_mctx_1107_);
lean_ctor_set(v___x_1110_, 2, v_lctx_1108_);
lean_ctor_set(v___x_1110_, 3, v_options_1109_);
v___x_1111_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1111_, 0, v___x_1110_);
lean_ctor_set(v___x_1111_, 1, v_msgData_1095_);
v_tag_1112_ = 0;
struct lean_results_1 _res = {v___x_1111_, v_tag_1112_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49_spec__51_spec__53___boxed(lean_object* v_msgData_1113_, lean_object* v___y_1114_, lean_object* v___y_1115_, lean_object* v___y_1116_, lean_object* v___y_1117_, lean_object* v___y_1118_){
_start:
{
lean_object* v_res_1119_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49_spec__51_spec__53(v_msgData_1113_, v___y_1114_, v___y_1115_, v___y_1116_, v___y_1117_);
v_res_1119_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1119_, 0, _res.v0);
}
lean_dec(v___y_1117_);
lean_dec_ref(v___y_1116_);
lean_dec(v___y_1115_);
lean_dec_ref(v___y_1114_);
return v_res_1119_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49_spec__51(lean_object* v_ref_1122_, lean_object* v_msgData_1123_, uint8_t v_severity_1124_, uint8_t v_isSilent_1125_, lean_object* v___y_1126_, lean_object* v___y_1127_, lean_object* v___y_1128_, lean_object* v___y_1129_){
_start:
{
lean_object* v_a_1132_; lean_object* v___y_1136_; lean_object* v___y_1137_; lean_object* v___y_1138_; uint8_t v___y_1139_; lean_object* v___y_1140_; lean_object* v___y_1141_; uint8_t v___y_1142_; lean_object* v_toCold_1143_; lean_object* v___y_1144_; lean_object* v___y_1172_; lean_object* v___y_1173_; uint8_t v___y_1174_; lean_object* v___y_1175_; uint8_t v___y_1176_; lean_object* v___y_1177_; uint8_t v___y_1178_; lean_object* v___y_1179_; uint8_t v___y_1192_; lean_object* v___y_1193_; lean_object* v___y_1194_; lean_object* v___y_1195_; uint8_t v___y_1196_; uint8_t v___y_1197_; lean_object* v___y_1198_; uint8_t v___y_1202_; uint8_t v___y_1203_; uint8_t v___x_1213_; uint8_t v___y_1215_; uint8_t v___x_1221_; 
v___x_1213_ = 2;
v___x_1221_ = l_Lean_instBEqMessageSeverity_beq(v_severity_1124_, v___x_1213_);
if (v___x_1221_ == 0)
{
v___y_1215_ = v___x_1221_;
goto v___jp_1214_;
}
else
{
uint8_t v___x_1222_; 
lean_inc_ref(v_msgData_1123_);
v___x_1222_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_1123_);
if (v___x_1222_ == 0)
{
v___y_1215_ = v___x_1222_;
goto v___jp_1214_;
}
else
{
lean_object* v___x_1223_; uint8_t v_tag_1224_; 
lean_dec_ref(v_msgData_1123_);
v___x_1223_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49_spec__51___closed__0));
v_tag_1224_ = 0;
struct lean_results_1 _res = {v___x_1223_, v_tag_1224_};
return _res;
}
}
v___jp_1131_:
{
lean_object* v___x_1133_; uint8_t v_tag_1134_; 
v___x_1133_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1133_, 0, v_a_1132_);
v_tag_1134_ = 0;
struct lean_results_1 _res = {v___x_1133_, v_tag_1134_};
return _res;
}
v___jp_1135_:
{
lean_object* v_currNamespace_1145_; lean_object* v_openDecls_1146_; lean_object* v___x_1147_; lean_object* v___x_1148_; lean_object* v___x_1149_; lean_object* v___x_1150_; lean_object* v_env_1151_; lean_object* v_nextMacroScope_1152_; lean_object* v_ngen_1153_; lean_object* v_auxDeclNGen_1154_; lean_object* v_traceState_1155_; lean_object* v_cache_1156_; lean_object* v_recordedDeps_1157_; lean_object* v_messages_1158_; lean_object* v_infoState_1159_; lean_object* v_snapshotTasks_1160_; lean_object* v___x_1162_; uint8_t v_isShared_1163_; uint8_t v_isSharedCheck_1170_; 
v_currNamespace_1145_ = lean_ctor_get(v_toCold_1143_, 4);
v_openDecls_1146_ = lean_ctor_get(v_toCold_1143_, 5);
lean_inc(v_openDecls_1146_);
lean_inc(v_currNamespace_1145_);
v___x_1147_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1147_, 0, v_currNamespace_1145_);
lean_ctor_set(v___x_1147_, 1, v_openDecls_1146_);
v___x_1148_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1148_, 0, v___x_1147_);
lean_ctor_set(v___x_1148_, 1, v___y_1138_);
lean_inc_ref(v___y_1136_);
lean_inc_ref(v___y_1141_);
v___x_1149_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_1149_, 0, v___y_1141_);
lean_ctor_set(v___x_1149_, 1, v___y_1137_);
lean_ctor_set(v___x_1149_, 2, v___y_1140_);
lean_ctor_set(v___x_1149_, 3, v___y_1136_);
lean_ctor_set(v___x_1149_, 4, v___x_1148_);
lean_ctor_set_uint8(v___x_1149_, sizeof(void*)*5, v___y_1142_);
lean_ctor_set_uint8(v___x_1149_, sizeof(void*)*5 + 1, v___y_1139_);
lean_ctor_set_uint8(v___x_1149_, sizeof(void*)*5 + 2, v_isSilent_1125_);
v___x_1150_ = lean_st_ref_take(v___y_1144_);
v_env_1151_ = lean_ctor_get(v___x_1150_, 0);
v_nextMacroScope_1152_ = lean_ctor_get(v___x_1150_, 1);
v_ngen_1153_ = lean_ctor_get(v___x_1150_, 2);
v_auxDeclNGen_1154_ = lean_ctor_get(v___x_1150_, 3);
v_traceState_1155_ = lean_ctor_get(v___x_1150_, 4);
v_cache_1156_ = lean_ctor_get(v___x_1150_, 5);
v_recordedDeps_1157_ = lean_ctor_get(v___x_1150_, 6);
v_messages_1158_ = lean_ctor_get(v___x_1150_, 7);
v_infoState_1159_ = lean_ctor_get(v___x_1150_, 8);
v_snapshotTasks_1160_ = lean_ctor_get(v___x_1150_, 9);
v_isSharedCheck_1170_ = !lean_is_exclusive(v___x_1150_);
if (v_isSharedCheck_1170_ == 0)
{
v___x_1162_ = v___x_1150_;
v_isShared_1163_ = v_isSharedCheck_1170_;
goto v_resetjp_1161_;
}
else
{
lean_inc(v_snapshotTasks_1160_);
lean_inc(v_infoState_1159_);
lean_inc(v_messages_1158_);
lean_inc(v_recordedDeps_1157_);
lean_inc(v_cache_1156_);
lean_inc(v_traceState_1155_);
lean_inc(v_auxDeclNGen_1154_);
lean_inc(v_ngen_1153_);
lean_inc(v_nextMacroScope_1152_);
lean_inc(v_env_1151_);
lean_dec(v___x_1150_);
v___x_1162_ = lean_box(0);
v_isShared_1163_ = v_isSharedCheck_1170_;
goto v_resetjp_1161_;
}
v_resetjp_1161_:
{
lean_object* v___x_1164_; lean_object* v___x_1165_; lean_object* v___x_1167_; 
v___x_1164_ = lean_box(0);
v___x_1165_ = l_Lean_MessageLog_add(v___x_1149_, v_messages_1158_);
if (v_isShared_1163_ == 0)
{
lean_ctor_set(v___x_1162_, 7, v___x_1165_);
v___x_1167_ = v___x_1162_;
goto v_reusejp_1166_;
}
else
{
lean_object* v_reuseFailAlloc_1169_; 
v_reuseFailAlloc_1169_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1169_, 0, v_env_1151_);
lean_ctor_set(v_reuseFailAlloc_1169_, 1, v_nextMacroScope_1152_);
lean_ctor_set(v_reuseFailAlloc_1169_, 2, v_ngen_1153_);
lean_ctor_set(v_reuseFailAlloc_1169_, 3, v_auxDeclNGen_1154_);
lean_ctor_set(v_reuseFailAlloc_1169_, 4, v_traceState_1155_);
lean_ctor_set(v_reuseFailAlloc_1169_, 5, v_cache_1156_);
lean_ctor_set(v_reuseFailAlloc_1169_, 6, v_recordedDeps_1157_);
lean_ctor_set(v_reuseFailAlloc_1169_, 7, v___x_1165_);
lean_ctor_set(v_reuseFailAlloc_1169_, 8, v_infoState_1159_);
lean_ctor_set(v_reuseFailAlloc_1169_, 9, v_snapshotTasks_1160_);
v___x_1167_ = v_reuseFailAlloc_1169_;
goto v_reusejp_1166_;
}
v_reusejp_1166_:
{
lean_object* v___x_1168_; 
v___x_1168_ = lean_st_ref_put(v___y_1144_, v___x_1167_);
v_a_1132_ = v___x_1164_;
goto v___jp_1131_;
}
}
}
v___jp_1171_:
{
lean_object* v_fileName_1180_; lean_object* v_fileMap_1181_; lean_object* v___x_1182_; lean_object* v___y_1183_; uint8_t v___y_1184_; lean_object* v___x_1185_; lean_object* v___x_1186_; lean_object* v___x_1187_; lean_object* v___x_1188_; 
v_fileName_1180_ = lean_ctor_get(v___y_1177_, 0);
v_fileMap_1181_ = lean_ctor_get(v___y_1177_, 1);
v___x_1182_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_1123_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49_spec__51_spec__53(v___x_1182_, v___y_1126_, v___y_1127_, v___y_1128_, v___y_1129_);
v___y_1183_ = _res.v0;
v___y_1184_ = _res.v1;
}
lean_inc_ref_n(v_fileMap_1181_, 2);
v___x_1185_ = l_Lean_FileMap_toPosition(v_fileMap_1181_, v___y_1175_);
lean_dec(v___y_1175_);
v___x_1186_ = l_Lean_FileMap_toPosition(v_fileMap_1181_, v___y_1179_);
lean_dec(v___y_1179_);
v___x_1187_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1187_, 0, v___x_1186_);
v___x_1188_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___closed__0));
if (v___y_1174_ == 0)
{
lean_dec_ref(v___y_1172_);
v___y_1136_ = v___x_1188_;
v___y_1137_ = v___x_1185_;
v___y_1138_ = v___y_1183_;
v___y_1139_ = v___y_1176_;
v___y_1140_ = v___x_1187_;
v___y_1141_ = v_fileName_1180_;
v___y_1142_ = v___y_1178_;
v_toCold_1143_ = v___y_1173_;
v___y_1144_ = v___y_1129_;
goto v___jp_1135_;
}
else
{
uint8_t v___x_1189_; 
lean_inc(v___y_1183_);
v___x_1189_ = l_Lean_MessageData_hasTag(v___y_1172_, v___y_1183_);
if (v___x_1189_ == 0)
{
lean_object* v___x_1190_; 
lean_dec_ref_known(v___x_1187_, 1);
lean_dec_ref(v___x_1185_);
lean_dec(v___y_1183_);
v___x_1190_ = lean_box(0);
v_a_1132_ = v___x_1190_;
goto v___jp_1131_;
}
else
{
v___y_1136_ = v___x_1188_;
v___y_1137_ = v___x_1185_;
v___y_1138_ = v___y_1183_;
v___y_1139_ = v___y_1176_;
v___y_1140_ = v___x_1187_;
v___y_1141_ = v_fileName_1180_;
v___y_1142_ = v___y_1178_;
v_toCold_1143_ = v___y_1173_;
v___y_1144_ = v___y_1129_;
goto v___jp_1135_;
}
}
}
v___jp_1191_:
{
lean_object* v___x_1199_; 
v___x_1199_ = l_Lean_Syntax_getTailPos_x3f(v___y_1195_, v___y_1197_);
lean_dec(v___y_1195_);
if (!lean_is_scalar(v___x_1199_))
{
lean_object* v_val_1200_; 
v_val_1200_ = lean_ctor_get(v___x_1199_, 0);
lean_inc(v_val_1200_);
lean_dec_ref_known(v___x_1199_, 1);
v___y_1172_ = v___y_1193_;
v___y_1173_ = v___y_1194_;
v___y_1174_ = v___y_1192_;
v___y_1175_ = v___y_1198_;
v___y_1176_ = v___y_1196_;
v___y_1177_ = v___y_1194_;
v___y_1178_ = v___y_1197_;
v___y_1179_ = v_val_1200_;
goto v___jp_1171_;
}
else
{
lean_inc(v___y_1198_);
v___y_1172_ = v___y_1193_;
v___y_1173_ = v___y_1194_;
v___y_1174_ = v___y_1192_;
v___y_1175_ = v___y_1198_;
v___y_1176_ = v___y_1196_;
v___y_1177_ = v___y_1194_;
v___y_1178_ = v___y_1197_;
v___y_1179_ = v___y_1198_;
goto v___jp_1171_;
}
}
v___jp_1201_:
{
lean_object* v_toCold_1204_; lean_object* v_ref_1205_; uint8_t v_suppressElabErrors_1206_; lean_object* v___x_1207_; lean_object* v___f_1208_; lean_object* v_ref_1209_; lean_object* v___x_1210_; 
v_toCold_1204_ = lean_ctor_get(v___y_1128_, 0);
v_ref_1205_ = lean_ctor_get(v___y_1128_, 2);
v_suppressElabErrors_1206_ = lean_ctor_get_uint8(v___y_1128_, sizeof(void*)*3 + 2);
v___x_1207_ = lean_box(v_suppressElabErrors_1206_);
v___f_1208_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1208_, 0, v___x_1207_);
v_ref_1209_ = l_Lean_replaceRef(v_ref_1122_, v_ref_1205_);
v___x_1210_ = l_Lean_Syntax_getPos_x3f(v_ref_1209_, v___y_1202_);
if (!lean_is_scalar(v___x_1210_))
{
lean_object* v_val_1212_; 
v_val_1212_ = lean_ctor_get(v___x_1210_, 0);
lean_inc(v_val_1212_);
lean_dec_ref_known(v___x_1210_, 1);
v___y_1192_ = v_suppressElabErrors_1206_;
v___y_1193_ = v___f_1208_;
v___y_1194_ = v_toCold_1204_;
v___y_1195_ = v_ref_1209_;
v___y_1196_ = v___y_1203_;
v___y_1197_ = v___y_1202_;
v___y_1198_ = v_val_1212_;
goto v___jp_1191_;
}
else
{
lean_object* v___x_1211_; 
v___x_1211_ = lean_unsigned_to_nat(0u);
v___y_1192_ = v_suppressElabErrors_1206_;
v___y_1193_ = v___f_1208_;
v___y_1194_ = v_toCold_1204_;
v___y_1195_ = v_ref_1209_;
v___y_1196_ = v___y_1203_;
v___y_1197_ = v___y_1202_;
v___y_1198_ = v___x_1211_;
goto v___jp_1191_;
}
}
v___jp_1214_:
{
uint8_t v___x_1216_; uint8_t v___x_1217_; 
v___x_1216_ = 1;
v___x_1217_ = l_Lean_instBEqMessageSeverity_beq(v_severity_1124_, v___x_1216_);
if (v___x_1217_ == 0)
{
v___y_1202_ = v___y_1215_;
v___y_1203_ = v_severity_1124_;
goto v___jp_1201_;
}
else
{
lean_object* v___x_1218_; lean_object* v___x_1219_; uint8_t v___x_1220_; 
v___x_1218_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1128_);
v___x_1219_ = l_Lean_warningAsError;
v___x_1220_ = l_Lean_Option_get___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6(v___x_1218_, v___x_1219_);
lean_dec_ref(v___x_1218_);
if (v___x_1220_ == 0)
{
v___y_1202_ = v___y_1215_;
v___y_1203_ = v_severity_1124_;
goto v___jp_1201_;
}
else
{
v___y_1202_ = v___y_1215_;
v___y_1203_ = v___x_1213_;
goto v___jp_1201_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49_spec__51___boxed(lean_object* v_ref_1225_, lean_object* v_msgData_1226_, lean_object* v_severity_1227_, lean_object* v_isSilent_1228_, lean_object* v___y_1229_, lean_object* v___y_1230_, lean_object* v___y_1231_, lean_object* v___y_1232_, lean_object* v___y_1233_){
_start:
{
uint8_t v_severity_boxed_1234_; uint8_t v_isSilent_boxed_1235_; lean_object* v_res_1236_; 
v_severity_boxed_1234_ = lean_unbox(v_severity_1227_);
v_isSilent_boxed_1235_ = lean_unbox(v_isSilent_1228_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49_spec__51(v_ref_1225_, v_msgData_1226_, v_severity_boxed_1234_, v_isSilent_boxed_1235_, v___y_1229_, v___y_1230_, v___y_1231_, v___y_1232_);
v_res_1236_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1236_, 0, _res.v0);
}
lean_dec(v___y_1232_);
lean_dec_ref(v___y_1231_);
lean_dec(v___y_1230_);
lean_dec_ref(v___y_1229_);
lean_dec(v_ref_1225_);
return v_res_1236_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49(lean_object* v_msgData_1237_, uint8_t v_severity_1238_, uint8_t v_isSilent_1239_, lean_object* v___y_1240_, lean_object* v___y_1241_, lean_object* v___y_1242_, lean_object* v___y_1243_){
_start:
{
lean_object* v_ref_1245_; 
v_ref_1245_ = lean_ctor_get(v___y_1242_, 2);
return l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49_spec__51(v_ref_1245_, v_msgData_1237_, v_severity_1238_, v_isSilent_1239_, v___y_1240_, v___y_1241_, v___y_1242_, v___y_1243_);
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49___boxed(lean_object* v_msgData_1248_, lean_object* v_severity_1249_, lean_object* v_isSilent_1250_, lean_object* v___y_1251_, lean_object* v___y_1252_, lean_object* v___y_1253_, lean_object* v___y_1254_, lean_object* v___y_1255_){
_start:
{
uint8_t v_severity_boxed_1256_; uint8_t v_isSilent_boxed_1257_; lean_object* v_res_1258_; 
v_severity_boxed_1256_ = lean_unbox(v_severity_1249_);
v_isSilent_boxed_1257_ = lean_unbox(v_isSilent_1250_);
{
struct lean_results_1 _res = l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49(v_msgData_1248_, v_severity_boxed_1256_, v_isSilent_boxed_1257_, v___y_1251_, v___y_1252_, v___y_1253_, v___y_1254_);
v_res_1258_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1258_, 0, _res.v0);
}
lean_dec(v___y_1254_);
lean_dec_ref(v___y_1253_);
lean_dec(v___y_1252_);
lean_dec_ref(v___y_1251_);
return v_res_1258_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46(lean_object* v_msgData_1259_, lean_object* v___y_1260_, lean_object* v___y_1261_, lean_object* v___y_1262_, lean_object* v___y_1263_){
_start:
{
uint8_t v___x_1265_; uint8_t v___x_1266_; 
v___x_1265_ = 1;
v___x_1266_ = 0;
return l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49(v_msgData_1259_, v___x_1265_, v___x_1266_, v___y_1260_, v___y_1261_, v___y_1262_, v___y_1263_);
}
}
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46___boxed(lean_object* v_msgData_1269_, lean_object* v___y_1270_, lean_object* v___y_1271_, lean_object* v___y_1272_, lean_object* v___y_1273_, lean_object* v___y_1274_){
_start:
{
lean_object* v_res_1275_; 
{
struct lean_results_1 _res = l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46(v_msgData_1269_, v___y_1270_, v___y_1271_, v___y_1272_, v___y_1273_);
v_res_1275_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1275_, 0, _res.v0);
}
lean_dec(v___y_1273_);
lean_dec_ref(v___y_1272_);
lean_dec(v___y_1271_);
lean_dec_ref(v___y_1270_);
return v_res_1275_;
}
}
static lean_object* _init_l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__1(void){
_start:
{
lean_object* v___x_1277_; lean_object* v___x_1278_; 
v___x_1277_ = ((lean_object*)(l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__0));
v___x_1278_ = l_Lean_stringToMessageData(v___x_1277_);
return v___x_1278_;
}
}
static lean_object* _init_l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__3(void){
_start:
{
lean_object* v___x_1280_; lean_object* v___x_1281_; 
v___x_1280_ = ((lean_object*)(l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__2));
v___x_1281_ = l_Lean_stringToMessageData(v___x_1280_);
return v___x_1281_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41(lean_object* v_id_1282_, lean_object* v___y_1283_, lean_object* v___y_1284_, lean_object* v___y_1285_, lean_object* v___y_1286_){
_start:
{
lean_object* v___x_1288_; lean_object* v_env_1289_; lean_object* v___x_1290_; lean_object* v___y_1291_; uint8_t v___y_1292_; uint8_t v_isExporting_1296_; 
v___x_1288_ = lean_st_ref_get(v___y_1286_);
v_env_1289_ = lean_ctor_get(v___x_1288_, 0);
lean_inc_ref(v_env_1289_);
lean_dec(v___x_1288_);
v___x_1290_ = l_Lean_ResolveName_backward_privateInPublic_warn;
{
struct lean_results_1 _res = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__45___redArg(v___x_1290_, v___y_1285_);
v___y_1291_ = _res.v0;
v___y_1292_ = _res.v1;
}
v_isExporting_1296_ = lean_ctor_get_uint8(v_env_1289_, sizeof(void*)*13);
lean_dec_ref(v_env_1289_);
if (v_isExporting_1296_ == 0)
{
lean_dec(v___y_1291_);
lean_dec(v_id_1282_);
goto v___jp_1293_;
}
else
{
lean_object* v_val_1297_; uint8_t v___x_1298_; 
v_val_1297_ = lean_ctor_get(v___y_1291_, 0);
lean_inc(v_val_1297_);
lean_dec(v___y_1291_);
v___x_1298_ = l_Lean_isPrivateName(v_id_1282_);
if (v___x_1298_ == 0)
{
lean_dec(v_val_1297_);
lean_dec(v_id_1282_);
goto v___jp_1293_;
}
else
{
uint8_t v___x_1299_; 
v___x_1299_ = lean_unbox(v_val_1297_);
lean_dec(v_val_1297_);
if (v___x_1299_ == 0)
{
lean_dec(v_id_1282_);
goto v___jp_1293_;
}
else
{
lean_object* v___x_1300_; uint8_t v___x_1301_; lean_object* v___x_1302_; lean_object* v___x_1303_; lean_object* v___x_1304_; lean_object* v___x_1305_; 
v___x_1300_ = lean_obj_once(&l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__1, &l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__1_once, _init_l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__1);
v___x_1301_ = 0;
v___x_1302_ = l_Lean_MessageData_ofConstName(v_id_1282_, v___x_1301_);
v___x_1303_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1303_, 0, v___x_1300_);
lean_ctor_set(v___x_1303_, 1, v___x_1302_);
v___x_1304_ = lean_obj_once(&l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__3, &l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__3_once, _init_l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__3);
v___x_1305_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1305_, 0, v___x_1303_);
lean_ctor_set(v___x_1305_, 1, v___x_1304_);
return l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46(v___x_1305_, v___y_1283_, v___y_1284_, v___y_1285_, v___y_1286_);
}
}
}
v___jp_1293_:
{
lean_object* v___x_1294_; uint8_t v_tag_1295_; 
v___x_1294_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49_spec__51___closed__0));
v_tag_1295_ = 0;
struct lean_results_1 _res = {v___x_1294_, v_tag_1295_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___boxed(lean_object* v_id_1308_, lean_object* v___y_1309_, lean_object* v___y_1310_, lean_object* v___y_1311_, lean_object* v___y_1312_, lean_object* v___y_1313_){
_start:
{
lean_object* v_res_1314_; 
{
struct lean_results_1 _res = l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41(v_id_1308_, v___y_1309_, v___y_1310_, v___y_1311_, v___y_1312_);
v_res_1314_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1314_, 0, _res.v0);
}
lean_dec(v___y_1312_);
lean_dec_ref(v___y_1311_);
lean_dec(v___y_1310_);
lean_dec_ref(v___y_1309_);
return v_res_1314_;
}
}
LEAN_EXPORT lean_object* l_List_find_x3f___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__40(lean_object* v_x_1315_){
_start:
{
if (!lean_is_scalar(v_x_1315_))
{
lean_object* v_head_1317_; lean_object* v_tail_1318_; lean_object* v_fst_1319_; uint8_t v___x_1320_; 
v_head_1317_ = lean_ctor_get(v_x_1315_, 0);
v_tail_1318_ = lean_ctor_get(v_x_1315_, 1);
v_fst_1319_ = lean_ctor_get(v_head_1317_, 0);
v___x_1320_ = l_Lean_isPrivateName(v_fst_1319_);
if (v___x_1320_ == 0)
{
v_x_1315_ = v_tail_1318_;
goto _start;
}
else
{
lean_object* v___x_1322_; 
lean_inc(v_head_1317_);
v___x_1322_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1322_, 0, v_head_1317_);
return v___x_1322_;
}
}
else
{
lean_object* v___x_1316_; 
v___x_1316_ = lean_box(0);
return v___x_1316_;
}
}
}
LEAN_EXPORT lean_object* l_List_find_x3f___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__40___boxed(lean_object* v_x_1323_){
_start:
{
lean_object* v_res_1324_; 
v_res_1324_ = l_List_find_x3f___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__40(v_x_1323_);
lean_dec(v_x_1323_);
return v_res_1324_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32(lean_object* v_id_1325_, uint8_t v_enableLog_1326_, lean_object* v___y_1327_, lean_object* v___y_1328_, lean_object* v___y_1329_, lean_object* v___y_1330_){
_start:
{
lean_object* v___x_1332_; lean_object* v_toCold_1333_; lean_object* v_env_1334_; lean_object* v_currNamespace_1335_; lean_object* v_openDecls_1336_; lean_object* v___x_1337_; lean_object* v_res_1338_; lean_object* v___x_1342_; 
v___x_1332_ = lean_st_ref_get(v___y_1330_);
v_toCold_1333_ = lean_ctor_get(v___y_1329_, 0);
v_env_1334_ = lean_ctor_get(v___x_1332_, 0);
lean_inc_ref(v_env_1334_);
lean_dec(v___x_1332_);
v_currNamespace_1335_ = lean_ctor_get(v_toCold_1333_, 4);
v_openDecls_1336_ = lean_ctor_get(v_toCold_1333_, 5);
v___x_1337_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1329_);
lean_inc(v_openDecls_1336_);
lean_inc(v_currNamespace_1335_);
v_res_1338_ = l_Lean_ResolveName_resolveGlobalName(v_env_1334_, v___x_1337_, v_currNamespace_1335_, v_openDecls_1336_, v_id_1325_);
lean_dec_ref(v___x_1337_);
lean_dec_ref(v_env_1334_);
v___x_1342_ = lean_st_ref_get(v___y_1330_);
if (v_enableLog_1326_ == 0)
{
lean_dec(v___x_1342_);
goto v___jp_1339_;
}
else
{
lean_object* v_env_1343_; uint8_t v_isExporting_1344_; 
v_env_1343_ = lean_ctor_get(v___x_1342_, 0);
lean_inc_ref(v_env_1343_);
lean_dec(v___x_1342_);
v_isExporting_1344_ = lean_ctor_get_uint8(v_env_1343_, sizeof(void*)*13);
lean_dec_ref(v_env_1343_);
if (v_isExporting_1344_ == 0)
{
goto v___jp_1339_;
}
else
{
lean_object* v___x_1345_; 
v___x_1345_ = l_List_find_x3f___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__40(v_res_1338_);
if (lean_obj_tag(v___x_1345_) == 1)
{
lean_object* v_val_1346_; lean_object* v_fst_1347_; lean_object* v___y_1348_; uint8_t v___y_1349_; 
v_val_1346_ = lean_ctor_get(v___x_1345_, 0);
lean_inc(v_val_1346_);
lean_dec_ref_known(v___x_1345_, 1);
v_fst_1347_ = lean_ctor_get(v_val_1346_, 0);
lean_inc(v_fst_1347_);
lean_dec(v_val_1346_);
{
struct lean_results_1 _res = l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41(v_fst_1347_, v___y_1327_, v___y_1328_, v___y_1329_, v___y_1330_);
v___y_1348_ = _res.v0;
v___y_1349_ = _res.v1;
}
if (v___y_1349_ == 0)
{
if (!lean_is_scalar(v___y_1348_))
{
lean_dec_ref_known(v___y_1348_, 1);
goto v___jp_1339_;
}
else
{
lean_object* v___x_1350_; uint8_t v_tag_1351_; 
lean_dec(v_res_1338_);
v___x_1350_ = lean_box(0);
v_tag_1351_ = 0;
struct lean_results_1 _res = {v___x_1350_, v_tag_1351_};
return _res;
}
}
else
{
uint8_t v_tag_1352_; 
lean_dec(v_res_1338_);
v_tag_1352_ = 1;
struct lean_results_1 _res = {v___y_1348_, v_tag_1352_};
return _res;
}
}
else
{
lean_dec(v___x_1345_);
goto v___jp_1339_;
}
}
}
v___jp_1339_:
{
lean_object* v___x_1340_; uint8_t v_tag_1341_; 
v___x_1340_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1340_, 0, v_res_1338_);
v_tag_1341_ = 0;
struct lean_results_1 _res = {v___x_1340_, v_tag_1341_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32___boxed(lean_object* v_id_1353_, lean_object* v_enableLog_1354_, lean_object* v___y_1355_, lean_object* v___y_1356_, lean_object* v___y_1357_, lean_object* v___y_1358_, lean_object* v___y_1359_){
_start:
{
uint8_t v_enableLog_boxed_1360_; lean_object* v_res_1361_; 
v_enableLog_boxed_1360_ = lean_unbox(v_enableLog_1354_);
{
struct lean_results_1 _res = l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32(v_id_1353_, v_enableLog_boxed_1360_, v___y_1355_, v___y_1356_, v___y_1357_, v___y_1358_);
v_res_1361_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1361_, 0, _res.v0);
}
lean_dec(v___y_1358_);
lean_dec_ref(v___y_1357_);
lean_dec(v___y_1356_);
lean_dec_ref(v___y_1355_);
return v_res_1361_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22___lam__0(lean_object* v___x_1362_, lean_object* v___y_1363_, lean_object* v___y_1364_, lean_object* v___y_1365_, lean_object* v___y_1366_){
_start:
{
uint8_t v_tag_1368_; 
v_tag_1368_ = 0;
struct lean_results_1 _res = {v___x_1362_, v_tag_1368_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22___lam__0___boxed(lean_object* v___x_1369_, lean_object* v___y_1370_, lean_object* v___y_1371_, lean_object* v___y_1372_, lean_object* v___y_1373_, lean_object* v___y_1374_){
_start:
{
lean_object* v_res_1375_; 
{
struct lean_results_1 _res = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22___lam__0(v___x_1369_, v___y_1370_, v___y_1371_, v___y_1372_, v___y_1373_);
v_res_1375_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1375_, 0, _res.v0);
}
lean_dec(v___y_1373_);
lean_dec_ref(v___y_1372_);
lean_dec(v___y_1371_);
lean_dec_ref(v___y_1370_);
return v_res_1375_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25(lean_object* v_n_u2080_1380_, lean_object* v_filter_1381_, lean_object* v_view_x3f_1382_, lean_object* v_n_1383_, lean_object* v___y_1384_, lean_object* v___y_1385_, lean_object* v___y_1386_, lean_object* v___y_1387_){
_start:
{
lean_object* v___y_1393_; lean_object* v___y_1394_; lean_object* v___y_1411_; lean_object* v___y_1412_; lean_object* v___y_1427_; 
if (lean_obj_tag(v_view_x3f_1382_) == 1)
{
lean_object* v_val_1441_; lean_object* v_imported_1442_; lean_object* v_ctx_1443_; lean_object* v_scopes_1444_; lean_object* v___x_1446_; uint8_t v_isShared_1447_; uint8_t v_isSharedCheck_1452_; 
v_val_1441_ = lean_ctor_get(v_view_x3f_1382_, 0);
lean_inc(v_val_1441_);
lean_dec_ref_known(v_view_x3f_1382_, 1);
v_imported_1442_ = lean_ctor_get(v_val_1441_, 1);
v_ctx_1443_ = lean_ctor_get(v_val_1441_, 2);
v_scopes_1444_ = lean_ctor_get(v_val_1441_, 3);
v_isSharedCheck_1452_ = !lean_is_exclusive(v_val_1441_);
if (v_isSharedCheck_1452_ == 0)
{
lean_object* v_unused_1453_; 
v_unused_1453_ = lean_ctor_get(v_val_1441_, 0);
lean_dec(v_unused_1453_);
v___x_1446_ = v_val_1441_;
v_isShared_1447_ = v_isSharedCheck_1452_;
goto v_resetjp_1445_;
}
else
{
lean_inc(v_scopes_1444_);
lean_inc(v_ctx_1443_);
lean_inc(v_imported_1442_);
lean_dec(v_val_1441_);
v___x_1446_ = lean_box(0);
v_isShared_1447_ = v_isSharedCheck_1452_;
goto v_resetjp_1445_;
}
v_resetjp_1445_:
{
lean_object* v___x_1449_; 
if (v_isShared_1447_ == 0)
{
lean_ctor_set(v___x_1446_, 0, v_n_1383_);
v___x_1449_ = v___x_1446_;
goto v_reusejp_1448_;
}
else
{
lean_object* v_reuseFailAlloc_1451_; 
v_reuseFailAlloc_1451_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1451_, 0, v_n_1383_);
lean_ctor_set(v_reuseFailAlloc_1451_, 1, v_imported_1442_);
lean_ctor_set(v_reuseFailAlloc_1451_, 2, v_ctx_1443_);
lean_ctor_set(v_reuseFailAlloc_1451_, 3, v_scopes_1444_);
v___x_1449_ = v_reuseFailAlloc_1451_;
goto v_reusejp_1448_;
}
v_reusejp_1448_:
{
lean_object* v___x_1450_; 
v___x_1450_ = l_Lean_MacroScopesView_review(v___x_1449_);
v___y_1427_ = v___x_1450_;
goto v___jp_1426_;
}
}
}
else
{
lean_dec(v_view_x3f_1382_);
v___y_1427_ = v_n_1383_;
goto v___jp_1426_;
}
v___jp_1389_:
{
lean_object* v___x_1390_; uint8_t v_tag_1391_; 
v___x_1390_ = lean_box(0);
v_tag_1391_ = 0;
struct lean_results_1 _res = {v___x_1390_, v_tag_1391_};
return _res;
}
v___jp_1392_:
{
lean_object* v___x_1395_; 
lean_inc_ref(v___y_1394_);
lean_inc(v___y_1387_);
lean_inc_ref(v___y_1386_);
lean_inc(v___y_1385_);
lean_inc_ref(v___y_1384_);
v___x_1395_ = lean_apply_5(v___y_1394_, v___y_1384_, v___y_1385_, v___y_1386_, v___y_1387_, lean_box(0));
if (lean_ptr_tag(v___x_1395_) == 0)
{
lean_object* v_a_1396_; 
v_a_1396_ = lean_ctor_get(v___x_1395_, 0);
lean_inc(v_a_1396_);
lean_dec_ref_known(v___x_1395_, 1);
if (!lean_is_scalar(v_a_1396_))
{
lean_object* v___x_1400_; uint8_t v_isShared_1401_; uint8_t v_isSharedCheck_1406_; 
v_isSharedCheck_1406_ = !lean_is_exclusive(v_a_1396_);
if (v_isSharedCheck_1406_ == 0)
{
lean_object* v_unused_1407_; 
v_unused_1407_ = lean_ctor_get(v_a_1396_, 0);
lean_dec(v_unused_1407_);
v___x_1400_ = v_a_1396_;
v_isShared_1401_ = v_isSharedCheck_1406_;
goto v_resetjp_1399_;
}
else
{
lean_dec(v_a_1396_);
v___x_1400_ = lean_box(0);
v_isShared_1401_ = v_isSharedCheck_1406_;
goto v_resetjp_1399_;
}
v_resetjp_1399_:
{
lean_object* v___x_1403_; 
if (v_isShared_1401_ == 0)
{
lean_ctor_set(v___x_1400_, 0, v___y_1393_);
v___x_1403_ = v___x_1400_;
goto v_reusejp_1402_;
}
else
{
lean_object* v_reuseFailAlloc_1405_; 
v_reuseFailAlloc_1405_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1405_, 0, v___y_1393_);
v___x_1403_ = v_reuseFailAlloc_1405_;
goto v_reusejp_1402_;
}
v_reusejp_1402_:
{
uint8_t v_tag_1404_; 
v_tag_1404_ = 0;
struct lean_results_1 _res = {v___x_1403_, v_tag_1404_};
return _res;
}
}
}
else
{
lean_object* v___x_1397_; uint8_t v_tag_1398_; 
lean_dec(v___y_1393_);
v___x_1397_ = lean_box(0);
v_tag_1398_ = 0;
struct lean_results_1 _res = {v___x_1397_, v_tag_1398_};
return _res;
}
}
else
{
lean_object* v_a_1408_; uint8_t v_tag_1409_; 
lean_dec(v___y_1393_);
v_a_1408_ = lean_ctor_get(v___x_1395_, 0);
lean_inc(v_a_1408_);
lean_dec_ref_known(v___x_1395_, 1);
v_tag_1409_ = 1;
struct lean_results_1 _res = {v_a_1408_, v_tag_1409_};
return _res;
}
}
v___jp_1410_:
{
lean_object* v___x_1413_; 
lean_inc_ref(v___y_1412_);
lean_inc(v___y_1387_);
lean_inc_ref(v___y_1386_);
lean_inc(v___y_1385_);
lean_inc_ref(v___y_1384_);
v___x_1413_ = lean_apply_5(v___y_1412_, v___y_1384_, v___y_1385_, v___y_1386_, v___y_1387_, lean_box(0));
if (lean_ptr_tag(v___x_1413_) == 0)
{
lean_object* v_a_1414_; 
v_a_1414_ = lean_ctor_get(v___x_1413_, 0);
lean_inc(v_a_1414_);
lean_dec_ref_known(v___x_1413_, 1);
if (!lean_is_scalar(v_a_1414_))
{
lean_object* v___x_1417_; 
lean_dec_ref_known(v_a_1414_, 1);
lean_inc(v___y_1387_);
lean_inc_ref(v___y_1386_);
lean_inc(v___y_1385_);
lean_inc_ref(v___y_1384_);
lean_inc(v___y_1411_);
v___x_1417_ = lean_apply_6(v_filter_1381_, v___y_1411_, v___y_1384_, v___y_1385_, v___y_1386_, v___y_1387_, lean_box(0));
if (lean_ptr_tag(v___x_1417_) == 0)
{
lean_object* v_a_1418_; uint8_t v___x_1419_; 
v_a_1418_ = lean_ctor_get(v___x_1417_, 0);
lean_inc(v_a_1418_);
lean_dec_ref_known(v___x_1417_, 1);
v___x_1419_ = lean_unbox(v_a_1418_);
lean_dec(v_a_1418_);
if (v___x_1419_ == 0)
{
lean_object* v___f_1420_; 
v___f_1420_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25___closed__0));
v___y_1393_ = v___y_1411_;
v___y_1394_ = v___f_1420_;
goto v___jp_1392_;
}
else
{
lean_object* v___f_1421_; 
v___f_1421_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25___closed__1));
v___y_1393_ = v___y_1411_;
v___y_1394_ = v___f_1421_;
goto v___jp_1392_;
}
}
else
{
lean_object* v_a_1422_; uint8_t v_tag_1423_; 
lean_dec(v___y_1411_);
v_a_1422_ = lean_ctor_get(v___x_1417_, 0);
lean_inc(v_a_1422_);
lean_dec_ref_known(v___x_1417_, 1);
v_tag_1423_ = 1;
struct lean_results_1 _res = {v_a_1422_, v_tag_1423_};
return _res;
}
}
else
{
lean_object* v___x_1415_; uint8_t v_tag_1416_; 
lean_dec(v___y_1411_);
lean_dec_ref(v_filter_1381_);
v___x_1415_ = lean_box(0);
v_tag_1416_ = 0;
struct lean_results_1 _res = {v___x_1415_, v_tag_1416_};
return _res;
}
}
else
{
lean_object* v_a_1424_; uint8_t v_tag_1425_; 
lean_dec(v___y_1411_);
lean_dec_ref(v_filter_1381_);
v_a_1424_ = lean_ctor_get(v___x_1413_, 0);
lean_inc(v_a_1424_);
lean_dec_ref_known(v___x_1413_, 1);
v_tag_1425_ = 1;
struct lean_results_1 _res = {v_a_1424_, v_tag_1425_};
return _res;
}
}
v___jp_1426_:
{
uint8_t v___x_1428_; lean_object* v___y_1429_; uint8_t v___y_1430_; 
v___x_1428_ = 0;
lean_inc(v___y_1427_);
{
struct lean_results_1 _res = l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32(v___y_1427_, v___x_1428_, v___y_1384_, v___y_1385_, v___y_1386_, v___y_1387_);
v___y_1429_ = _res.v0;
v___y_1430_ = _res.v1;
}
if (v___y_1430_ == 0)
{
if (!lean_is_scalar(v___y_1429_))
{
lean_object* v_val_1433_; 
v_val_1433_ = lean_ctor_get(v___y_1429_, 0);
lean_inc(v_val_1433_);
lean_dec_ref_known(v___y_1429_, 1);
if (lean_obj_tag(v_val_1433_) == 1)
{
lean_object* v_head_1434_; lean_object* v_tail_1435_; 
v_head_1434_ = lean_ctor_get(v_val_1433_, 0);
lean_inc(v_head_1434_);
v_tail_1435_ = lean_ctor_get(v_val_1433_, 1);
lean_inc(v_tail_1435_);
lean_dec_ref_known(v_val_1433_, 2);
if (lean_obj_tag(v_tail_1435_) == 0)
{
lean_object* v_fst_1436_; uint8_t v___x_1437_; 
v_fst_1436_ = lean_ctor_get(v_head_1434_, 0);
lean_inc(v_fst_1436_);
lean_dec(v_head_1434_);
v___x_1437_ = lean_name_eq(v_fst_1436_, v_n_u2080_1380_);
lean_dec(v_fst_1436_);
if (v___x_1437_ == 0)
{
lean_object* v___f_1438_; 
v___f_1438_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25___closed__0));
v___y_1411_ = v___y_1427_;
v___y_1412_ = v___f_1438_;
goto v___jp_1410_;
}
else
{
lean_object* v___f_1439_; 
v___f_1439_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25___closed__1));
v___y_1411_ = v___y_1427_;
v___y_1412_ = v___f_1439_;
goto v___jp_1410_;
}
}
else
{
lean_dec(v_tail_1435_);
lean_dec(v_head_1434_);
lean_dec(v___y_1427_);
lean_dec_ref(v_filter_1381_);
goto v___jp_1389_;
}
}
else
{
lean_dec(v_val_1433_);
lean_dec(v___y_1427_);
lean_dec_ref(v_filter_1381_);
goto v___jp_1389_;
}
}
else
{
lean_object* v___x_1431_; uint8_t v_tag_1432_; 
lean_dec(v___y_1427_);
lean_dec_ref(v_filter_1381_);
v___x_1431_ = lean_box(0);
v_tag_1432_ = 0;
struct lean_results_1 _res = {v___x_1431_, v_tag_1432_};
return _res;
}
}
else
{
uint8_t v_tag_1440_; 
lean_dec(v___y_1427_);
lean_dec_ref(v_filter_1381_);
v_tag_1440_ = 1;
struct lean_results_1 _res = {v___y_1429_, v_tag_1440_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25___boxed(lean_object* v_n_u2080_1454_, lean_object* v_filter_1455_, lean_object* v_view_x3f_1456_, lean_object* v_n_1457_, lean_object* v___y_1458_, lean_object* v___y_1459_, lean_object* v___y_1460_, lean_object* v___y_1461_, lean_object* v___y_1462_){
_start:
{
lean_object* v_res_1463_; 
{
struct lean_results_1 _res = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25(v_n_u2080_1454_, v_filter_1455_, v_view_x3f_1456_, v_n_1457_, v___y_1458_, v___y_1459_, v___y_1460_, v___y_1461_);
v_res_1463_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1463_, 0, _res.v0);
}
lean_dec(v___y_1461_);
lean_dec_ref(v___y_1460_);
lean_dec(v___y_1459_);
lean_dec_ref(v___y_1458_);
lean_dec(v_n_u2080_1454_);
return v_res_1463_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22_spec__28___redArg(lean_object* v_n_u2080_1464_, lean_object* v_filter_1465_, lean_object* v_view_x3f_1466_, lean_object* v_a_1467_, lean_object* v_b_1468_, lean_object* v___y_1469_, lean_object* v___y_1470_, lean_object* v___y_1471_, lean_object* v___y_1472_){
_start:
{
lean_object* v___x_1474_; lean_object* v_it_1476_; lean_object* v_out_1477_; lean_object* v___x_1498_; 
v___x_1474_ = lean_box(0);
v___x_1498_ = lean_box(0);
switch(lean_obj_tag(v_a_1467_))
{
case 0:
{
lean_object* v___x_1499_; uint8_t v_tag_1500_; 
lean_dec(v_view_x3f_1466_);
lean_dec_ref(v_filter_1465_);
v___x_1499_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1499_, 0, v_b_1468_);
v_tag_1500_ = 0;
struct lean_results_1 _res = {v___x_1499_, v_tag_1500_};
return _res;
}
case 1:
{
lean_object* v_pre_1501_; lean_object* v_str_1502_; lean_object* v___x_1503_; 
v_pre_1501_ = lean_ctor_get(v_a_1467_, 0);
lean_inc(v_pre_1501_);
v_str_1502_ = lean_ctor_get(v_a_1467_, 1);
lean_inc_ref(v_str_1502_);
lean_dec_ref_known(v_a_1467_, 2);
v___x_1503_ = l_Lean_Name_str___override(v___x_1498_, v_str_1502_);
v_it_1476_ = v_pre_1501_;
v_out_1477_ = v___x_1503_;
goto v___jp_1475_;
}
case 2:
{
lean_object* v_pre_1504_; lean_object* v_i_1505_; lean_object* v___x_1506_; 
v_pre_1504_ = lean_ctor_get(v_a_1467_, 0);
lean_inc(v_pre_1504_);
v_i_1505_ = lean_ctor_get(v_a_1467_, 1);
lean_inc(v_i_1505_);
lean_dec_ref_known(v_a_1467_, 2);
v___x_1506_ = l_Lean_Name_num___override(v___x_1498_, v_i_1505_);
v_it_1476_ = v_pre_1504_;
v_out_1477_ = v___x_1506_;
goto v___jp_1475_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1475_:
{
lean_object* v_snd_1478_; lean_object* v___x_1480_; uint8_t v_isShared_1481_; uint8_t v_isSharedCheck_1496_; 
v_snd_1478_ = lean_ctor_get(v_b_1468_, 1);
v_isSharedCheck_1496_ = !lean_is_exclusive(v_b_1468_);
if (v_isSharedCheck_1496_ == 0)
{
lean_object* v_unused_1497_; 
v_unused_1497_ = lean_ctor_get(v_b_1468_, 0);
lean_dec(v_unused_1497_);
v___x_1480_ = v_b_1468_;
v_isShared_1481_ = v_isSharedCheck_1496_;
goto v_resetjp_1479_;
}
else
{
lean_inc(v_snd_1478_);
lean_dec(v_b_1468_);
v___x_1480_ = lean_box(0);
v_isShared_1481_ = v_isSharedCheck_1496_;
goto v_resetjp_1479_;
}
v_resetjp_1479_:
{
lean_object* v___x_1482_; lean_object* v___y_1483_; uint8_t v___y_1484_; 
v___x_1482_ = l_Lean_Name_appendCore(v_out_1477_, v_snd_1478_);
lean_dec(v_out_1477_);
lean_inc(v___x_1482_);
lean_inc(v_view_x3f_1466_);
lean_inc_ref(v_filter_1465_);
{
struct lean_results_1 _res = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25(v_n_u2080_1464_, v_filter_1465_, v_view_x3f_1466_, v___x_1482_, v___y_1469_, v___y_1470_, v___y_1471_, v___y_1472_);
v___y_1483_ = _res.v0;
v___y_1484_ = _res.v1;
}
if (v___y_1484_ == 0)
{
if (!lean_is_scalar(v___y_1483_))
{
lean_object* v___x_1491_; 
lean_dec(v_it_1476_);
lean_dec(v_view_x3f_1466_);
lean_dec_ref(v_filter_1465_);
if (v_isShared_1481_ == 0)
{
lean_ctor_set(v___x_1480_, 1, v___x_1482_);
lean_ctor_set(v___x_1480_, 0, v___y_1483_);
v___x_1491_ = v___x_1480_;
goto v_reusejp_1490_;
}
else
{
lean_object* v_reuseFailAlloc_1494_; 
v_reuseFailAlloc_1494_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1494_, 0, v___y_1483_);
lean_ctor_set(v_reuseFailAlloc_1494_, 1, v___x_1482_);
v___x_1491_ = v_reuseFailAlloc_1494_;
goto v_reusejp_1490_;
}
v_reusejp_1490_:
{
lean_object* v___x_1492_; uint8_t v_tag_1493_; 
v___x_1492_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1492_, 0, v___x_1491_);
v_tag_1493_ = 0;
struct lean_results_1 _res = {v___x_1492_, v_tag_1493_};
return _res;
}
}
else
{
lean_object* v___x_1486_; 
if (v_isShared_1481_ == 0)
{
lean_ctor_set(v___x_1480_, 1, v___x_1482_);
lean_ctor_set(v___x_1480_, 0, v___x_1474_);
v___x_1486_ = v___x_1480_;
goto v_reusejp_1485_;
}
else
{
lean_object* v_reuseFailAlloc_1489_; 
v_reuseFailAlloc_1489_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1489_, 0, v___x_1474_);
lean_ctor_set(v_reuseFailAlloc_1489_, 1, v___x_1482_);
v___x_1486_ = v_reuseFailAlloc_1489_;
goto v_reusejp_1485_;
}
v_reusejp_1485_:
{
v_a_1467_ = v_it_1476_;
v_b_1468_ = v___x_1486_;
goto _start;
}
}
}
else
{
uint8_t v_tag_1495_; 
lean_dec(v___x_1482_);
lean_del_object(v___x_1480_);
lean_dec(v_it_1476_);
lean_dec(v_view_x3f_1466_);
lean_dec_ref(v_filter_1465_);
v_tag_1495_ = 1;
struct lean_results_1 _res = {v___y_1483_, v_tag_1495_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22_spec__28___redArg___boxed(lean_object* v_n_u2080_1507_, lean_object* v_filter_1508_, lean_object* v_view_x3f_1509_, lean_object* v_a_1510_, lean_object* v_b_1511_, lean_object* v___y_1512_, lean_object* v___y_1513_, lean_object* v___y_1514_, lean_object* v___y_1515_, lean_object* v___y_1516_){
_start:
{
lean_object* v_res_1517_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22_spec__28___redArg(v_n_u2080_1507_, v_filter_1508_, v_view_x3f_1509_, v_a_1510_, v_b_1511_, v___y_1512_, v___y_1513_, v___y_1514_, v___y_1515_);
v_res_1517_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1517_, 0, _res.v0);
}
lean_dec(v___y_1515_);
lean_dec_ref(v___y_1514_);
lean_dec(v___y_1513_);
lean_dec_ref(v___y_1512_);
lean_dec(v_n_u2080_1507_);
return v_res_1517_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22(lean_object* v_n_u2080_1521_, lean_object* v_filter_1522_, lean_object* v_view_x3f_1523_, lean_object* v_n_1524_, lean_object* v___y_1525_, lean_object* v___y_1526_, lean_object* v___y_1527_, lean_object* v___y_1528_){
_start:
{
lean_object* v___y_1531_; uint8_t v___x_1549_; 
v___x_1549_ = l_Lean_Name_hasMacroScopes(v_n_1524_);
if (v___x_1549_ == 0)
{
lean_object* v___f_1550_; 
v___f_1550_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25___closed__1));
v___y_1531_ = v___f_1550_;
goto v___jp_1530_;
}
else
{
lean_object* v___f_1551_; 
v___f_1551_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25___closed__0));
v___y_1531_ = v___f_1551_;
goto v___jp_1530_;
}
v___jp_1530_:
{
lean_object* v___x_1532_; 
lean_inc_ref(v___y_1531_);
lean_inc(v___y_1528_);
lean_inc_ref(v___y_1527_);
lean_inc(v___y_1526_);
lean_inc_ref(v___y_1525_);
v___x_1532_ = lean_apply_5(v___y_1531_, v___y_1525_, v___y_1526_, v___y_1527_, v___y_1528_, lean_box(0));
if (lean_ptr_tag(v___x_1532_) == 0)
{
lean_object* v_a_1533_; 
v_a_1533_ = lean_ctor_get(v___x_1532_, 0);
lean_inc(v_a_1533_);
lean_dec_ref_known(v___x_1532_, 1);
if (!lean_is_scalar(v_a_1533_))
{
lean_object* v___x_1536_; lean_object* v___x_1537_; lean_object* v___x_1538_; lean_object* v___x_1539_; lean_object* v___y_1540_; uint8_t v___y_1541_; 
lean_dec_ref_known(v_a_1533_, 1);
v___x_1536_ = l_Lean_privateToUserName(v_n_1524_);
v___x_1537_ = l_Lean_Name_revIter(v___x_1536_);
lean_dec(v___x_1536_);
v___x_1538_ = lean_box(0);
v___x_1539_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22___closed__0));
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22_spec__28___redArg(v_n_u2080_1521_, v_filter_1522_, v_view_x3f_1523_, v___x_1537_, v___x_1539_, v___y_1525_, v___y_1526_, v___y_1527_, v___y_1528_);
v___y_1540_ = _res.v0;
v___y_1541_ = _res.v1;
}
if (v___y_1541_ == 0)
{
if (!lean_is_scalar(v___y_1540_))
{
lean_object* v_val_1543_; lean_object* v_fst_1544_; uint8_t v_tag_1545_; 
v_val_1543_ = lean_ctor_get(v___y_1540_, 0);
lean_inc(v_val_1543_);
lean_dec_ref_known(v___y_1540_, 1);
v_fst_1544_ = lean_ctor_get(v_val_1543_, 0);
lean_inc(v_fst_1544_);
lean_dec(v_val_1543_);
v_tag_1545_ = 0;
struct lean_results_1 _res = {v_fst_1544_, v_tag_1545_};
return _res;
}
else
{
uint8_t v_tag_1542_; 
v_tag_1542_ = 0;
struct lean_results_1 _res = {v___x_1538_, v_tag_1542_};
return _res;
}
}
else
{
uint8_t v_tag_1546_; 
v_tag_1546_ = 1;
struct lean_results_1 _res = {v___y_1540_, v_tag_1546_};
return _res;
}
}
else
{
lean_object* v___x_1534_; uint8_t v_tag_1535_; 
lean_dec(v_n_1524_);
lean_dec(v_view_x3f_1523_);
lean_dec_ref(v_filter_1522_);
v___x_1534_ = lean_box(0);
v_tag_1535_ = 0;
struct lean_results_1 _res = {v___x_1534_, v_tag_1535_};
return _res;
}
}
else
{
lean_object* v_a_1547_; uint8_t v_tag_1548_; 
lean_dec(v_n_1524_);
lean_dec(v_view_x3f_1523_);
lean_dec_ref(v_filter_1522_);
v_a_1547_ = lean_ctor_get(v___x_1532_, 0);
lean_inc(v_a_1547_);
lean_dec_ref_known(v___x_1532_, 1);
v_tag_1548_ = 1;
struct lean_results_1 _res = {v_a_1547_, v_tag_1548_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22___boxed(lean_object* v_n_u2080_1552_, lean_object* v_filter_1553_, lean_object* v_view_x3f_1554_, lean_object* v_n_1555_, lean_object* v___y_1556_, lean_object* v___y_1557_, lean_object* v___y_1558_, lean_object* v___y_1559_, lean_object* v___y_1560_){
_start:
{
lean_object* v_res_1561_; 
{
struct lean_results_1 _res = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22(v_n_u2080_1552_, v_filter_1553_, v_view_x3f_1554_, v_n_1555_, v___y_1556_, v___y_1557_, v___y_1558_, v___y_1559_);
v_res_1561_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1561_, 0, _res.v0);
}
lean_dec(v___y_1559_);
lean_dec_ref(v___y_1558_);
lean_dec(v___y_1557_);
lean_dec_ref(v___y_1556_);
lean_dec(v_n_u2080_1552_);
return v_res_1561_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_firstM_go___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__23(lean_object* v_n_u2080_1562_, lean_object* v_filter_1563_, lean_object* v_as_1564_, lean_object* v_i_1565_, lean_object* v___y_1566_, lean_object* v___y_1567_, lean_object* v___y_1568_, lean_object* v___y_1569_){
_start:
{
lean_object* v___x_1571_; uint8_t v___x_1572_; 
v___x_1571_ = lean_array_get_size(v_as_1564_);
v___x_1572_ = lean_nat_dec_lt(v_i_1565_, v___x_1571_);
if (v___x_1572_ == 0)
{
lean_object* v___x_1573_; uint8_t v_tag_1574_; 
lean_dec(v_i_1565_);
lean_dec_ref(v_filter_1563_);
v___x_1573_ = lean_box(0);
v_tag_1574_ = 0;
struct lean_results_1 _res = {v___x_1573_, v_tag_1574_};
return _res;
}
else
{
lean_object* v___x_1575_; lean_object* v___x_1576_; lean_object* v___y_1577_; uint8_t v___y_1578_; 
v___x_1575_ = lean_box(0);
v___x_1576_ = lean_array_fget_borrowed(v_as_1564_, v_i_1565_);
lean_inc(v___x_1576_);
lean_inc_ref(v_filter_1563_);
{
struct lean_results_1 _res = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22(v_n_u2080_1562_, v_filter_1563_, v___x_1575_, v___x_1576_, v___y_1566_, v___y_1567_, v___y_1568_, v___y_1569_);
v___y_1577_ = _res.v0;
v___y_1578_ = _res.v1;
}
if (v___y_1578_ == 0)
{
if (!lean_is_scalar(v___y_1577_))
{
lean_dec(v_i_1565_);
lean_dec_ref(v_filter_1563_);
struct lean_results_1 _res = {v___y_1577_, v___y_1578_};
return _res;
}
else
{
lean_object* v___x_1579_; lean_object* v___x_1580_; 
v___x_1579_ = lean_unsigned_to_nat(1u);
v___x_1580_ = lean_nat_add(v_i_1565_, v___x_1579_);
lean_dec(v_i_1565_);
v_i_1565_ = v___x_1580_;
goto _start;
}
}
else
{
lean_dec(v_i_1565_);
lean_dec_ref(v_filter_1563_);
struct lean_results_1 _res = {v___y_1577_, v___y_1578_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_firstM_go___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__23___boxed(lean_object* v_n_u2080_1583_, lean_object* v_filter_1584_, lean_object* v_as_1585_, lean_object* v_i_1586_, lean_object* v___y_1587_, lean_object* v___y_1588_, lean_object* v___y_1589_, lean_object* v___y_1590_, lean_object* v___y_1591_){
_start:
{
lean_object* v_res_1592_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_firstM_go___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__23(v_n_u2080_1583_, v_filter_1584_, v_as_1585_, v_i_1586_, v___y_1587_, v___y_1588_, v___y_1589_, v___y_1590_);
v_res_1592_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1592_, 0, _res.v0);
}
lean_dec(v___y_1590_);
lean_dec_ref(v___y_1589_);
lean_dec(v___y_1588_);
lean_dec_ref(v___y_1587_);
lean_dec_ref(v_as_1585_);
lean_dec(v_n_u2080_1583_);
return v_res_1592_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__24(lean_object* v_n_u2081_1593_, lean_object* v_as_1594_, size_t v_i_1595_, size_t v_stop_1596_, lean_object* v_b_1597_){
_start:
{
lean_object* v___y_1599_; uint8_t v___x_1603_; 
v___x_1603_ = lean_usize_dec_eq(v_i_1595_, v_stop_1596_);
if (v___x_1603_ == 0)
{
lean_object* v___x_1604_; lean_object* v___x_1605_; lean_object* v___x_1606_; uint8_t v___x_1607_; 
v___x_1604_ = lean_array_uget_borrowed(v_as_1594_, v_i_1595_);
v___x_1605_ = l_Lean_Name_getPrefix(v___x_1604_);
v___x_1606_ = l_Lean_Name_getPrefix(v_n_u2081_1593_);
v___x_1607_ = l_Lean_Name_isPrefixOf(v___x_1605_, v___x_1606_);
lean_dec(v___x_1606_);
lean_dec(v___x_1605_);
if (v___x_1607_ == 0)
{
v___y_1599_ = v_b_1597_;
goto v___jp_1598_;
}
else
{
lean_object* v___x_1608_; 
lean_inc(v___x_1604_);
v___x_1608_ = lean_array_push(v_b_1597_, v___x_1604_);
v___y_1599_ = v___x_1608_;
goto v___jp_1598_;
}
}
else
{
return v_b_1597_;
}
v___jp_1598_:
{
size_t v___x_1600_; size_t v___x_1601_; 
v___x_1600_ = ((size_t)1ULL);
v___x_1601_ = lean_usize_add(v_i_1595_, v___x_1600_);
v_i_1595_ = v___x_1601_;
v_b_1597_ = v___y_1599_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__24___boxed(lean_object* v_n_u2081_1609_, lean_object* v_as_1610_, lean_object* v_i_1611_, lean_object* v_stop_1612_, lean_object* v_b_1613_){
_start:
{
size_t v_i_boxed_1614_; size_t v_stop_boxed_1615_; lean_object* v_res_1616_; 
v_i_boxed_1614_ = lean_unbox_usize(v_i_1611_);
lean_dec(v_i_1611_);
v_stop_boxed_1615_ = lean_unbox_usize(v_stop_1612_);
lean_dec(v_stop_1612_);
v_res_1616_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__24(v_n_u2081_1609_, v_as_1610_, v_i_boxed_1614_, v_stop_boxed_1615_, v_b_1613_);
lean_dec_ref(v_as_1610_);
lean_dec(v_n_u2081_1609_);
return v_res_1616_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15(lean_object* v_n_u2080_1619_, uint8_t v_fullNames_1620_, uint8_t v_allowHorizAliases_1621_, lean_object* v_filter_1622_, lean_object* v___y_1623_, lean_object* v___y_1624_, lean_object* v___y_1625_, lean_object* v___y_1626_){
_start:
{
lean_object* v_view_1628_; lean_object* v_name_1629_; lean_object* v_n_u2081_1630_; 
lean_inc(v_n_u2080_1619_);
v_view_1628_ = l_Lean_extractMacroScopes(v_n_u2080_1619_);
v_name_1629_ = lean_ctor_get(v_view_1628_, 0);
lean_inc(v_name_1629_);
v_n_u2081_1630_ = l_Lean_privateToUserName(v_name_1629_);
if (v_fullNames_1620_ == 0)
{
lean_object* v___x_1631_; lean_object* v_aliases_1633_; lean_object* v_env_1642_; lean_object* v___x_1643_; lean_object* v___x_1644_; 
v___x_1631_ = lean_st_ref_get(v___y_1626_);
v_env_1642_ = lean_ctor_get(v___x_1631_, 0);
lean_inc_ref(v_env_1642_);
lean_dec(v___x_1631_);
lean_inc(v_n_u2080_1619_);
v___x_1643_ = l_Lean_getRevAliases(v_env_1642_, v_n_u2080_1619_);
lean_dec_ref(v_env_1642_);
v___x_1644_ = lean_array_mk(v___x_1643_);
if (v_allowHorizAliases_1621_ == 0)
{
lean_object* v___x_1645_; lean_object* v___x_1646_; lean_object* v___x_1647_; uint8_t v___x_1648_; 
v___x_1645_ = lean_unsigned_to_nat(0u);
v___x_1646_ = lean_array_get_size(v___x_1644_);
v___x_1647_ = ((lean_object*)(l_Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15___closed__0));
v___x_1648_ = lean_nat_dec_lt(v___x_1645_, v___x_1646_);
if (v___x_1648_ == 0)
{
lean_dec_ref(v___x_1644_);
v_aliases_1633_ = v___x_1647_;
goto v___jp_1632_;
}
else
{
size_t v___x_1649_; size_t v___x_1650_; lean_object* v___x_1651_; 
v___x_1649_ = ((size_t)0ULL);
v___x_1650_ = lean_usize_of_nat(v___x_1646_);
v___x_1651_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__24(v_n_u2081_1630_, v___x_1644_, v___x_1649_, v___x_1650_, v___x_1647_);
lean_dec_ref(v___x_1644_);
v_aliases_1633_ = v___x_1651_;
goto v___jp_1632_;
}
}
else
{
v_aliases_1633_ = v___x_1644_;
goto v___jp_1632_;
}
v___jp_1632_:
{
lean_object* v___x_1634_; lean_object* v___y_1635_; uint8_t v___y_1636_; 
v___x_1634_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_filter_1622_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_firstM_go___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__23(v_n_u2080_1619_, v_filter_1622_, v_aliases_1633_, v___x_1634_, v___y_1623_, v___y_1624_, v___y_1625_, v___y_1626_);
v___y_1635_ = _res.v0;
v___y_1636_ = _res.v1;
}
lean_dec_ref(v_aliases_1633_);
if (v___y_1636_ == 0)
{
if (!lean_is_scalar(v___y_1635_))
{
lean_dec(v_n_u2081_1630_);
lean_dec_ref(v_view_1628_);
lean_dec_ref(v_filter_1622_);
lean_dec(v_n_u2080_1619_);
struct lean_results_1 _res = {v___y_1635_, v___y_1636_};
return _res;
}
else
{
lean_object* v___x_1637_; lean_object* v___x_1638_; lean_object* v___x_1639_; lean_object* v___y_1640_; uint8_t v___y_1641_; 
v___x_1637_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1637_, 0, v_view_1628_);
v___x_1638_ = l_Lean_rootNamespace;
v___x_1639_ = l_Lean_Name_append(v___x_1638_, v_n_u2081_1630_);
{
struct lean_results_1 _res = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22(v_n_u2080_1619_, v_filter_1622_, v___x_1637_, v___x_1639_, v___y_1623_, v___y_1624_, v___y_1625_, v___y_1626_);
v___y_1640_ = _res.v0;
v___y_1641_ = _res.v1;
}
lean_dec(v_n_u2080_1619_);
struct lean_results_1 _res = {v___y_1640_, v___y_1641_};
return _res;
}
}
else
{
lean_dec(v_n_u2081_1630_);
lean_dec_ref(v_view_1628_);
lean_dec_ref(v_filter_1622_);
lean_dec(v_n_u2080_1619_);
struct lean_results_1 _res = {v___y_1635_, v___y_1636_};
return _res;
}
}
}
else
{
lean_object* v___x_1652_; lean_object* v___y_1653_; uint8_t v___y_1654_; 
v___x_1652_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1652_, 0, v_view_1628_);
lean_inc(v_n_u2081_1630_);
lean_inc_ref(v___x_1652_);
lean_inc_ref(v_filter_1622_);
{
struct lean_results_1 _res = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25(v_n_u2080_1619_, v_filter_1622_, v___x_1652_, v_n_u2081_1630_, v___y_1623_, v___y_1624_, v___y_1625_, v___y_1626_);
v___y_1653_ = _res.v0;
v___y_1654_ = _res.v1;
}
if (v___y_1654_ == 0)
{
if (!lean_is_scalar(v___y_1653_))
{
lean_dec_ref_known(v___x_1652_, 1);
lean_dec(v_n_u2081_1630_);
lean_dec_ref(v_filter_1622_);
lean_dec(v_n_u2080_1619_);
struct lean_results_1 _res = {v___y_1653_, v___y_1654_};
return _res;
}
else
{
lean_object* v___x_1655_; lean_object* v___x_1656_; lean_object* v___y_1657_; uint8_t v___y_1658_; 
v___x_1655_ = l_Lean_rootNamespace;
v___x_1656_ = l_Lean_Name_append(v___x_1655_, v_n_u2081_1630_);
{
struct lean_results_1 _res = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25(v_n_u2080_1619_, v_filter_1622_, v___x_1652_, v___x_1656_, v___y_1623_, v___y_1624_, v___y_1625_, v___y_1626_);
v___y_1657_ = _res.v0;
v___y_1658_ = _res.v1;
}
lean_dec(v_n_u2080_1619_);
struct lean_results_1 _res = {v___y_1657_, v___y_1658_};
return _res;
}
}
else
{
lean_dec_ref_known(v___x_1652_, 1);
lean_dec(v_n_u2081_1630_);
lean_dec_ref(v_filter_1622_);
lean_dec(v_n_u2080_1619_);
struct lean_results_1 _res = {v___y_1653_, v___y_1654_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15___boxed(lean_object* v_n_u2080_1659_, lean_object* v_fullNames_1660_, lean_object* v_allowHorizAliases_1661_, lean_object* v_filter_1662_, lean_object* v___y_1663_, lean_object* v___y_1664_, lean_object* v___y_1665_, lean_object* v___y_1666_, lean_object* v___y_1667_){
_start:
{
uint8_t v_fullNames_boxed_1668_; uint8_t v_allowHorizAliases_boxed_1669_; lean_object* v_res_1670_; 
v_fullNames_boxed_1668_ = lean_unbox(v_fullNames_1660_);
v_allowHorizAliases_boxed_1669_ = lean_unbox(v_allowHorizAliases_1661_);
{
struct lean_results_1 _res = l_Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15(v_n_u2080_1659_, v_fullNames_boxed_1668_, v_allowHorizAliases_boxed_1669_, v_filter_1662_, v___y_1663_, v___y_1664_, v___y_1665_, v___y_1666_);
v_res_1670_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1670_, 0, _res.v0);
}
lean_dec(v___y_1666_);
lean_dec_ref(v___y_1665_);
lean_dec(v___y_1664_);
lean_dec_ref(v___y_1663_);
return v_res_1670_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__26___redArg___lam__0(lean_object* v_localDecl_1671_, lean_object* v_givenName_1672_){
_start:
{
lean_object* v___x_1673_; uint8_t v___x_1674_; 
v___x_1673_ = l_Lean_LocalDecl_userName(v_localDecl_1671_);
v___x_1674_ = lean_name_eq(v___x_1673_, v_givenName_1672_);
lean_dec(v___x_1673_);
if (v___x_1674_ == 0)
{
lean_object* v___x_1675_; 
lean_dec_ref(v_localDecl_1671_);
v___x_1675_ = lean_box(0);
return v___x_1675_;
}
else
{
lean_object* v___x_1676_; 
v___x_1676_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1676_, 0, v_localDecl_1671_);
return v___x_1676_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__26___redArg___lam__0___boxed(lean_object* v_localDecl_1677_, lean_object* v_givenName_1678_){
_start:
{
lean_object* v_res_1679_; 
v_res_1679_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__26___redArg___lam__0(v_localDecl_1677_, v_givenName_1678_);
lean_dec(v_givenName_1678_);
return v_res_1679_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__22___redArg(lean_object* v_t_1680_, lean_object* v_k_1681_){
_start:
{
if (!lean_is_scalar(v_t_1680_))
{
lean_object* v_k_1682_; lean_object* v_v_1683_; lean_object* v_l_1684_; lean_object* v_r_1685_; uint8_t v___x_1686_; 
v_k_1682_ = lean_ctor_get(v_t_1680_, 1);
v_v_1683_ = lean_ctor_get(v_t_1680_, 2);
v_l_1684_ = lean_ctor_get(v_t_1680_, 3);
v_r_1685_ = lean_ctor_get(v_t_1680_, 4);
v___x_1686_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_1681_, v_k_1682_);
switch(v___x_1686_)
{
case 0:
{
v_t_1680_ = v_l_1684_;
goto _start;
}
case 1:
{
lean_object* v___x_1688_; 
lean_inc(v_v_1683_);
v___x_1688_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1688_, 0, v_v_1683_);
return v___x_1688_;
}
case 2:
{
v_t_1680_ = v_r_1685_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_1690_; 
v___x_1690_ = lean_box(0);
return v___x_1690_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__22___redArg___boxed(lean_object* v_t_1691_, lean_object* v_k_1692_){
_start:
{
lean_object* v_res_1693_; 
v_res_1693_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__22___redArg(v_t_1691_, v_k_1692_);
lean_dec(v_k_1692_);
lean_dec(v_t_1691_);
return v_res_1693_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__26___redArg(lean_object* v_givenName_1694_, lean_object* v_auxDeclToFullName_1695_, lean_object* v___x_1696_, lean_object* v_givenNameView_1697_, lean_object* v_as_1698_, lean_object* v_i_1699_){
_start:
{
lean_object* v_zero_1700_; uint8_t v_isZero_1701_; 
v_zero_1700_ = lean_unsigned_to_nat(0u);
v_isZero_1701_ = lean_nat_dec_eq(v_i_1699_, v_zero_1700_);
if (v_isZero_1701_ == 1)
{
lean_object* v___x_1702_; 
lean_dec(v_i_1699_);
lean_dec_ref(v_givenNameView_1697_);
lean_dec(v___x_1696_);
v___x_1702_ = lean_box(0);
return v___x_1702_;
}
else
{
lean_object* v_one_1703_; lean_object* v_n_1704_; lean_object* v___y_1706_; lean_object* v___x_1708_; 
v_one_1703_ = lean_unsigned_to_nat(1u);
v_n_1704_ = lean_nat_sub(v_i_1699_, v_one_1703_);
lean_dec(v_i_1699_);
v___x_1708_ = lean_array_fget_borrowed(v_as_1698_, v_n_1704_);
if (!lean_is_scalar(v___x_1708_))
{
lean_object* v_val_1710_; uint8_t v___x_1711_; 
v_val_1710_ = lean_ctor_get(v___x_1708_, 0);
v___x_1711_ = l_Lean_LocalDecl_isAuxDecl(v_val_1710_);
if (v___x_1711_ == 0)
{
lean_object* v___x_1712_; 
lean_inc(v_val_1710_);
v___x_1712_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__26___redArg___lam__0(v_val_1710_, v_givenName_1694_);
v___y_1706_ = v___x_1712_;
goto v___jp_1705_;
}
else
{
lean_object* v___x_1713_; lean_object* v___x_1714_; 
v___x_1713_ = l_Lean_LocalDecl_fvarId(v_val_1710_);
v___x_1714_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__22___redArg(v_auxDeclToFullName_1695_, v___x_1713_);
lean_dec(v___x_1713_);
if (lean_obj_tag(v___x_1714_) == 1)
{
lean_object* v_val_1715_; lean_object* v_fullDeclView_1716_; lean_object* v_name_1717_; lean_object* v_imported_1718_; lean_object* v_ctx_1719_; lean_object* v_scopes_1720_; lean_object* v___x_1722_; uint8_t v_isShared_1723_; uint8_t v_isSharedCheck_1740_; 
v_val_1715_ = lean_ctor_get(v___x_1714_, 0);
lean_inc(v_val_1715_);
lean_dec_ref_known(v___x_1714_, 1);
v_fullDeclView_1716_ = l_Lean_extractMacroScopes(v_val_1715_);
v_name_1717_ = lean_ctor_get(v_fullDeclView_1716_, 0);
v_imported_1718_ = lean_ctor_get(v_fullDeclView_1716_, 1);
v_ctx_1719_ = lean_ctor_get(v_fullDeclView_1716_, 2);
v_scopes_1720_ = lean_ctor_get(v_fullDeclView_1716_, 3);
v_isSharedCheck_1740_ = !lean_is_exclusive(v_fullDeclView_1716_);
if (v_isSharedCheck_1740_ == 0)
{
v___x_1722_ = v_fullDeclView_1716_;
v_isShared_1723_ = v_isSharedCheck_1740_;
goto v_resetjp_1721_;
}
else
{
lean_inc(v_scopes_1720_);
lean_inc(v_ctx_1719_);
lean_inc(v_imported_1718_);
lean_inc(v_name_1717_);
lean_dec(v_fullDeclView_1716_);
v___x_1722_ = lean_box(0);
v_isShared_1723_ = v_isSharedCheck_1740_;
goto v_resetjp_1721_;
}
v_resetjp_1721_:
{
lean_object* v___y_1725_; lean_object* v___x_1738_; 
lean_inc(v_name_1717_);
v___x_1738_ = l_Lean_privateToUserName_x3f(v_name_1717_);
if (!lean_is_scalar(v___x_1738_))
{
lean_object* v_val_1739_; 
lean_dec(v_name_1717_);
v_val_1739_ = lean_ctor_get(v___x_1738_, 0);
lean_inc(v_val_1739_);
lean_dec_ref_known(v___x_1738_, 1);
v___y_1725_ = v_val_1739_;
goto v___jp_1724_;
}
else
{
v___y_1725_ = v_name_1717_;
goto v___jp_1724_;
}
v___jp_1724_:
{
lean_object* v_fullDeclView_1727_; 
if (v_isShared_1723_ == 0)
{
lean_ctor_set(v___x_1722_, 0, v___y_1725_);
v_fullDeclView_1727_ = v___x_1722_;
goto v_reusejp_1726_;
}
else
{
lean_object* v_reuseFailAlloc_1737_; 
v_reuseFailAlloc_1737_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1737_, 0, v___y_1725_);
lean_ctor_set(v_reuseFailAlloc_1737_, 1, v_imported_1718_);
lean_ctor_set(v_reuseFailAlloc_1737_, 2, v_ctx_1719_);
lean_ctor_set(v_reuseFailAlloc_1737_, 3, v_scopes_1720_);
v_fullDeclView_1727_ = v_reuseFailAlloc_1737_;
goto v_reusejp_1726_;
}
v_reusejp_1726_:
{
lean_object* v_fullDeclName_1728_; uint8_t v___x_1729_; 
lean_inc_ref(v_fullDeclView_1727_);
v_fullDeclName_1728_ = l_Lean_MacroScopesView_review(v_fullDeclView_1727_);
v___x_1729_ = l_Lean_Name_isPrefixOf(v___x_1696_, v_fullDeclName_1728_);
if (v___x_1729_ == 0)
{
lean_object* v___x_1730_; 
lean_dec_ref(v_fullDeclView_1727_);
lean_inc(v___x_1696_);
lean_inc_ref(v_givenNameView_1697_);
lean_inc(v_val_1710_);
v___x_1730_ = l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_go(v_val_1710_, v_givenNameView_1697_, v_fullDeclName_1728_, v___x_1696_);
lean_dec(v_fullDeclName_1728_);
v___y_1706_ = v___x_1730_;
goto v___jp_1705_;
}
else
{
lean_object* v___x_1731_; lean_object* v_localDeclNameView_1732_; uint8_t v___x_1733_; 
lean_dec(v_fullDeclName_1728_);
v___x_1731_ = l_Lean_LocalDecl_userName(v_val_1710_);
v_localDeclNameView_1732_ = l_Lean_extractMacroScopes(v___x_1731_);
v___x_1733_ = l_Lean_MacroScopesView_isSuffixOf(v_localDeclNameView_1732_, v_givenNameView_1697_);
lean_dec_ref(v_localDeclNameView_1732_);
if (v___x_1733_ == 0)
{
lean_dec_ref(v_fullDeclView_1727_);
v_i_1699_ = v_n_1704_;
goto _start;
}
else
{
uint8_t v___x_1735_; 
v___x_1735_ = l_Lean_MacroScopesView_isSuffixOf(v_givenNameView_1697_, v_fullDeclView_1727_);
lean_dec_ref(v_fullDeclView_1727_);
if (v___x_1735_ == 0)
{
v_i_1699_ = v_n_1704_;
goto _start;
}
else
{
lean_dec(v_n_1704_);
lean_dec_ref(v_givenNameView_1697_);
lean_dec(v___x_1696_);
lean_inc_ref(v___x_1708_);
return v___x_1708_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_1741_; 
lean_dec(v___x_1714_);
lean_inc(v_val_1710_);
v___x_1741_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__26___redArg___lam__0(v_val_1710_, v_givenName_1694_);
v___y_1706_ = v___x_1741_;
goto v___jp_1705_;
}
}
}
else
{
v_i_1699_ = v_n_1704_;
goto _start;
}
v___jp_1705_:
{
if (!lean_is_scalar(v___y_1706_))
{
lean_dec(v_n_1704_);
lean_dec_ref(v_givenNameView_1697_);
lean_dec(v___x_1696_);
return v___y_1706_;
}
else
{
v_i_1699_ = v_n_1704_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__26___redArg___boxed(lean_object* v_givenName_1742_, lean_object* v_auxDeclToFullName_1743_, lean_object* v___x_1744_, lean_object* v_givenNameView_1745_, lean_object* v_as_1746_, lean_object* v_i_1747_){
_start:
{
lean_object* v_res_1748_; 
v_res_1748_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__26___redArg(v_givenName_1742_, v_auxDeclToFullName_1743_, v___x_1744_, v_givenNameView_1745_, v_as_1746_, v_i_1747_);
lean_dec_ref(v_as_1746_);
lean_dec(v_auxDeclToFullName_1743_);
lean_dec(v_givenName_1742_);
return v_res_1748_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__27_spec__32___redArg(lean_object* v_givenName_1749_, lean_object* v_auxDeclToFullName_1750_, lean_object* v___x_1751_, lean_object* v_givenNameView_1752_, lean_object* v_as_1753_, lean_object* v_i_1754_){
_start:
{
lean_object* v_zero_1755_; uint8_t v_isZero_1756_; 
v_zero_1755_ = lean_unsigned_to_nat(0u);
v_isZero_1756_ = lean_nat_dec_eq(v_i_1754_, v_zero_1755_);
if (v_isZero_1756_ == 1)
{
lean_object* v___x_1757_; 
lean_dec(v_i_1754_);
lean_dec_ref(v_givenNameView_1752_);
lean_dec(v___x_1751_);
v___x_1757_ = lean_box(0);
return v___x_1757_;
}
else
{
lean_object* v_one_1758_; lean_object* v_n_1759_; lean_object* v___x_1760_; lean_object* v___x_1761_; 
v_one_1758_ = lean_unsigned_to_nat(1u);
v_n_1759_ = lean_nat_sub(v_i_1754_, v_one_1758_);
lean_dec(v_i_1754_);
v___x_1760_ = lean_array_fget_borrowed(v_as_1753_, v_n_1759_);
lean_inc_ref(v_givenNameView_1752_);
lean_inc(v___x_1751_);
v___x_1761_ = l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__27(v_givenName_1749_, v_auxDeclToFullName_1750_, v___x_1751_, v_givenNameView_1752_, v___x_1760_);
if (!lean_is_scalar(v___x_1761_))
{
lean_dec(v_n_1759_);
lean_dec_ref(v_givenNameView_1752_);
lean_dec(v___x_1751_);
return v___x_1761_;
}
else
{
v_i_1754_ = v_n_1759_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__27(lean_object* v_givenName_1763_, lean_object* v_auxDeclToFullName_1764_, lean_object* v___x_1765_, lean_object* v_givenNameView_1766_, lean_object* v_x_1767_){
_start:
{
if (lean_ptr_tag(v_x_1767_) == 0)
{
lean_object* v_cs_1768_; lean_object* v___x_1769_; lean_object* v___x_1770_; 
v_cs_1768_ = lean_ctor_get(v_x_1767_, 0);
v___x_1769_ = lean_array_get_size(v_cs_1768_);
v___x_1770_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__27_spec__32___redArg(v_givenName_1763_, v_auxDeclToFullName_1764_, v___x_1765_, v_givenNameView_1766_, v_cs_1768_, v___x_1769_);
return v___x_1770_;
}
else
{
lean_object* v_vs_1771_; lean_object* v___x_1772_; lean_object* v___x_1773_; 
v_vs_1771_ = lean_ctor_get(v_x_1767_, 0);
v___x_1772_ = lean_array_get_size(v_vs_1771_);
v___x_1773_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__26___redArg(v_givenName_1763_, v_auxDeclToFullName_1764_, v___x_1765_, v_givenNameView_1766_, v_vs_1771_, v___x_1772_);
return v___x_1773_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__27___boxed(lean_object* v_givenName_1774_, lean_object* v_auxDeclToFullName_1775_, lean_object* v___x_1776_, lean_object* v_givenNameView_1777_, lean_object* v_x_1778_){
_start:
{
lean_object* v_res_1779_; 
v_res_1779_ = l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__27(v_givenName_1774_, v_auxDeclToFullName_1775_, v___x_1776_, v_givenNameView_1777_, v_x_1778_);
lean_dec_ref(v_x_1778_);
lean_dec(v_auxDeclToFullName_1775_);
lean_dec(v_givenName_1774_);
return v_res_1779_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__27_spec__32___redArg___boxed(lean_object* v_givenName_1780_, lean_object* v_auxDeclToFullName_1781_, lean_object* v___x_1782_, lean_object* v_givenNameView_1783_, lean_object* v_as_1784_, lean_object* v_i_1785_){
_start:
{
lean_object* v_res_1786_; 
v_res_1786_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__27_spec__32___redArg(v_givenName_1780_, v_auxDeclToFullName_1781_, v___x_1782_, v_givenNameView_1783_, v_as_1784_, v_i_1785_);
lean_dec_ref(v_as_1784_);
lean_dec(v_auxDeclToFullName_1781_);
lean_dec(v_givenName_1780_);
return v_res_1786_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23(lean_object* v_givenName_1787_, lean_object* v_auxDeclToFullName_1788_, lean_object* v___x_1789_, lean_object* v_givenNameView_1790_, lean_object* v_t_1791_){
_start:
{
lean_object* v_root_1792_; lean_object* v_tail_1793_; lean_object* v___x_1794_; lean_object* v___x_1795_; 
v_root_1792_ = lean_ctor_get(v_t_1791_, 0);
v_tail_1793_ = lean_ctor_get(v_t_1791_, 1);
v___x_1794_ = lean_array_get_size(v_tail_1793_);
lean_inc_ref(v_givenNameView_1790_);
lean_inc(v___x_1789_);
v___x_1795_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__26___redArg(v_givenName_1787_, v_auxDeclToFullName_1788_, v___x_1789_, v_givenNameView_1790_, v_tail_1793_, v___x_1794_);
if (!lean_is_scalar(v___x_1795_))
{
lean_dec_ref(v_givenNameView_1790_);
lean_dec(v___x_1789_);
return v___x_1795_;
}
else
{
lean_object* v___x_1796_; 
v___x_1796_ = l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__27(v_givenName_1787_, v_auxDeclToFullName_1788_, v___x_1789_, v_givenNameView_1790_, v_root_1792_);
return v___x_1796_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23___boxed(lean_object* v_givenName_1797_, lean_object* v_auxDeclToFullName_1798_, lean_object* v___x_1799_, lean_object* v_givenNameView_1800_, lean_object* v_t_1801_){
_start:
{
lean_object* v_res_1802_; 
v_res_1802_ = l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23(v_givenName_1797_, v_auxDeclToFullName_1798_, v___x_1799_, v_givenNameView_1800_, v_t_1801_);
lean_dec_ref(v_t_1801_);
lean_dec(v_auxDeclToFullName_1798_);
lean_dec(v_givenName_1797_);
return v_res_1802_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__29___redArg(lean_object* v_localDecl_x3f_1803_, lean_object* v_givenName_1804_, lean_object* v_as_1805_, lean_object* v_i_1806_){
_start:
{
lean_object* v_zero_1807_; uint8_t v_isZero_1808_; 
v_zero_1807_ = lean_unsigned_to_nat(0u);
v_isZero_1808_ = lean_nat_dec_eq(v_i_1806_, v_zero_1807_);
if (v_isZero_1808_ == 1)
{
lean_object* v___x_1809_; 
lean_dec(v_i_1806_);
v___x_1809_ = lean_box(0);
return v___x_1809_;
}
else
{
lean_object* v_one_1810_; lean_object* v_n_1811_; lean_object* v___x_1812_; 
v_one_1810_ = lean_unsigned_to_nat(1u);
v_n_1811_ = lean_nat_sub(v_i_1806_, v_one_1810_);
lean_dec(v_i_1806_);
v___x_1812_ = lean_array_fget_borrowed(v_as_1805_, v_n_1811_);
if (!lean_is_scalar(v___x_1812_))
{
lean_object* v_val_1814_; uint8_t v___x_1815_; 
v_val_1814_ = lean_ctor_get(v___x_1812_, 0);
v___x_1815_ = l_Lean_LocalDecl_isAuxDecl(v_val_1814_);
if (v___x_1815_ == 0)
{
if (!lean_is_scalar(v_localDecl_x3f_1803_))
{
lean_dec(v_n_1811_);
lean_inc_ref(v_localDecl_x3f_1803_);
return v_localDecl_x3f_1803_;
}
else
{
v_i_1806_ = v_n_1811_;
goto _start;
}
}
else
{
lean_object* v___x_1817_; uint8_t v___x_1818_; 
v___x_1817_ = l_Lean_LocalDecl_userName(v_val_1814_);
v___x_1818_ = lean_name_eq(v___x_1817_, v_givenName_1804_);
lean_dec(v___x_1817_);
if (v___x_1818_ == 0)
{
v_i_1806_ = v_n_1811_;
goto _start;
}
else
{
lean_dec(v_n_1811_);
lean_inc_ref(v___x_1812_);
return v___x_1812_;
}
}
}
else
{
v_i_1806_ = v_n_1811_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__29___redArg___boxed(lean_object* v_localDecl_x3f_1820_, lean_object* v_givenName_1821_, lean_object* v_as_1822_, lean_object* v_i_1823_){
_start:
{
lean_object* v_res_1824_; 
v_res_1824_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__29___redArg(v_localDecl_x3f_1820_, v_givenName_1821_, v_as_1822_, v_i_1823_);
lean_dec_ref(v_as_1822_);
lean_dec(v_givenName_1821_);
lean_dec(v_localDecl_x3f_1820_);
return v_res_1824_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__30_spec__36___redArg(lean_object* v_localDecl_x3f_1825_, lean_object* v_givenName_1826_, lean_object* v_as_1827_, lean_object* v_i_1828_){
_start:
{
lean_object* v_zero_1829_; uint8_t v_isZero_1830_; 
v_zero_1829_ = lean_unsigned_to_nat(0u);
v_isZero_1830_ = lean_nat_dec_eq(v_i_1828_, v_zero_1829_);
if (v_isZero_1830_ == 1)
{
lean_object* v___x_1831_; 
lean_dec(v_i_1828_);
v___x_1831_ = lean_box(0);
return v___x_1831_;
}
else
{
lean_object* v_one_1832_; lean_object* v_n_1833_; lean_object* v___x_1834_; lean_object* v___x_1835_; 
v_one_1832_ = lean_unsigned_to_nat(1u);
v_n_1833_ = lean_nat_sub(v_i_1828_, v_one_1832_);
lean_dec(v_i_1828_);
v___x_1834_ = lean_array_fget_borrowed(v_as_1827_, v_n_1833_);
v___x_1835_ = l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__30(v_localDecl_x3f_1825_, v_givenName_1826_, v___x_1834_);
if (!lean_is_scalar(v___x_1835_))
{
lean_dec(v_n_1833_);
return v___x_1835_;
}
else
{
v_i_1828_ = v_n_1833_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__30(lean_object* v_localDecl_x3f_1837_, lean_object* v_givenName_1838_, lean_object* v_x_1839_){
_start:
{
if (lean_ptr_tag(v_x_1839_) == 0)
{
lean_object* v_cs_1840_; lean_object* v___x_1841_; lean_object* v___x_1842_; 
v_cs_1840_ = lean_ctor_get(v_x_1839_, 0);
v___x_1841_ = lean_array_get_size(v_cs_1840_);
v___x_1842_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__30_spec__36___redArg(v_localDecl_x3f_1837_, v_givenName_1838_, v_cs_1840_, v___x_1841_);
return v___x_1842_;
}
else
{
lean_object* v_vs_1843_; lean_object* v___x_1844_; lean_object* v___x_1845_; 
v_vs_1843_ = lean_ctor_get(v_x_1839_, 0);
v___x_1844_ = lean_array_get_size(v_vs_1843_);
v___x_1845_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__29___redArg(v_localDecl_x3f_1837_, v_givenName_1838_, v_vs_1843_, v___x_1844_);
return v___x_1845_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__30___boxed(lean_object* v_localDecl_x3f_1846_, lean_object* v_givenName_1847_, lean_object* v_x_1848_){
_start:
{
lean_object* v_res_1849_; 
v_res_1849_ = l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__30(v_localDecl_x3f_1846_, v_givenName_1847_, v_x_1848_);
lean_dec_ref(v_x_1848_);
lean_dec(v_givenName_1847_);
lean_dec(v_localDecl_x3f_1846_);
return v_res_1849_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__30_spec__36___redArg___boxed(lean_object* v_localDecl_x3f_1850_, lean_object* v_givenName_1851_, lean_object* v_as_1852_, lean_object* v_i_1853_){
_start:
{
lean_object* v_res_1854_; 
v_res_1854_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__30_spec__36___redArg(v_localDecl_x3f_1850_, v_givenName_1851_, v_as_1852_, v_i_1853_);
lean_dec_ref(v_as_1852_);
lean_dec(v_givenName_1851_);
lean_dec(v_localDecl_x3f_1850_);
return v_res_1854_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24(lean_object* v_localDecl_x3f_1855_, lean_object* v_givenName_1856_, lean_object* v_t_1857_){
_start:
{
lean_object* v_root_1858_; lean_object* v_tail_1859_; lean_object* v___x_1860_; lean_object* v___x_1861_; 
v_root_1858_ = lean_ctor_get(v_t_1857_, 0);
v_tail_1859_ = lean_ctor_get(v_t_1857_, 1);
v___x_1860_ = lean_array_get_size(v_tail_1859_);
v___x_1861_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__29___redArg(v_localDecl_x3f_1855_, v_givenName_1856_, v_tail_1859_, v___x_1860_);
if (!lean_is_scalar(v___x_1861_))
{
return v___x_1861_;
}
else
{
lean_object* v___x_1862_; 
v___x_1862_ = l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__30(v_localDecl_x3f_1855_, v_givenName_1856_, v_root_1858_);
return v___x_1862_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24___boxed(lean_object* v_localDecl_x3f_1863_, lean_object* v_givenName_1864_, lean_object* v_t_1865_){
_start:
{
lean_object* v_res_1866_; 
v_res_1866_ = l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24(v_localDecl_x3f_1863_, v_givenName_1864_, v_t_1865_);
lean_dec_ref(v_t_1865_);
lean_dec(v_givenName_1864_);
lean_dec(v_localDecl_x3f_1863_);
return v_res_1866_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20___lam__0(lean_object* v_auxDeclToFullName_1867_, lean_object* v_currNamespace_1868_, lean_object* v_decls_1869_, lean_object* v_givenNameView_1870_){
_start:
{
lean_object* v_givenName_1871_; lean_object* v_localDecl_x3f_1872_; 
lean_inc_ref(v_givenNameView_1870_);
v_givenName_1871_ = l_Lean_MacroScopesView_review(v_givenNameView_1870_);
v_localDecl_x3f_1872_ = l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23(v_givenName_1871_, v_auxDeclToFullName_1867_, v_currNamespace_1868_, v_givenNameView_1870_, v_decls_1869_);
if (!lean_is_scalar(v_localDecl_x3f_1872_))
{
lean_dec(v_givenName_1871_);
return v_localDecl_x3f_1872_;
}
else
{
lean_object* v___x_1873_; 
v___x_1873_ = l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24(v_localDecl_x3f_1872_, v_givenName_1871_, v_decls_1869_);
lean_dec(v_givenName_1871_);
return v___x_1873_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20___lam__0___boxed(lean_object* v_auxDeclToFullName_1874_, lean_object* v_currNamespace_1875_, lean_object* v_decls_1876_, lean_object* v_givenNameView_1877_){
_start:
{
lean_object* v_res_1878_; 
v_res_1878_ = l_Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20___lam__0(v_auxDeclToFullName_1874_, v_currNamespace_1875_, v_decls_1876_, v_givenNameView_1877_);
lean_dec_ref(v_decls_1876_);
lean_dec(v_auxDeclToFullName_1874_);
return v_res_1878_;
}
}
LEAN_EXPORT uint8_t l_List_any___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__33(lean_object* v_snd_1879_, lean_object* v_x_1880_){
_start:
{
if (!lean_is_scalar(v_x_1880_))
{
lean_object* v_head_1882_; lean_object* v_tail_1883_; lean_object* v_snd_1884_; lean_object* v___x_1885_; lean_object* v___x_1886_; uint8_t v___x_1887_; 
v_head_1882_ = lean_ctor_get(v_x_1880_, 0);
v_tail_1883_ = lean_ctor_get(v_x_1880_, 1);
v_snd_1884_ = lean_ctor_get(v_head_1882_, 1);
v___x_1885_ = l_List_lengthTR___redArg(v_snd_1884_);
v___x_1886_ = l_List_lengthTR___redArg(v_snd_1879_);
v___x_1887_ = lean_nat_dec_lt(v___x_1885_, v___x_1886_);
lean_dec(v___x_1886_);
lean_dec(v___x_1885_);
if (v___x_1887_ == 0)
{
v_x_1880_ = v_tail_1883_;
goto _start;
}
else
{
return v___x_1887_;
}
}
else
{
uint8_t v___x_1881_; 
v___x_1881_ = 0;
return v___x_1881_;
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__33___boxed(lean_object* v_snd_1889_, lean_object* v_x_1890_){
_start:
{
uint8_t v_res_1891_; lean_object* v_r_1892_; 
v_res_1891_ = l_List_any___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__33(v_snd_1889_, v_x_1890_);
lean_dec(v_x_1890_);
lean_dec(v_snd_1889_);
v_r_1892_ = lean_box(v_res_1891_);
return v_r_1892_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__43_spec__47_spec__50(lean_object* v_ref_1893_, lean_object* v_msgData_1894_, uint8_t v_severity_1895_, uint8_t v_isSilent_1896_, lean_object* v___y_1897_, lean_object* v___y_1898_, lean_object* v___y_1899_, lean_object* v___y_1900_){
_start:
{
uint8_t v___y_1903_; lean_object* v___y_1904_; lean_object* v___y_1905_; lean_object* v___y_1906_; lean_object* v___y_1907_; lean_object* v___y_1908_; uint8_t v___y_1909_; lean_object* v_toCold_1910_; lean_object* v___y_1911_; lean_object* v___y_1940_; lean_object* v___y_1941_; uint8_t v___y_1942_; lean_object* v___y_1943_; lean_object* v___y_1944_; uint8_t v___y_1945_; uint8_t v___y_1946_; lean_object* v___y_1947_; lean_object* v___y_1961_; lean_object* v___y_1962_; uint8_t v___y_1963_; uint8_t v___y_1964_; lean_object* v___y_1965_; uint8_t v___y_1966_; lean_object* v___y_1967_; uint8_t v___y_1971_; uint8_t v___y_1972_; uint8_t v___x_1982_; uint8_t v___y_1984_; uint8_t v___x_1990_; 
v___x_1982_ = 2;
v___x_1990_ = l_Lean_instBEqMessageSeverity_beq(v_severity_1895_, v___x_1982_);
if (v___x_1990_ == 0)
{
v___y_1984_ = v___x_1990_;
goto v___jp_1983_;
}
else
{
uint8_t v___x_1991_; 
lean_inc_ref(v_msgData_1894_);
v___x_1991_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_1894_);
if (v___x_1991_ == 0)
{
v___y_1984_ = v___x_1991_;
goto v___jp_1983_;
}
else
{
lean_object* v___x_1992_; uint8_t v_tag_1993_; 
lean_dec_ref(v_msgData_1894_);
v___x_1992_ = lean_box(0);
v_tag_1993_ = 0;
struct lean_results_1 _res = {v___x_1992_, v_tag_1993_};
return _res;
}
}
v___jp_1902_:
{
lean_object* v_currNamespace_1912_; lean_object* v_openDecls_1913_; lean_object* v___x_1914_; lean_object* v___x_1915_; lean_object* v___x_1916_; lean_object* v___x_1917_; lean_object* v_env_1918_; lean_object* v_nextMacroScope_1919_; lean_object* v_ngen_1920_; lean_object* v_auxDeclNGen_1921_; lean_object* v_traceState_1922_; lean_object* v_cache_1923_; lean_object* v_recordedDeps_1924_; lean_object* v_messages_1925_; lean_object* v_infoState_1926_; lean_object* v_snapshotTasks_1927_; lean_object* v___x_1929_; uint8_t v_isShared_1930_; uint8_t v_isSharedCheck_1938_; 
v_currNamespace_1912_ = lean_ctor_get(v_toCold_1910_, 4);
v_openDecls_1913_ = lean_ctor_get(v_toCold_1910_, 5);
lean_inc(v_openDecls_1913_);
lean_inc(v_currNamespace_1912_);
v___x_1914_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1914_, 0, v_currNamespace_1912_);
lean_ctor_set(v___x_1914_, 1, v_openDecls_1913_);
v___x_1915_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1915_, 0, v___x_1914_);
lean_ctor_set(v___x_1915_, 1, v___y_1907_);
lean_inc_ref(v___y_1908_);
lean_inc_ref(v___y_1906_);
v___x_1916_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_1916_, 0, v___y_1906_);
lean_ctor_set(v___x_1916_, 1, v___y_1904_);
lean_ctor_set(v___x_1916_, 2, v___y_1905_);
lean_ctor_set(v___x_1916_, 3, v___y_1908_);
lean_ctor_set(v___x_1916_, 4, v___x_1915_);
lean_ctor_set_uint8(v___x_1916_, sizeof(void*)*5, v___y_1909_);
lean_ctor_set_uint8(v___x_1916_, sizeof(void*)*5 + 1, v___y_1903_);
lean_ctor_set_uint8(v___x_1916_, sizeof(void*)*5 + 2, v_isSilent_1896_);
v___x_1917_ = lean_st_ref_take(v___y_1911_);
v_env_1918_ = lean_ctor_get(v___x_1917_, 0);
v_nextMacroScope_1919_ = lean_ctor_get(v___x_1917_, 1);
v_ngen_1920_ = lean_ctor_get(v___x_1917_, 2);
v_auxDeclNGen_1921_ = lean_ctor_get(v___x_1917_, 3);
v_traceState_1922_ = lean_ctor_get(v___x_1917_, 4);
v_cache_1923_ = lean_ctor_get(v___x_1917_, 5);
v_recordedDeps_1924_ = lean_ctor_get(v___x_1917_, 6);
v_messages_1925_ = lean_ctor_get(v___x_1917_, 7);
v_infoState_1926_ = lean_ctor_get(v___x_1917_, 8);
v_snapshotTasks_1927_ = lean_ctor_get(v___x_1917_, 9);
v_isSharedCheck_1938_ = !lean_is_exclusive(v___x_1917_);
if (v_isSharedCheck_1938_ == 0)
{
v___x_1929_ = v___x_1917_;
v_isShared_1930_ = v_isSharedCheck_1938_;
goto v_resetjp_1928_;
}
else
{
lean_inc(v_snapshotTasks_1927_);
lean_inc(v_infoState_1926_);
lean_inc(v_messages_1925_);
lean_inc(v_recordedDeps_1924_);
lean_inc(v_cache_1923_);
lean_inc(v_traceState_1922_);
lean_inc(v_auxDeclNGen_1921_);
lean_inc(v_ngen_1920_);
lean_inc(v_nextMacroScope_1919_);
lean_inc(v_env_1918_);
lean_dec(v___x_1917_);
v___x_1929_ = lean_box(0);
v_isShared_1930_ = v_isSharedCheck_1938_;
goto v_resetjp_1928_;
}
v_resetjp_1928_:
{
lean_object* v___x_1931_; lean_object* v___x_1932_; lean_object* v___x_1934_; 
v___x_1931_ = lean_box(0);
v___x_1932_ = l_Lean_MessageLog_add(v___x_1916_, v_messages_1925_);
if (v_isShared_1930_ == 0)
{
lean_ctor_set(v___x_1929_, 7, v___x_1932_);
v___x_1934_ = v___x_1929_;
goto v_reusejp_1933_;
}
else
{
lean_object* v_reuseFailAlloc_1937_; 
v_reuseFailAlloc_1937_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1937_, 0, v_env_1918_);
lean_ctor_set(v_reuseFailAlloc_1937_, 1, v_nextMacroScope_1919_);
lean_ctor_set(v_reuseFailAlloc_1937_, 2, v_ngen_1920_);
lean_ctor_set(v_reuseFailAlloc_1937_, 3, v_auxDeclNGen_1921_);
lean_ctor_set(v_reuseFailAlloc_1937_, 4, v_traceState_1922_);
lean_ctor_set(v_reuseFailAlloc_1937_, 5, v_cache_1923_);
lean_ctor_set(v_reuseFailAlloc_1937_, 6, v_recordedDeps_1924_);
lean_ctor_set(v_reuseFailAlloc_1937_, 7, v___x_1932_);
lean_ctor_set(v_reuseFailAlloc_1937_, 8, v_infoState_1926_);
lean_ctor_set(v_reuseFailAlloc_1937_, 9, v_snapshotTasks_1927_);
v___x_1934_ = v_reuseFailAlloc_1937_;
goto v_reusejp_1933_;
}
v_reusejp_1933_:
{
lean_object* v___x_1935_; uint8_t v_tag_1936_; 
v___x_1935_ = lean_st_ref_put(v___y_1911_, v___x_1934_);
v_tag_1936_ = 0;
struct lean_results_1 _res = {v___x_1931_, v_tag_1936_};
return _res;
}
}
}
v___jp_1939_:
{
lean_object* v_fileName_1948_; lean_object* v_fileMap_1949_; lean_object* v___x_1950_; lean_object* v___y_1951_; uint8_t v___y_1952_; lean_object* v___x_1953_; lean_object* v___x_1954_; lean_object* v___x_1955_; lean_object* v___x_1956_; 
v_fileName_1948_ = lean_ctor_get(v___y_1943_, 0);
v_fileMap_1949_ = lean_ctor_get(v___y_1943_, 1);
v___x_1950_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_1894_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49_spec__51_spec__53(v___x_1950_, v___y_1897_, v___y_1898_, v___y_1899_, v___y_1900_);
v___y_1951_ = _res.v0;
v___y_1952_ = _res.v1;
}
lean_inc_ref_n(v_fileMap_1949_, 2);
v___x_1953_ = l_Lean_FileMap_toPosition(v_fileMap_1949_, v___y_1944_);
lean_dec(v___y_1944_);
v___x_1954_ = l_Lean_FileMap_toPosition(v_fileMap_1949_, v___y_1947_);
lean_dec(v___y_1947_);
v___x_1955_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1955_, 0, v___x_1954_);
v___x_1956_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___closed__0));
if (v___y_1945_ == 0)
{
lean_dec_ref(v___y_1941_);
v___y_1903_ = v___y_1942_;
v___y_1904_ = v___x_1953_;
v___y_1905_ = v___x_1955_;
v___y_1906_ = v_fileName_1948_;
v___y_1907_ = v___y_1951_;
v___y_1908_ = v___x_1956_;
v___y_1909_ = v___y_1946_;
v_toCold_1910_ = v___y_1940_;
v___y_1911_ = v___y_1900_;
goto v___jp_1902_;
}
else
{
uint8_t v___x_1957_; 
lean_inc(v___y_1951_);
v___x_1957_ = l_Lean_MessageData_hasTag(v___y_1941_, v___y_1951_);
if (v___x_1957_ == 0)
{
lean_object* v___x_1958_; uint8_t v_tag_1959_; 
lean_dec_ref_known(v___x_1955_, 1);
lean_dec_ref(v___x_1953_);
lean_dec(v___y_1951_);
v___x_1958_ = lean_box(0);
v_tag_1959_ = 0;
struct lean_results_1 _res = {v___x_1958_, v_tag_1959_};
return _res;
}
else
{
v___y_1903_ = v___y_1942_;
v___y_1904_ = v___x_1953_;
v___y_1905_ = v___x_1955_;
v___y_1906_ = v_fileName_1948_;
v___y_1907_ = v___y_1951_;
v___y_1908_ = v___x_1956_;
v___y_1909_ = v___y_1946_;
v_toCold_1910_ = v___y_1940_;
v___y_1911_ = v___y_1900_;
goto v___jp_1902_;
}
}
}
v___jp_1960_:
{
lean_object* v___x_1968_; 
v___x_1968_ = l_Lean_Syntax_getTailPos_x3f(v___y_1965_, v___y_1966_);
lean_dec(v___y_1965_);
if (!lean_is_scalar(v___x_1968_))
{
lean_object* v_val_1969_; 
v_val_1969_ = lean_ctor_get(v___x_1968_, 0);
lean_inc(v_val_1969_);
lean_dec_ref_known(v___x_1968_, 1);
v___y_1940_ = v___y_1961_;
v___y_1941_ = v___y_1962_;
v___y_1942_ = v___y_1964_;
v___y_1943_ = v___y_1961_;
v___y_1944_ = v___y_1967_;
v___y_1945_ = v___y_1963_;
v___y_1946_ = v___y_1966_;
v___y_1947_ = v_val_1969_;
goto v___jp_1939_;
}
else
{
lean_inc(v___y_1967_);
v___y_1940_ = v___y_1961_;
v___y_1941_ = v___y_1962_;
v___y_1942_ = v___y_1964_;
v___y_1943_ = v___y_1961_;
v___y_1944_ = v___y_1967_;
v___y_1945_ = v___y_1963_;
v___y_1946_ = v___y_1966_;
v___y_1947_ = v___y_1967_;
goto v___jp_1939_;
}
}
v___jp_1970_:
{
lean_object* v_toCold_1973_; lean_object* v_ref_1974_; uint8_t v_suppressElabErrors_1975_; lean_object* v___x_1976_; lean_object* v___f_1977_; lean_object* v_ref_1978_; lean_object* v___x_1979_; 
v_toCold_1973_ = lean_ctor_get(v___y_1899_, 0);
v_ref_1974_ = lean_ctor_get(v___y_1899_, 2);
v_suppressElabErrors_1975_ = lean_ctor_get_uint8(v___y_1899_, sizeof(void*)*3 + 2);
v___x_1976_ = lean_box(v_suppressElabErrors_1975_);
v___f_1977_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1977_, 0, v___x_1976_);
v_ref_1978_ = l_Lean_replaceRef(v_ref_1893_, v_ref_1974_);
v___x_1979_ = l_Lean_Syntax_getPos_x3f(v_ref_1978_, v___y_1971_);
if (!lean_is_scalar(v___x_1979_))
{
lean_object* v_val_1981_; 
v_val_1981_ = lean_ctor_get(v___x_1979_, 0);
lean_inc(v_val_1981_);
lean_dec_ref_known(v___x_1979_, 1);
v___y_1961_ = v_toCold_1973_;
v___y_1962_ = v___f_1977_;
v___y_1963_ = v_suppressElabErrors_1975_;
v___y_1964_ = v___y_1972_;
v___y_1965_ = v_ref_1978_;
v___y_1966_ = v___y_1971_;
v___y_1967_ = v_val_1981_;
goto v___jp_1960_;
}
else
{
lean_object* v___x_1980_; 
v___x_1980_ = lean_unsigned_to_nat(0u);
v___y_1961_ = v_toCold_1973_;
v___y_1962_ = v___f_1977_;
v___y_1963_ = v_suppressElabErrors_1975_;
v___y_1964_ = v___y_1972_;
v___y_1965_ = v_ref_1978_;
v___y_1966_ = v___y_1971_;
v___y_1967_ = v___x_1980_;
goto v___jp_1960_;
}
}
v___jp_1983_:
{
uint8_t v___x_1985_; uint8_t v___x_1986_; 
v___x_1985_ = 1;
v___x_1986_ = l_Lean_instBEqMessageSeverity_beq(v_severity_1895_, v___x_1985_);
if (v___x_1986_ == 0)
{
v___y_1971_ = v___y_1984_;
v___y_1972_ = v_severity_1895_;
goto v___jp_1970_;
}
else
{
lean_object* v___x_1987_; lean_object* v___x_1988_; uint8_t v___x_1989_; 
v___x_1987_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1899_);
v___x_1988_ = l_Lean_warningAsError;
v___x_1989_ = l_Lean_Option_get___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6(v___x_1987_, v___x_1988_);
lean_dec_ref(v___x_1987_);
if (v___x_1989_ == 0)
{
v___y_1971_ = v___y_1984_;
v___y_1972_ = v_severity_1895_;
goto v___jp_1970_;
}
else
{
v___y_1971_ = v___y_1984_;
v___y_1972_ = v___x_1982_;
goto v___jp_1970_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__43_spec__47_spec__50___boxed(lean_object* v_ref_1994_, lean_object* v_msgData_1995_, lean_object* v_severity_1996_, lean_object* v_isSilent_1997_, lean_object* v___y_1998_, lean_object* v___y_1999_, lean_object* v___y_2000_, lean_object* v___y_2001_, lean_object* v___y_2002_){
_start:
{
uint8_t v_severity_boxed_2003_; uint8_t v_isSilent_boxed_2004_; lean_object* v_res_2005_; 
v_severity_boxed_2003_ = lean_unbox(v_severity_1996_);
v_isSilent_boxed_2004_ = lean_unbox(v_isSilent_1997_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__43_spec__47_spec__50(v_ref_1994_, v_msgData_1995_, v_severity_boxed_2003_, v_isSilent_boxed_2004_, v___y_1998_, v___y_1999_, v___y_2000_, v___y_2001_);
v_res_2005_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2005_, 0, _res.v0);
}
lean_dec(v___y_2001_);
lean_dec_ref(v___y_2000_);
lean_dec(v___y_1999_);
lean_dec_ref(v___y_1998_);
lean_dec(v_ref_1994_);
return v_res_2005_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__43_spec__47(lean_object* v_msgData_2006_, uint8_t v_severity_2007_, uint8_t v_isSilent_2008_, lean_object* v___y_2009_, lean_object* v___y_2010_, lean_object* v___y_2011_, lean_object* v___y_2012_){
_start:
{
lean_object* v_ref_2014_; 
v_ref_2014_ = lean_ctor_get(v___y_2011_, 2);
return l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__43_spec__47_spec__50(v_ref_2014_, v_msgData_2006_, v_severity_2007_, v_isSilent_2008_, v___y_2009_, v___y_2010_, v___y_2011_, v___y_2012_);
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__43_spec__47___boxed(lean_object* v_msgData_2017_, lean_object* v_severity_2018_, lean_object* v_isSilent_2019_, lean_object* v___y_2020_, lean_object* v___y_2021_, lean_object* v___y_2022_, lean_object* v___y_2023_, lean_object* v___y_2024_){
_start:
{
uint8_t v_severity_boxed_2025_; uint8_t v_isSilent_boxed_2026_; lean_object* v_res_2027_; 
v_severity_boxed_2025_ = lean_unbox(v_severity_2018_);
v_isSilent_boxed_2026_ = lean_unbox(v_isSilent_2019_);
{
struct lean_results_1 _res = l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__43_spec__47(v_msgData_2017_, v_severity_boxed_2025_, v_isSilent_boxed_2026_, v___y_2020_, v___y_2021_, v___y_2022_, v___y_2023_);
v_res_2027_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2027_, 0, _res.v0);
}
lean_dec(v___y_2023_);
lean_dec_ref(v___y_2022_);
lean_dec(v___y_2021_);
lean_dec_ref(v___y_2020_);
return v_res_2027_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__43(lean_object* v_msgData_2028_, lean_object* v___y_2029_, lean_object* v___y_2030_, lean_object* v___y_2031_, lean_object* v___y_2032_){
_start:
{
uint8_t v___x_2034_; uint8_t v___x_2035_; 
v___x_2034_ = 1;
v___x_2035_ = 0;
return l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__43_spec__47(v_msgData_2028_, v___x_2034_, v___x_2035_, v___y_2029_, v___y_2030_, v___y_2031_, v___y_2032_);
}
}
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__43___boxed(lean_object* v_msgData_2038_, lean_object* v___y_2039_, lean_object* v___y_2040_, lean_object* v___y_2041_, lean_object* v___y_2042_, lean_object* v___y_2043_){
_start:
{
lean_object* v_res_2044_; 
{
struct lean_results_1 _res = l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__43(v_msgData_2038_, v___y_2039_, v___y_2040_, v___y_2041_, v___y_2042_);
v_res_2044_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2044_, 0, _res.v0);
}
lean_dec(v___y_2042_);
lean_dec_ref(v___y_2041_);
lean_dec(v___y_2040_);
lean_dec_ref(v___y_2039_);
return v_res_2044_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__42___redArg(lean_object* v_opt_2045_, lean_object* v___y_2046_){
_start:
{
lean_object* v___x_2048_; uint8_t v___x_2049_; uint8_t v_tag_2050_; lean_object* v___x_2051_; 
v___x_2048_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_2046_);
v___x_2049_ = l_Lean_Option_get___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6(v___x_2048_, v_opt_2045_);
lean_dec_ref(v___x_2048_);
v_tag_2050_ = 0;
v___x_2051_ = lean_box(v___x_2049_);
struct lean_results_1 _res = {v___x_2051_, v_tag_2050_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__42___redArg___boxed(lean_object* v_opt_2052_, lean_object* v___y_2053_, lean_object* v___y_2054_){
_start:
{
lean_object* v_res_2055_; 
{
struct lean_results_1 _res = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__42___redArg(v_opt_2052_, v___y_2053_);
v_res_2055_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2055_, 0, _res.v0);
}
lean_dec_ref(v___y_2053_);
lean_dec_ref(v_opt_2052_);
return v_res_2055_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39(lean_object* v_id_2056_, lean_object* v___y_2057_, lean_object* v___y_2058_, lean_object* v___y_2059_, lean_object* v___y_2060_){
_start:
{
lean_object* v___x_2062_; lean_object* v_env_2063_; lean_object* v___x_2064_; lean_object* v___y_2065_; uint8_t v___y_2066_; uint8_t v_isExporting_2070_; 
v___x_2062_ = lean_st_ref_get(v___y_2060_);
v_env_2063_ = lean_ctor_get(v___x_2062_, 0);
lean_inc_ref(v_env_2063_);
lean_dec(v___x_2062_);
v___x_2064_ = l_Lean_ResolveName_backward_privateInPublic_warn;
{
struct lean_results_1 _res = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__42___redArg(v___x_2064_, v___y_2059_);
v___y_2065_ = _res.v0;
v___y_2066_ = _res.v1;
}
v_isExporting_2070_ = lean_ctor_get_uint8(v_env_2063_, sizeof(void*)*13);
lean_dec_ref(v_env_2063_);
if (v_isExporting_2070_ == 0)
{
lean_dec(v___y_2065_);
lean_dec(v_id_2056_);
goto v___jp_2067_;
}
else
{
uint8_t v___x_2071_; 
v___x_2071_ = l_Lean_isPrivateName(v_id_2056_);
if (v___x_2071_ == 0)
{
lean_dec(v___y_2065_);
lean_dec(v_id_2056_);
goto v___jp_2067_;
}
else
{
uint8_t v___x_2072_; 
v___x_2072_ = lean_unbox(v___y_2065_);
lean_dec(v___y_2065_);
if (v___x_2072_ == 0)
{
lean_dec(v_id_2056_);
goto v___jp_2067_;
}
else
{
lean_object* v___x_2073_; uint8_t v___x_2074_; lean_object* v___x_2075_; lean_object* v___x_2076_; lean_object* v___x_2077_; lean_object* v___x_2078_; 
v___x_2073_ = lean_obj_once(&l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__1, &l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__1_once, _init_l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__1);
v___x_2074_ = 0;
v___x_2075_ = l_Lean_MessageData_ofConstName(v_id_2056_, v___x_2074_);
v___x_2076_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2076_, 0, v___x_2073_);
lean_ctor_set(v___x_2076_, 1, v___x_2075_);
v___x_2077_ = lean_obj_once(&l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__3, &l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__3_once, _init_l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__3);
v___x_2078_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2078_, 0, v___x_2076_);
lean_ctor_set(v___x_2078_, 1, v___x_2077_);
return l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__43(v___x_2078_, v___y_2057_, v___y_2058_, v___y_2059_, v___y_2060_);
}
}
}
v___jp_2067_:
{
lean_object* v___x_2068_; uint8_t v_tag_2069_; 
v___x_2068_ = lean_box(0);
v_tag_2069_ = 0;
struct lean_results_1 _res = {v___x_2068_, v_tag_2069_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39___boxed(lean_object* v_id_2081_, lean_object* v___y_2082_, lean_object* v___y_2083_, lean_object* v___y_2084_, lean_object* v___y_2085_, lean_object* v___y_2086_){
_start:
{
lean_object* v_res_2087_; 
{
struct lean_results_1 _res = l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39(v_id_2081_, v___y_2082_, v___y_2083_, v___y_2084_, v___y_2085_);
v_res_2087_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2087_, 0, _res.v0);
}
lean_dec(v___y_2085_);
lean_dec_ref(v___y_2084_);
lean_dec(v___y_2083_);
lean_dec_ref(v___y_2082_);
return v_res_2087_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32(lean_object* v_id_2088_, uint8_t v_enableLog_2089_, lean_object* v___y_2090_, lean_object* v___y_2091_, lean_object* v___y_2092_, lean_object* v___y_2093_){
_start:
{
lean_object* v___x_2095_; lean_object* v_toCold_2096_; lean_object* v_env_2097_; lean_object* v_currNamespace_2098_; lean_object* v_openDecls_2099_; lean_object* v___x_2100_; lean_object* v_res_2101_; lean_object* v___x_2102_; 
v___x_2095_ = lean_st_ref_get(v___y_2093_);
v_toCold_2096_ = lean_ctor_get(v___y_2092_, 0);
v_env_2097_ = lean_ctor_get(v___x_2095_, 0);
lean_inc_ref(v_env_2097_);
lean_dec(v___x_2095_);
v_currNamespace_2098_ = lean_ctor_get(v_toCold_2096_, 4);
v_openDecls_2099_ = lean_ctor_get(v_toCold_2096_, 5);
v___x_2100_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_2092_);
lean_inc(v_openDecls_2099_);
lean_inc(v_currNamespace_2098_);
v_res_2101_ = l_Lean_ResolveName_resolveGlobalName(v_env_2097_, v___x_2100_, v_currNamespace_2098_, v_openDecls_2099_, v_id_2088_);
lean_dec_ref(v___x_2100_);
lean_dec_ref(v_env_2097_);
v___x_2102_ = lean_st_ref_get(v___y_2093_);
if (v_enableLog_2089_ == 0)
{
uint8_t v_tag_2103_; 
lean_dec(v___x_2102_);
v_tag_2103_ = 0;
struct lean_results_1 _res = {v_res_2101_, v_tag_2103_};
return _res;
}
else
{
lean_object* v_env_2104_; uint8_t v_isExporting_2105_; 
v_env_2104_ = lean_ctor_get(v___x_2102_, 0);
lean_inc_ref(v_env_2104_);
lean_dec(v___x_2102_);
v_isExporting_2105_ = lean_ctor_get_uint8(v_env_2104_, sizeof(void*)*13);
lean_dec_ref(v_env_2104_);
if (v_isExporting_2105_ == 0)
{
uint8_t v_tag_2106_; 
v_tag_2106_ = 0;
struct lean_results_1 _res = {v_res_2101_, v_tag_2106_};
return _res;
}
else
{
lean_object* v___x_2107_; 
v___x_2107_ = l_List_find_x3f___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__40(v_res_2101_);
if (lean_obj_tag(v___x_2107_) == 1)
{
lean_object* v_val_2108_; lean_object* v_fst_2109_; lean_object* v___y_2110_; uint8_t v___y_2111_; 
v_val_2108_ = lean_ctor_get(v___x_2107_, 0);
lean_inc(v_val_2108_);
lean_dec_ref_known(v___x_2107_, 1);
v_fst_2109_ = lean_ctor_get(v_val_2108_, 0);
lean_inc(v_fst_2109_);
lean_dec(v_val_2108_);
{
struct lean_results_1 _res = l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39(v_fst_2109_, v___y_2090_, v___y_2091_, v___y_2092_, v___y_2093_);
v___y_2110_ = _res.v0;
v___y_2111_ = _res.v1;
}
if (v___y_2111_ == 0)
{
uint8_t v_tag_2112_; 
lean_dec(v___y_2110_);
v_tag_2112_ = 0;
struct lean_results_1 _res = {v_res_2101_, v_tag_2112_};
return _res;
}
else
{
uint8_t v_tag_2113_; 
lean_dec(v_res_2101_);
v_tag_2113_ = 1;
struct lean_results_1 _res = {v___y_2110_, v_tag_2113_};
return _res;
}
}
else
{
uint8_t v_tag_2114_; 
lean_dec(v___x_2107_);
v_tag_2114_ = 0;
struct lean_results_1 _res = {v_res_2101_, v_tag_2114_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32___boxed(lean_object* v_id_2115_, lean_object* v_enableLog_2116_, lean_object* v___y_2117_, lean_object* v___y_2118_, lean_object* v___y_2119_, lean_object* v___y_2120_, lean_object* v___y_2121_){
_start:
{
uint8_t v_enableLog_boxed_2122_; lean_object* v_res_2123_; 
v_enableLog_boxed_2122_ = lean_unbox(v_enableLog_2116_);
{
struct lean_results_1 _res = l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32(v_id_2115_, v_enableLog_boxed_2122_, v___y_2117_, v___y_2118_, v___y_2119_, v___y_2120_);
v_res_2123_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2123_, 0, _res.v0);
}
lean_dec(v___y_2120_);
lean_dec_ref(v___y_2119_);
lean_dec(v___y_2118_);
lean_dec_ref(v___y_2117_);
return v_res_2123_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25(lean_object* v_view_2124_, lean_object* v_findLocalDecl_x3f_2125_, lean_object* v_n_2126_, lean_object* v_projs_2127_, lean_object* v_auxDecl_x3f_2128_, lean_object* v___y_2129_, lean_object* v___y_2130_, lean_object* v___y_2131_, lean_object* v___y_2132_){
_start:
{
lean_object* v___y_2135_; lean_object* v___y_2136_; lean_object* v_auxDecl_x3f_2142_; lean_object* v_imported_2161_; lean_object* v_ctx_2162_; lean_object* v_scopes_2163_; lean_object* v___x_2164_; lean_object* v___x_2165_; 
v_imported_2161_ = lean_ctor_get(v_view_2124_, 1);
v_ctx_2162_ = lean_ctor_get(v_view_2124_, 2);
v_scopes_2163_ = lean_ctor_get(v_view_2124_, 3);
lean_inc(v_scopes_2163_);
lean_inc(v_ctx_2162_);
lean_inc(v_imported_2161_);
lean_inc(v_n_2126_);
v___x_2164_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2164_, 0, v_n_2126_);
lean_ctor_set(v___x_2164_, 1, v_imported_2161_);
lean_ctor_set(v___x_2164_, 2, v_ctx_2162_);
lean_ctor_set(v___x_2164_, 3, v_scopes_2163_);
lean_inc_ref(v_findLocalDecl_x3f_2125_);
v___x_2165_ = lean_apply_1(v_findLocalDecl_x3f_2125_, v___x_2164_);
if (lean_obj_tag(v___x_2165_) == 1)
{
lean_object* v_val_2166_; lean_object* v___x_2168_; uint8_t v_isShared_2169_; uint8_t v_isSharedCheck_2181_; 
v_val_2166_ = lean_ctor_get(v___x_2165_, 0);
v_isSharedCheck_2181_ = !lean_is_exclusive(v___x_2165_);
if (v_isSharedCheck_2181_ == 0)
{
v___x_2168_ = v___x_2165_;
v_isShared_2169_ = v_isSharedCheck_2181_;
goto v_resetjp_2167_;
}
else
{
lean_inc(v_val_2166_);
lean_dec(v___x_2165_);
v___x_2168_ = lean_box(0);
v_isShared_2169_ = v_isSharedCheck_2181_;
goto v_resetjp_2167_;
}
v_resetjp_2167_:
{
uint8_t v___x_2170_; 
v___x_2170_ = l_Lean_LocalDecl_isAuxDecl(v_val_2166_);
if (v___x_2170_ == 0)
{
lean_object* v___x_2171_; lean_object* v___x_2172_; lean_object* v___x_2174_; 
lean_dec(v_auxDecl_x3f_2128_);
lean_dec(v_n_2126_);
lean_dec_ref(v_findLocalDecl_x3f_2125_);
lean_dec_ref(v_view_2124_);
v___x_2171_ = l_Lean_LocalDecl_toExpr(v_val_2166_);
v___x_2172_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2172_, 0, v___x_2171_);
lean_ctor_set(v___x_2172_, 1, v_projs_2127_);
if (v_isShared_2169_ == 0)
{
lean_ctor_set(v___x_2168_, 0, v___x_2172_);
v___x_2174_ = v___x_2168_;
goto v_reusejp_2173_;
}
else
{
lean_object* v_reuseFailAlloc_2176_; 
v_reuseFailAlloc_2176_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2176_, 0, v___x_2172_);
v___x_2174_ = v_reuseFailAlloc_2176_;
goto v_reusejp_2173_;
}
v_reusejp_2173_:
{
uint8_t v_tag_2175_; 
v_tag_2175_ = 0;
struct lean_results_1 _res = {v___x_2174_, v_tag_2175_};
return _res;
}
}
else
{
if (!lean_is_scalar(v_auxDecl_x3f_2128_))
{
lean_del_object(v___x_2168_);
lean_dec(v_val_2166_);
v_auxDecl_x3f_2142_ = v_auxDecl_x3f_2128_;
goto v___jp_2141_;
}
else
{
lean_object* v___x_2177_; lean_object* v___x_2179_; 
lean_inc(v_projs_2127_);
v___x_2177_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2177_, 0, v_val_2166_);
lean_ctor_set(v___x_2177_, 1, v_projs_2127_);
if (v_isShared_2169_ == 0)
{
lean_ctor_set(v___x_2168_, 0, v___x_2177_);
v___x_2179_ = v___x_2168_;
goto v_reusejp_2178_;
}
else
{
lean_object* v_reuseFailAlloc_2180_; 
v_reuseFailAlloc_2180_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2180_, 0, v___x_2177_);
v___x_2179_ = v_reuseFailAlloc_2180_;
goto v_reusejp_2178_;
}
v_reusejp_2178_:
{
v_auxDecl_x3f_2142_ = v___x_2179_;
goto v___jp_2141_;
}
}
}
}
}
else
{
lean_dec(v___x_2165_);
v_auxDecl_x3f_2142_ = v_auxDecl_x3f_2128_;
goto v___jp_2141_;
}
v___jp_2134_:
{
lean_object* v___x_2137_; lean_object* v___x_2138_; lean_object* v___x_2139_; uint8_t v_tag_2140_; 
v___x_2137_ = l_Lean_LocalDecl_toExpr(v___y_2136_);
v___x_2138_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2138_, 0, v___x_2137_);
lean_ctor_set(v___x_2138_, 1, v___y_2135_);
v___x_2139_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2139_, 0, v___x_2138_);
v_tag_2140_ = 0;
struct lean_results_1 _res = {v___x_2139_, v_tag_2140_};
return _res;
}
v___jp_2141_:
{
if (lean_obj_tag(v_n_2126_) == 1)
{
lean_object* v_pre_2143_; lean_object* v_str_2144_; lean_object* v___x_2145_; 
v_pre_2143_ = lean_ctor_get(v_n_2126_, 0);
lean_inc(v_pre_2143_);
v_str_2144_ = lean_ctor_get(v_n_2126_, 1);
lean_inc_ref(v_str_2144_);
lean_dec_ref_known(v_n_2126_, 2);
v___x_2145_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2145_, 0, v_str_2144_);
lean_ctor_set(v___x_2145_, 1, v_projs_2127_);
v_n_2126_ = v_pre_2143_;
v_projs_2127_ = v___x_2145_;
v_auxDecl_x3f_2128_ = v_auxDecl_x3f_2142_;
goto _start;
}
else
{
lean_dec(v_projs_2127_);
lean_dec(v_n_2126_);
lean_dec_ref(v_findLocalDecl_x3f_2125_);
if (lean_obj_tag(v_auxDecl_x3f_2142_) == 1)
{
lean_object* v_val_2148_; lean_object* v_fst_2149_; lean_object* v_snd_2150_; uint8_t v___x_2151_; 
v_val_2148_ = lean_ctor_get(v_auxDecl_x3f_2142_, 0);
lean_inc(v_val_2148_);
lean_dec_ref_known(v_auxDecl_x3f_2142_, 1);
v_fst_2149_ = lean_ctor_get(v_val_2148_, 0);
lean_inc(v_fst_2149_);
v_snd_2150_ = lean_ctor_get(v_val_2148_, 1);
lean_inc(v_snd_2150_);
lean_dec(v_val_2148_);
v___x_2151_ = l_List_isEmpty___redArg(v_snd_2150_);
if (v___x_2151_ == 0)
{
lean_object* v___x_2152_; lean_object* v___y_2153_; uint8_t v___y_2154_; 
v___x_2152_ = l_Lean_MacroScopesView_review(v_view_2124_);
{
struct lean_results_1 _res = l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32(v___x_2152_, v___x_2151_, v___y_2129_, v___y_2130_, v___y_2131_, v___y_2132_);
v___y_2153_ = _res.v0;
v___y_2154_ = _res.v1;
}
if (v___y_2154_ == 0)
{
uint8_t v___x_2155_; 
v___x_2155_ = l_List_any___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__33(v_snd_2150_, v___y_2153_);
lean_dec(v___y_2153_);
if (v___x_2155_ == 0)
{
v___y_2135_ = v_snd_2150_;
v___y_2136_ = v_fst_2149_;
goto v___jp_2134_;
}
else
{
lean_object* v___x_2156_; uint8_t v_tag_2157_; 
lean_dec(v_snd_2150_);
lean_dec(v_fst_2149_);
v___x_2156_ = lean_box(0);
v_tag_2157_ = 0;
struct lean_results_1 _res = {v___x_2156_, v_tag_2157_};
return _res;
}
}
else
{
uint8_t v_tag_2158_; 
lean_dec(v_snd_2150_);
lean_dec(v_fst_2149_);
v_tag_2158_ = 1;
struct lean_results_1 _res = {v___y_2153_, v_tag_2158_};
return _res;
}
}
else
{
lean_dec_ref(v_view_2124_);
v___y_2135_ = v_snd_2150_;
v___y_2136_ = v_fst_2149_;
goto v___jp_2134_;
}
}
else
{
lean_object* v___x_2159_; uint8_t v_tag_2160_; 
lean_dec(v_auxDecl_x3f_2142_);
lean_dec_ref(v_view_2124_);
v___x_2159_ = lean_box(0);
v_tag_2160_ = 0;
struct lean_results_1 _res = {v___x_2159_, v_tag_2160_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25___boxed(lean_object* v_view_2182_, lean_object* v_findLocalDecl_x3f_2183_, lean_object* v_n_2184_, lean_object* v_projs_2185_, lean_object* v_auxDecl_x3f_2186_, lean_object* v___y_2187_, lean_object* v___y_2188_, lean_object* v___y_2189_, lean_object* v___y_2190_, lean_object* v___y_2191_){
_start:
{
lean_object* v_res_2192_; 
{
struct lean_results_1 _res = l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25(v_view_2182_, v_findLocalDecl_x3f_2183_, v_n_2184_, v_projs_2185_, v_auxDecl_x3f_2186_, v___y_2187_, v___y_2188_, v___y_2189_, v___y_2190_);
v_res_2192_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2192_, 0, _res.v0);
}
lean_dec(v___y_2190_);
lean_dec_ref(v___y_2189_);
lean_dec(v___y_2188_);
lean_dec_ref(v___y_2187_);
return v_res_2192_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20(lean_object* v_view_2193_, lean_object* v_decls_2194_, lean_object* v_auxDeclToFullName_2195_, lean_object* v___y_2196_, lean_object* v___y_2197_, lean_object* v___y_2198_, lean_object* v___y_2199_){
_start:
{
lean_object* v_toCold_2201_; lean_object* v_currNamespace_2202_; lean_object* v_name_2203_; lean_object* v_findLocalDecl_x3f_2204_; lean_object* v___x_2205_; lean_object* v___x_2206_; 
v_toCold_2201_ = lean_ctor_get(v___y_2198_, 0);
v_currNamespace_2202_ = lean_ctor_get(v_toCold_2201_, 4);
v_name_2203_ = lean_ctor_get(v_view_2193_, 0);
lean_inc(v_name_2203_);
lean_inc(v_currNamespace_2202_);
v_findLocalDecl_x3f_2204_ = lean_alloc_closure((void*)(l_Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20___lam__0___boxed), 4, 3);
lean_closure_set(v_findLocalDecl_x3f_2204_, 0, v_auxDeclToFullName_2195_);
lean_closure_set(v_findLocalDecl_x3f_2204_, 1, v_currNamespace_2202_);
lean_closure_set(v_findLocalDecl_x3f_2204_, 2, v_decls_2194_);
v___x_2205_ = lean_box(0);
v___x_2206_ = lean_box(0);
return l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25(v_view_2193_, v_findLocalDecl_x3f_2204_, v_name_2203_, v___x_2205_, v___x_2206_, v___y_2196_, v___y_2197_, v___y_2198_, v___y_2199_);
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20___boxed(lean_object* v_view_2209_, lean_object* v_decls_2210_, lean_object* v_auxDeclToFullName_2211_, lean_object* v___y_2212_, lean_object* v___y_2213_, lean_object* v___y_2214_, lean_object* v___y_2215_, lean_object* v___y_2216_){
_start:
{
lean_object* v_res_2217_; 
{
struct lean_results_1 _res = l_Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20(v_view_2209_, v_decls_2210_, v_auxDeclToFullName_2211_, v___y_2212_, v___y_2213_, v___y_2214_, v___y_2215_);
v_res_2217_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2217_, 0, _res.v0);
}
lean_dec(v___y_2215_);
lean_dec_ref(v___y_2214_);
lean_dec(v___y_2213_);
lean_dec_ref(v___y_2212_);
return v_res_2217_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14(lean_object* v_n_2218_, lean_object* v___y_2219_, lean_object* v___y_2220_, lean_object* v___y_2221_, lean_object* v___y_2222_){
_start:
{
lean_object* v_lctx_2224_; lean_object* v_decls_2225_; lean_object* v_auxDeclToFullName_2226_; lean_object* v___x_2227_; 
v_lctx_2224_ = lean_ctor_get(v___y_2219_, 2);
v_decls_2225_ = lean_ctor_get(v_lctx_2224_, 1);
v_auxDeclToFullName_2226_ = lean_ctor_get(v_lctx_2224_, 2);
v___x_2227_ = l_Lean_extractMacroScopes(v_n_2218_);
lean_inc(v_auxDeclToFullName_2226_);
lean_inc_ref(v_decls_2225_);
return l_Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20(v___x_2227_, v_decls_2225_, v_auxDeclToFullName_2226_, v___y_2219_, v___y_2220_, v___y_2221_, v___y_2222_);
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14___boxed(lean_object* v_n_2230_, lean_object* v___y_2231_, lean_object* v___y_2232_, lean_object* v___y_2233_, lean_object* v___y_2234_, lean_object* v___y_2235_){
_start:
{
lean_object* v_res_2236_; 
{
struct lean_results_1 _res = l_Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14(v_n_2230_, v___y_2231_, v___y_2232_, v___y_2233_, v___y_2234_);
v_res_2236_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2236_, 0, _res.v0);
}
lean_dec(v___y_2234_);
lean_dec_ref(v___y_2233_);
lean_dec(v___y_2232_);
lean_dec_ref(v___y_2231_);
return v_res_2236_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7___lam__0(uint8_t v___x_2237_, lean_object* v_n_2238_, lean_object* v___y_2239_, lean_object* v___y_2240_, lean_object* v___y_2241_, lean_object* v___y_2242_){
_start:
{
lean_object* v___y_2244_; uint8_t v___y_2245_; 
{
struct lean_results_1 _res = l_Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14(v_n_2238_, v___y_2239_, v___y_2240_, v___y_2241_, v___y_2242_);
v___y_2244_ = _res.v0;
v___y_2245_ = _res.v1;
}
if (v___y_2245_ == 0)
{
if (!lean_is_scalar(v___y_2244_))
{
uint8_t v_tag_2249_; lean_object* v___x_2250_; 
lean_dec_ref_known(v___y_2244_, 1);
v_tag_2249_ = 0;
v___x_2250_ = lean_box(v___x_2237_);
struct lean_results_1 _res = {v___x_2250_, v_tag_2249_};
return _res;
}
else
{
uint8_t v___x_2246_; uint8_t v_tag_2247_; lean_object* v___x_2248_; 
v___x_2246_ = 1;
v_tag_2247_ = 0;
v___x_2248_ = lean_box(v___x_2246_);
struct lean_results_1 _res = {v___x_2248_, v_tag_2247_};
return _res;
}
}
else
{
uint8_t v_tag_2251_; 
v_tag_2251_ = 1;
struct lean_results_1 _res = {v___y_2244_, v_tag_2251_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7___lam__0___boxed(lean_object* v___x_2252_, lean_object* v_n_2253_, lean_object* v___y_2254_, lean_object* v___y_2255_, lean_object* v___y_2256_, lean_object* v___y_2257_, lean_object* v___y_2258_){
_start:
{
uint8_t v___x_40288__boxed_2259_; lean_object* v_res_2260_; 
v___x_40288__boxed_2259_ = lean_unbox(v___x_2252_);
{
struct lean_results_1 _res = l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7___lam__0(v___x_40288__boxed_2259_, v_n_2253_, v___y_2254_, v___y_2255_, v___y_2256_, v___y_2257_);
v_res_2260_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2260_, 0, _res.v0);
}
lean_dec(v___y_2257_);
lean_dec_ref(v___y_2256_);
lean_dec(v___y_2255_);
lean_dec_ref(v___y_2254_);
return v_res_2260_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7(lean_object* v_n_u2080_2264_, uint8_t v_fullNames_2265_, lean_object* v___y_2266_, lean_object* v___y_2267_, lean_object* v___y_2268_, lean_object* v___y_2269_){
_start:
{
uint8_t v___x_2271_; lean_object* v___f_2272_; 
v___x_2271_ = 0;
v___f_2272_ = ((lean_object*)(l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7___closed__0));
return l_Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15(v_n_u2080_2264_, v_fullNames_2265_, v___x_2271_, v___f_2272_, v___y_2266_, v___y_2267_, v___y_2268_, v___y_2269_);
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7___boxed(lean_object* v_n_u2080_2275_, lean_object* v_fullNames_2276_, lean_object* v___y_2277_, lean_object* v___y_2278_, lean_object* v___y_2279_, lean_object* v___y_2280_, lean_object* v___y_2281_){
_start:
{
uint8_t v_fullNames_boxed_2282_; lean_object* v_res_2283_; 
v_fullNames_boxed_2282_ = lean_unbox(v_fullNames_2276_);
{
struct lean_results_1 _res = l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7(v_n_u2080_2275_, v_fullNames_boxed_2282_, v___y_2277_, v___y_2278_, v___y_2279_, v___y_2280_);
v_res_2283_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2283_, 0, _res.v0);
}
lean_dec(v___y_2280_);
lean_dec_ref(v___y_2279_);
lean_dec(v___y_2278_);
lean_dec_ref(v___y_2277_);
return v_res_2283_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__1_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2285_; lean_object* v___x_2286_; 
v___x_2285_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__0_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2286_ = l_Lean_stringToMessageData(v___x_2285_);
return v___x_2286_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__6_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2293_; lean_object* v___x_2294_; 
v___x_2293_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__5_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2294_ = l_Lean_stringToMessageData(v___x_2293_);
return v___x_2294_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__8_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2296_; lean_object* v___x_2297_; 
v___x_2296_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__7_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2297_ = l_Lean_stringToMessageData(v___x_2296_);
return v___x_2297_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__10_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2299_; lean_object* v___x_2300_; 
v___x_2299_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__9_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2300_ = l_Lean_stringToMessageData(v___x_2299_);
return v___x_2300_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__14_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2306_; lean_object* v___x_2307_; 
v___x_2306_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__13_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2307_ = l_Lean_MessageData_hint_x27(v___x_2306_);
return v___x_2307_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2309_; lean_object* v___x_2310_; 
v___x_2309_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__15_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2310_ = l_Lean_stringToMessageData(v___x_2309_);
return v___x_2310_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2326_; lean_object* v___x_2327_; 
v___x_2326_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__0);
v___x_2327_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2327_, 0, v___x_2326_);
return v___x_2327_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__27_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2328_; lean_object* v___x_2329_; lean_object* v___x_2330_; lean_object* v___x_2331_; 
v___x_2328_ = lean_box(1);
v___x_2329_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3);
v___x_2330_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2331_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2331_, 0, v___x_2330_);
lean_ctor_set(v___x_2331_, 1, v___x_2329_);
lean_ctor_set(v___x_2331_, 2, v___x_2328_);
return v___x_2331_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__29_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2334_; lean_object* v___x_2335_; lean_object* v___x_2336_; 
v___x_2334_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2335_ = lean_unsigned_to_nat(0u);
v___x_2336_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_2336_, 0, v___x_2335_);
lean_ctor_set(v___x_2336_, 1, v___x_2335_);
lean_ctor_set(v___x_2336_, 2, v___x_2335_);
lean_ctor_set(v___x_2336_, 3, v___x_2335_);
lean_ctor_set(v___x_2336_, 4, v___x_2334_);
lean_ctor_set(v___x_2336_, 5, v___x_2334_);
lean_ctor_set(v___x_2336_, 6, v___x_2334_);
lean_ctor_set(v___x_2336_, 7, v___x_2334_);
lean_ctor_set(v___x_2336_, 8, v___x_2334_);
lean_ctor_set(v___x_2336_, 9, v___x_2334_);
lean_ctor_set(v___x_2336_, 10, v___x_2334_);
return v___x_2336_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2337_; 
v___x_2337_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8___redArg();
return v___x_2337_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__31_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2338_; lean_object* v___x_2339_; 
v___x_2338_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2339_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2339_, 0, v___x_2338_);
lean_ctor_set(v___x_2339_, 1, v___x_2338_);
return v___x_2339_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__32_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2340_; lean_object* v___x_2341_; lean_object* v___x_2342_; 
v___x_2340_ = lean_unsigned_to_nat(0u);
v___x_2341_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2342_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2342_, 0, v___x_2341_);
lean_ctor_set(v___x_2342_, 1, v___x_2341_);
lean_ctor_set(v___x_2342_, 2, v___x_2340_);
return v___x_2342_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__33_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2343_; lean_object* v___x_2344_; 
v___x_2343_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___closed__0);
v___x_2344_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2344_, 0, v___x_2343_);
lean_ctor_set(v___x_2344_, 1, v___x_2343_);
return v___x_2344_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__34_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2345_; lean_object* v___x_2346_; lean_object* v___x_2347_; lean_object* v___x_2348_; lean_object* v___x_2349_; lean_object* v___x_2350_; lean_object* v___x_2351_; 
v___x_2345_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___closed__0);
v___x_2346_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__33_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__33_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__33_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2347_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__32_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__32_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__32_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2348_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__31_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__31_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__31_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2349_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2350_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2351_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_2351_, 0, v___x_2350_);
lean_ctor_set(v___x_2351_, 1, v___x_2349_);
lean_ctor_set(v___x_2351_, 2, v___x_2348_);
lean_ctor_set(v___x_2351_, 3, v___x_2349_);
lean_ctor_set(v___x_2351_, 4, v___x_2349_);
lean_ctor_set(v___x_2351_, 5, v___x_2349_);
lean_ctor_set(v___x_2351_, 6, v___x_2347_);
lean_ctor_set(v___x_2351_, 7, v___x_2346_);
lean_ctor_set(v___x_2351_, 8, v___x_2345_);
return v___x_2351_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__35_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2352_; lean_object* v___x_2353_; 
v___x_2352_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2353_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2353_, 0, v___x_2352_);
lean_ctor_set(v___x_2353_, 1, v___x_2352_);
lean_ctor_set(v___x_2353_, 2, v___x_2352_);
lean_ctor_set(v___x_2353_, 3, v___x_2352_);
lean_ctor_set(v___x_2353_, 4, v___x_2352_);
return v___x_2353_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__40_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2360_; lean_object* v___x_2361_; 
v___x_2360_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__39_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2361_ = l_Lean_stringToMessageData(v___x_2360_);
return v___x_2361_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__42_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2363_; lean_object* v___x_2364_; 
v___x_2363_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__41_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2364_ = l_Lean_stringToMessageData(v___x_2363_);
return v___x_2364_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2366_; lean_object* v___x_2367_; 
v___x_2366_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__43_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2367_ = l_Lean_stringToMessageData(v___x_2366_);
return v___x_2367_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__46_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2369_; lean_object* v___x_2370_; 
v___x_2369_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__45_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2370_ = l_Lean_stringToMessageData(v___x_2369_);
return v___x_2370_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__48_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2372_; lean_object* v___x_2373_; 
v___x_2372_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__47_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2373_ = l_Lean_stringToMessageData(v___x_2372_);
return v___x_2373_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__50_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2375_; lean_object* v___x_2376_; 
v___x_2375_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__49_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2376_ = l_Lean_stringToMessageData(v___x_2375_);
return v___x_2376_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__52_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2378_; lean_object* v___x_2379_; 
v___x_2378_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__51_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2379_ = l_Lean_stringToMessageData(v___x_2378_);
return v___x_2379_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__54_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2381_; lean_object* v___x_2382_; 
v___x_2381_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__53_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2382_ = l_Lean_stringToMessageData(v___x_2381_);
return v___x_2382_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__56_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2384_; lean_object* v___x_2385_; 
v___x_2384_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__55_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2385_ = l_Lean_stringToMessageData(v___x_2384_);
return v___x_2385_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__58_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2387_; lean_object* v___x_2388_; 
v___x_2387_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__57_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2388_ = l_Lean_stringToMessageData(v___x_2387_);
return v___x_2388_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__60_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2390_; lean_object* v___x_2391_; 
v___x_2390_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__59_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2391_ = l_Lean_stringToMessageData(v___x_2390_);
return v___x_2391_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__62_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2393_; lean_object* v___x_2394_; 
v___x_2393_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__61_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2394_ = l_Lean_stringToMessageData(v___x_2393_);
return v___x_2394_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__64_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2396_; lean_object* v___x_2397_; 
v___x_2396_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__63_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2397_ = l_Lean_stringToMessageData(v___x_2396_);
return v___x_2397_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(lean_object* v___x_2398_, lean_object* v___x_2399_, lean_object* v___f_2400_, uint8_t v___x_2401_, lean_object* v___x_2402_, lean_object* v___x_2403_, lean_object* v_a_2404_, lean_object* v_declName_2405_, lean_object* v_stx_2406_, lean_object* v___y_2407_, lean_object* v___y_2408_){
_start:
{
lean_object* v___y_2411_; lean_object* v___y_2412_; lean_object* v___y_2413_; lean_object* v___y_2417_; lean_object* v___y_2418_; lean_object* v___y_2419_; lean_object* v___y_2420_; lean_object* v___y_2421_; lean_object* v___y_2431_; lean_object* v___y_2432_; lean_object* v___y_2433_; lean_object* v___y_2434_; lean_object* v___y_2435_; lean_object* v___y_2436_; lean_object* v___y_2442_; lean_object* v___y_2443_; lean_object* v___y_2444_; lean_object* v___y_2445_; lean_object* v___y_2446_; lean_object* v___y_2447_; lean_object* v___y_2459_; lean_object* v___y_2460_; lean_object* v___y_2461_; lean_object* v___y_2462_; lean_object* v___y_2463_; lean_object* v___y_2464_; lean_object* v___y_2476_; lean_object* v___y_2477_; lean_object* v___y_2478_; lean_object* v___y_2479_; lean_object* v___y_2480_; lean_object* v___y_2481_; lean_object* v_hint_2482_; lean_object* v___y_2483_; lean_object* v___y_2484_; lean_object* v___y_2501_; lean_object* v___y_2502_; lean_object* v___y_2503_; lean_object* v___y_2504_; lean_object* v___y_2505_; lean_object* v___y_2506_; lean_object* v___y_2507_; lean_object* v___y_2508_; lean_object* v___x_2510_; uint8_t v___x_2511_; 
v___x_2510_ = l_Lean_Name_mkStr2(v___x_2398_, v___x_2399_);
lean_inc(v_stx_2406_);
v___x_2511_ = l_Lean_Syntax_isOfKind(v_stx_2406_, v___x_2510_);
lean_dec(v___x_2510_);
if (v___x_2511_ == 0)
{
lean_object* v___x_2512_; 
lean_dec(v_stx_2406_);
lean_dec(v_declName_2405_);
lean_dec_ref(v___x_2403_);
lean_dec(v___x_2402_);
lean_dec_ref(v___f_2400_);
v___x_2512_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
return l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___redArg(v___x_2512_, v___y_2407_, v___y_2408_);
}
else
{
lean_object* v___x_2515_; lean_object* v___x_2516_; lean_object* v___y_2518_; lean_object* v___y_2519_; lean_object* v___y_2520_; lean_object* v___y_2521_; lean_object* v___y_2522_; lean_object* v___y_2523_; lean_object* v___y_2524_; lean_object* v___y_2525_; lean_object* v_val_2526_; lean_object* v___y_2544_; lean_object* v___y_2545_; lean_object* v___y_2546_; lean_object* v___y_2547_; lean_object* v___y_2548_; lean_object* v___y_2549_; lean_object* v___y_2550_; lean_object* v___y_2551_; lean_object* v___y_2556_; lean_object* v___y_2557_; lean_object* v___y_2558_; lean_object* v___y_2559_; lean_object* v___y_2560_; lean_object* v___y_2561_; lean_object* v___y_2562_; lean_object* v___y_2563_; lean_object* v___y_2564_; lean_object* v___y_2598_; lean_object* v___y_2599_; lean_object* v___y_2600_; lean_object* v___y_2601_; lean_object* v___y_2602_; lean_object* v___y_2603_; lean_object* v___y_2604_; lean_object* v_msg_2605_; lean_object* v___y_2606_; lean_object* v___y_2607_; lean_object* v___y_2612_; lean_object* v___y_2613_; lean_object* v___y_2614_; lean_object* v___y_2615_; lean_object* v___y_2616_; lean_object* v___y_2617_; lean_object* v___y_2618_; lean_object* v___y_2728_; lean_object* v___y_2729_; lean_object* v___y_2730_; lean_object* v___y_2731_; lean_object* v___y_2732_; lean_object* v___y_2733_; lean_object* v_a_2734_; lean_object* v___y_2746_; lean_object* v___y_2747_; lean_object* v___y_2748_; lean_object* v_since_x3f_2749_; lean_object* v___y_2750_; lean_object* v___y_2751_; lean_object* v___y_2760_; lean_object* v___y_2761_; lean_object* v___y_2762_; lean_object* v_typeChanged_x3f_2763_; lean_object* v___y_2764_; lean_object* v___y_2765_; lean_object* v___y_2778_; lean_object* v_text_x3f_2779_; lean_object* v___y_2780_; lean_object* v___y_2781_; lean_object* v_id_x3f_2793_; lean_object* v___y_2794_; lean_object* v___y_2795_; lean_object* v___x_2806_; uint8_t v___x_2807_; 
v___x_2515_ = lean_unsigned_to_nat(0u);
v___x_2516_ = lean_unsigned_to_nat(1u);
v___x_2806_ = l_Lean_Syntax_getArg(v_stx_2406_, v___x_2516_);
v___x_2807_ = l_Lean_Syntax_isNone(v___x_2806_);
if (v___x_2807_ == 0)
{
uint8_t v___x_2808_; 
lean_inc(v___x_2806_);
v___x_2808_ = l_Lean_Syntax_matchesNull(v___x_2806_, v___x_2516_);
if (v___x_2808_ == 0)
{
lean_object* v___x_2809_; 
lean_dec(v___x_2806_);
lean_dec(v_stx_2406_);
lean_dec(v_declName_2405_);
lean_dec_ref(v___x_2403_);
lean_dec(v___x_2402_);
lean_dec_ref(v___f_2400_);
v___x_2809_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
return l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___redArg(v___x_2809_, v___y_2407_, v___y_2408_);
}
else
{
lean_object* v___x_2812_; lean_object* v___x_2813_; 
v___x_2812_ = l_Lean_Syntax_getArg(v___x_2806_, v___x_2515_);
lean_dec(v___x_2806_);
v___x_2813_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2813_, 0, v___x_2812_);
v_id_x3f_2793_ = v___x_2813_;
v___y_2794_ = v___y_2407_;
v___y_2795_ = v___y_2408_;
goto v___jp_2792_;
}
}
else
{
lean_object* v___x_2814_; 
lean_dec(v___x_2806_);
v___x_2814_ = lean_box(0);
v_id_x3f_2793_ = v___x_2814_;
v___y_2794_ = v___y_2407_;
v___y_2795_ = v___y_2408_;
goto v___jp_2792_;
}
v___jp_2517_:
{
lean_object* v___x_2527_; lean_object* v___x_2528_; lean_object* v___x_2529_; lean_object* v___x_2530_; lean_object* v___x_2531_; lean_object* v___x_2532_; lean_object* v___x_2533_; lean_object* v___x_2534_; lean_object* v___x_2535_; uint8_t v___x_2536_; lean_object* v___x_2537_; lean_object* v___x_2538_; lean_object* v___x_2539_; lean_object* v___y_2540_; uint8_t v___y_2541_; 
v___x_2527_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__19_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2528_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__21_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2529_ = lean_box(0);
v___x_2530_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__25_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2531_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2531_, 0, v___f_2400_);
v___x_2532_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_2532_, 0, v___x_2528_);
lean_ctor_set(v___x_2532_, 1, v___x_2529_);
lean_ctor_set(v___x_2532_, 2, v___x_2529_);
lean_ctor_set(v___x_2532_, 3, v___x_2529_);
lean_ctor_set(v___x_2532_, 4, v___x_2530_);
lean_ctor_set(v___x_2532_, 5, v___x_2531_);
lean_inc(v_val_2526_);
v___x_2533_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2533_, 0, v_val_2526_);
lean_ctor_set(v___x_2533_, 1, v_val_2526_);
v___x_2534_ = l_Lean_Syntax_ofRange(v___x_2533_, v___x_2511_);
v___x_2535_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2535_, 0, v___x_2534_);
v___x_2536_ = 4;
v___x_2537_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_2537_, 0, v___x_2532_);
lean_ctor_set(v___x_2537_, 1, v___x_2535_);
lean_ctor_set(v___x_2537_, 2, v___x_2529_);
lean_ctor_set_uint8(v___x_2537_, sizeof(void*)*3, v___x_2536_);
v___x_2538_ = lean_mk_empty_array_with_capacity(v___x_2516_);
v___x_2539_ = lean_array_push(v___x_2538_, v___x_2537_);
{
struct lean_results_1 _res = l_Lean_MessageData_hint(v___x_2527_, v___x_2539_, v___x_2529_, v___x_2529_, v___x_2401_, v___y_2522_, v___y_2524_);
v___y_2540_ = _res.v0;
v___y_2541_ = _res.v1;
}
lean_dec_ref(v___x_2539_);
if (v___y_2541_ == 0)
{
v___y_2476_ = v___y_2519_;
v___y_2477_ = v___y_2518_;
v___y_2478_ = v___y_2520_;
v___y_2479_ = v___y_2521_;
v___y_2480_ = v___y_2523_;
v___y_2481_ = v___y_2525_;
v_hint_2482_ = v___y_2540_;
v___y_2483_ = v___y_2522_;
v___y_2484_ = v___y_2524_;
goto v___jp_2475_;
}
else
{
uint8_t v_tag_2542_; 
lean_dec(v___y_2525_);
lean_dec(v___y_2523_);
lean_dec(v___y_2521_);
lean_dec_ref(v___y_2520_);
lean_dec(v___y_2519_);
lean_dec_ref(v___y_2518_);
lean_dec(v_stx_2406_);
v_tag_2542_ = 1;
struct lean_results_1 _res = {v___y_2540_, v_tag_2542_};
return _res;
}
}
v___jp_2543_:
{
if (!lean_is_scalar(v___y_2551_))
{
lean_object* v_val_2552_; lean_object* v___x_2553_; 
v_val_2552_ = lean_ctor_get(v___y_2551_, 0);
v___x_2553_ = l_Lean_Syntax_getTailPos_x3f(v_val_2552_, v___x_2511_);
if (lean_obj_tag(v___x_2553_) == 1)
{
lean_object* v_val_2554_; 
v_val_2554_ = lean_ctor_get(v___x_2553_, 0);
lean_inc(v_val_2554_);
lean_dec_ref_known(v___x_2553_, 1);
v___y_2518_ = v___y_2545_;
v___y_2519_ = v___y_2544_;
v___y_2520_ = v___y_2546_;
v___y_2521_ = v___y_2547_;
v___y_2522_ = v___y_2548_;
v___y_2523_ = v___y_2549_;
v___y_2524_ = v___y_2550_;
v___y_2525_ = v___y_2551_;
v_val_2526_ = v_val_2554_;
goto v___jp_2517_;
}
else
{
lean_dec(v___x_2553_);
lean_dec_ref(v___f_2400_);
v___y_2501_ = v___y_2545_;
v___y_2502_ = v___y_2544_;
v___y_2503_ = v___y_2546_;
v___y_2504_ = v___y_2547_;
v___y_2505_ = v___y_2548_;
v___y_2506_ = v___y_2549_;
v___y_2507_ = v___y_2550_;
v___y_2508_ = v___y_2551_;
goto v___jp_2500_;
}
}
else
{
lean_dec_ref(v___f_2400_);
v___y_2501_ = v___y_2545_;
v___y_2502_ = v___y_2544_;
v___y_2503_ = v___y_2546_;
v___y_2504_ = v___y_2547_;
v___y_2505_ = v___y_2548_;
v___y_2506_ = v___y_2549_;
v___y_2507_ = v___y_2550_;
v___y_2508_ = v___y_2551_;
goto v___jp_2500_;
}
}
v___jp_2555_:
{
lean_object* v___x_2565_; 
v___x_2565_ = l_Lean_Environment_findConstVal_x3f(v___y_2558_, v_declName_2405_, v___x_2401_);
lean_dec(v_declName_2405_);
if (lean_obj_tag(v___x_2565_) == 1)
{
lean_object* v_val_2566_; lean_object* v___x_2567_; 
v_val_2566_ = lean_ctor_get(v___x_2565_, 0);
lean_inc(v_val_2566_);
lean_dec_ref_known(v___x_2565_, 1);
v___x_2567_ = l_Lean_Environment_findConstVal_x3f(v___y_2558_, v___y_2562_, v___x_2401_);
lean_dec(v___y_2562_);
lean_dec_ref(v___y_2558_);
if (lean_obj_tag(v___x_2567_) == 1)
{
lean_object* v_val_2568_; uint8_t v___x_2569_; uint8_t v___x_2570_; uint8_t v___x_2571_; lean_object* v___x_2572_; uint64_t v___x_2573_; lean_object* v___x_2574_; lean_object* v___x_2575_; lean_object* v___x_2576_; lean_object* v___x_2577_; lean_object* v___x_2578_; lean_object* v___x_2579_; lean_object* v___x_2580_; lean_object* v___x_2581_; lean_object* v___x_2582_; lean_object* v___x_2583_; lean_object* v___x_2584_; lean_object* v___y_2585_; uint8_t v___y_2586_; 
v_val_2568_ = lean_ctor_get(v___x_2567_, 0);
lean_inc(v_val_2568_);
lean_dec_ref_known(v___x_2567_, 1);
v___x_2569_ = 1;
v___x_2570_ = 0;
v___x_2571_ = 2;
v___x_2572_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v___x_2572_, 0, v___x_2401_);
lean_ctor_set_uint8(v___x_2572_, 1, v___x_2401_);
lean_ctor_set_uint8(v___x_2572_, 2, v___x_2401_);
lean_ctor_set_uint8(v___x_2572_, 3, v___x_2401_);
lean_ctor_set_uint8(v___x_2572_, 4, v___x_2401_);
lean_ctor_set_uint8(v___x_2572_, 5, v___x_2511_);
lean_ctor_set_uint8(v___x_2572_, 6, v___x_2511_);
lean_ctor_set_uint8(v___x_2572_, 7, v___x_2401_);
lean_ctor_set_uint8(v___x_2572_, 8, v___x_2511_);
lean_ctor_set_uint8(v___x_2572_, 9, v___x_2569_);
lean_ctor_set_uint8(v___x_2572_, 10, v___x_2570_);
lean_ctor_set_uint8(v___x_2572_, 11, v___x_2511_);
lean_ctor_set_uint8(v___x_2572_, 12, v___x_2511_);
lean_ctor_set_uint8(v___x_2572_, 13, v___x_2511_);
lean_ctor_set_uint8(v___x_2572_, 14, v___x_2571_);
lean_ctor_set_uint8(v___x_2572_, 15, v___x_2511_);
lean_ctor_set_uint8(v___x_2572_, 16, v___x_2511_);
lean_ctor_set_uint8(v___x_2572_, 17, v___x_2511_);
lean_ctor_set_uint8(v___x_2572_, 18, v___x_2511_);
lean_ctor_set_uint8(v___x_2572_, 19, v___x_2401_);
lean_ctor_set_uint8(v___x_2572_, 20, v___x_2511_);
v___x_2573_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_2572_);
v___x_2574_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_2574_, 0, v___x_2572_);
lean_ctor_set_uint64(v___x_2574_, sizeof(void*)*1, v___x_2573_);
v___x_2575_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3);
v___x_2576_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__27_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__27_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__27_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2577_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__28_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2578_ = lean_box(0);
lean_inc(v___x_2402_);
v___x_2579_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_2579_, 0, v___x_2574_);
lean_ctor_set(v___x_2579_, 1, v___x_2402_);
lean_ctor_set(v___x_2579_, 2, v___x_2576_);
lean_ctor_set(v___x_2579_, 3, v___x_2577_);
lean_ctor_set(v___x_2579_, 4, v___x_2578_);
lean_ctor_set(v___x_2579_, 5, v___x_2515_);
lean_ctor_set(v___x_2579_, 6, v___x_2578_);
lean_ctor_set_uint8(v___x_2579_, sizeof(void*)*7, v___x_2401_);
lean_ctor_set_uint8(v___x_2579_, sizeof(void*)*7 + 1, v___x_2401_);
lean_ctor_set_uint8(v___x_2579_, sizeof(void*)*7 + 2, v___x_2401_);
lean_ctor_set_uint8(v___x_2579_, sizeof(void*)*7 + 3, v___x_2511_);
v___x_2580_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__29_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__29_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__29_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2581_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__34_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__34_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__34_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2582_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__35_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__35_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__35_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2583_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2583_, 0, v___x_2580_);
lean_ctor_set(v___x_2583_, 1, v___x_2581_);
lean_ctor_set(v___x_2583_, 2, v___x_2402_);
lean_ctor_set(v___x_2583_, 3, v___x_2575_);
lean_ctor_set(v___x_2583_, 4, v___x_2582_);
v___x_2584_ = lean_st_mk_ref(v___x_2583_);
{
struct lean_results_1 _res = l___private_Lean_Linter_Deprecated_0__Lean_Linter_areTypesReduciblyDefEq(v_val_2566_, v_val_2568_, v___x_2579_, v___x_2584_, v___y_2563_, v___y_2564_);
v___y_2585_ = _res.v0;
v___y_2586_ = _res.v1;
}
lean_dec_ref_known(v___x_2579_, 7);
if (v___y_2586_ == 0)
{
lean_object* v___x_2587_; uint8_t v___x_2588_; 
v___x_2587_ = lean_st_ref_get(v___x_2584_);
lean_dec(v___x_2584_);
lean_dec(v___x_2587_);
v___x_2588_ = lean_unbox(v___y_2585_);
lean_dec(v___y_2585_);
if (v___x_2588_ == 0)
{
if (!lean_is_scalar(v___y_2560_))
{
lean_dec_ref_known(v___y_2560_, 1);
lean_dec(v_val_2568_);
lean_dec(v_val_2566_);
lean_dec_ref(v___f_2400_);
v___y_2459_ = v___y_2556_;
v___y_2460_ = v___y_2557_;
v___y_2461_ = v___y_2559_;
v___y_2462_ = v___y_2561_;
v___y_2463_ = v___y_2563_;
v___y_2464_ = v___y_2564_;
goto v___jp_2458_;
}
else
{
if (!lean_is_scalar(v___y_2557_))
{
lean_object* v_val_2589_; lean_object* v___x_2590_; 
v_val_2589_ = lean_ctor_get(v___y_2557_, 0);
v___x_2590_ = l_Lean_Syntax_getTailPos_x3f(v_val_2589_, v___x_2511_);
if (!lean_is_scalar(v___x_2590_))
{
lean_object* v_val_2591_; 
v_val_2591_ = lean_ctor_get(v___x_2590_, 0);
lean_inc(v_val_2591_);
lean_dec_ref_known(v___x_2590_, 1);
v___y_2518_ = v_val_2568_;
v___y_2519_ = v___y_2556_;
v___y_2520_ = v_val_2566_;
v___y_2521_ = v___y_2557_;
v___y_2522_ = v___y_2563_;
v___y_2523_ = v___y_2559_;
v___y_2524_ = v___y_2564_;
v___y_2525_ = v___y_2561_;
v_val_2526_ = v_val_2591_;
goto v___jp_2517_;
}
else
{
v___y_2544_ = v___y_2556_;
v___y_2545_ = v_val_2568_;
v___y_2546_ = v_val_2566_;
v___y_2547_ = v___y_2557_;
v___y_2548_ = v___y_2563_;
v___y_2549_ = v___y_2559_;
v___y_2550_ = v___y_2564_;
v___y_2551_ = v___y_2561_;
goto v___jp_2543_;
}
}
else
{
v___y_2544_ = v___y_2556_;
v___y_2545_ = v_val_2568_;
v___y_2546_ = v_val_2566_;
v___y_2547_ = v___y_2557_;
v___y_2548_ = v___y_2563_;
v___y_2549_ = v___y_2559_;
v___y_2550_ = v___y_2564_;
v___y_2551_ = v___y_2561_;
goto v___jp_2543_;
}
}
}
else
{
lean_dec(v_val_2568_);
lean_dec(v_val_2566_);
lean_dec_ref(v___f_2400_);
if (!lean_is_scalar(v___y_2560_))
{
lean_object* v___x_2592_; lean_object* v___y_2593_; uint8_t v___y_2594_; 
lean_dec_ref_known(v___y_2560_, 1);
v___x_2592_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__38_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
{
struct lean_results_1 _res = l_Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1(v___x_2592_, v___y_2563_, v___y_2564_);
v___y_2593_ = _res.v0;
v___y_2594_ = _res.v1;
}
if (v___y_2594_ == 0)
{
lean_dec(v___y_2593_);
v___y_2459_ = v___y_2556_;
v___y_2460_ = v___y_2557_;
v___y_2461_ = v___y_2559_;
v___y_2462_ = v___y_2561_;
v___y_2463_ = v___y_2563_;
v___y_2464_ = v___y_2564_;
goto v___jp_2458_;
}
else
{
uint8_t v_tag_2595_; 
lean_dec(v___y_2561_);
lean_dec(v___y_2559_);
lean_dec(v___y_2557_);
lean_dec(v___y_2556_);
lean_dec(v_stx_2406_);
v_tag_2595_ = 1;
struct lean_results_1 _res = {v___y_2593_, v_tag_2595_};
return _res;
}
}
else
{
v___y_2459_ = v___y_2556_;
v___y_2460_ = v___y_2557_;
v___y_2461_ = v___y_2559_;
v___y_2462_ = v___y_2561_;
v___y_2463_ = v___y_2563_;
v___y_2464_ = v___y_2564_;
goto v___jp_2458_;
}
}
}
else
{
uint8_t v_tag_2596_; 
lean_dec(v___x_2584_);
lean_dec(v_val_2568_);
lean_dec(v_val_2566_);
lean_dec(v___y_2561_);
lean_dec(v___y_2560_);
lean_dec(v___y_2559_);
lean_dec(v___y_2557_);
lean_dec(v___y_2556_);
lean_dec(v_stx_2406_);
lean_dec_ref(v___f_2400_);
v_tag_2596_ = 1;
struct lean_results_1 _res = {v___y_2585_, v_tag_2596_};
return _res;
}
}
else
{
lean_dec(v___x_2567_);
lean_dec(v_val_2566_);
lean_dec(v___y_2560_);
lean_dec(v___x_2402_);
lean_dec_ref(v___f_2400_);
v___y_2459_ = v___y_2556_;
v___y_2460_ = v___y_2557_;
v___y_2461_ = v___y_2559_;
v___y_2462_ = v___y_2561_;
v___y_2463_ = v___y_2563_;
v___y_2464_ = v___y_2564_;
goto v___jp_2458_;
}
}
else
{
lean_dec(v___x_2565_);
lean_dec(v___y_2562_);
lean_dec(v___y_2560_);
lean_dec_ref(v___y_2558_);
lean_dec(v___x_2402_);
lean_dec_ref(v___f_2400_);
v___y_2459_ = v___y_2556_;
v___y_2460_ = v___y_2557_;
v___y_2461_ = v___y_2559_;
v___y_2462_ = v___y_2561_;
v___y_2463_ = v___y_2563_;
v___y_2464_ = v___y_2564_;
goto v___jp_2458_;
}
}
v___jp_2597_:
{
lean_object* v___y_2608_; uint8_t v___y_2609_; 
{
struct lean_results_1 _res = l_Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1(v_msg_2605_, v___y_2606_, v___y_2607_);
v___y_2608_ = _res.v0;
v___y_2609_ = _res.v1;
}
if (v___y_2609_ == 0)
{
lean_dec(v___y_2608_);
v___y_2556_ = v___y_2598_;
v___y_2557_ = v___y_2599_;
v___y_2558_ = v___y_2600_;
v___y_2559_ = v___y_2601_;
v___y_2560_ = v___y_2602_;
v___y_2561_ = v___y_2603_;
v___y_2562_ = v___y_2604_;
v___y_2563_ = v___y_2606_;
v___y_2564_ = v___y_2607_;
goto v___jp_2555_;
}
else
{
uint8_t v_tag_2610_; 
lean_dec(v___y_2604_);
lean_dec(v___y_2603_);
lean_dec(v___y_2602_);
lean_dec(v___y_2601_);
lean_dec_ref(v___y_2600_);
lean_dec(v___y_2599_);
lean_dec(v___y_2598_);
lean_dec(v_stx_2406_);
lean_dec(v_declName_2405_);
lean_dec(v___x_2402_);
lean_dec_ref(v___f_2400_);
v_tag_2610_ = 1;
struct lean_results_1 _res = {v___y_2608_, v_tag_2610_};
return _res;
}
}
v___jp_2611_:
{
if (lean_obj_tag(v___y_2614_) == 1)
{
lean_object* v_val_2619_; lean_object* v___y_2620_; uint8_t v___y_2621_; 
v_val_2619_ = lean_ctor_get(v___y_2614_, 0);
lean_inc_n(v_val_2619_, 2);
{
struct lean_results_1 _res = l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2(v_val_2619_, v___x_2401_, v___y_2617_, v___y_2618_);
v___y_2620_ = _res.v0;
v___y_2621_ = _res.v1;
}
if (v___y_2621_ == 0)
{
lean_object* v___x_2622_; lean_object* v_env_2623_; lean_object* v___y_2624_; uint8_t v___y_2625_; lean_object* v___x_2626_; uint8_t v___x_2627_; 
lean_dec(v___y_2620_);
v___x_2622_ = lean_st_ref_get(v___y_2618_);
v_env_2623_ = lean_ctor_get(v___x_2622_, 0);
lean_inc_ref(v_env_2623_);
lean_dec(v___x_2622_);
{
struct lean_results_1 _res = l_Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5(v___y_2617_, v___y_2618_);
v___y_2624_ = _res.v0;
v___y_2625_ = _res.v1;
}
v___x_2626_ = l_Lean_Linter_linter_deprecated;
v___x_2627_ = l_Lean_Linter_getLinterValue(v___x_2626_, v___y_2624_);
lean_dec(v___y_2624_);
if (v___x_2627_ == 0)
{
lean_dec_ref(v___x_2403_);
v___y_2556_ = v___y_2612_;
v___y_2557_ = v___y_2613_;
v___y_2558_ = v_env_2623_;
v___y_2559_ = v___y_2614_;
v___y_2560_ = v___y_2615_;
v___y_2561_ = v___y_2616_;
v___y_2562_ = v_val_2619_;
v___y_2563_ = v___y_2617_;
v___y_2564_ = v___y_2618_;
goto v___jp_2555_;
}
else
{
lean_object* v___x_2628_; lean_object* v___x_2629_; uint8_t v___x_2630_; 
v___x_2628_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_2617_);
v___x_2629_ = l_Lean_Linter_linter_deprecated_deprecatedTarget;
v___x_2630_ = l_Lean_Option_get___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6(v___x_2628_, v___x_2629_);
lean_dec_ref(v___x_2628_);
if (v___x_2630_ == 0)
{
lean_dec_ref(v___x_2403_);
v___y_2556_ = v___y_2612_;
v___y_2557_ = v___y_2613_;
v___y_2558_ = v_env_2623_;
v___y_2559_ = v___y_2614_;
v___y_2560_ = v___y_2615_;
v___y_2561_ = v___y_2616_;
v___y_2562_ = v_val_2619_;
v___y_2563_ = v___y_2617_;
v___y_2564_ = v___y_2618_;
goto v___jp_2555_;
}
else
{
lean_object* v___x_2631_; lean_object* v___x_2632_; 
v___x_2631_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_2623_, v_val_2619_);
lean_inc(v_val_2619_);
v___x_2632_ = l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg(v___x_2403_, v_a_2404_, v___x_2401_, v_env_2623_, v_val_2619_, v___x_2631_);
lean_dec(v___x_2631_);
if (lean_obj_tag(v___x_2632_) == 1)
{
lean_object* v_val_2633_; lean_object* v_name_2634_; lean_object* v_newName_x3f_2635_; lean_object* v___x_2636_; lean_object* v___x_2637_; lean_object* v___x_2638_; lean_object* v___x_2639_; lean_object* v___x_2640_; lean_object* v___x_2641_; 
v_val_2633_ = lean_ctor_get(v___x_2632_, 0);
lean_inc(v_val_2633_);
lean_dec_ref_known(v___x_2632_, 1);
v_name_2634_ = lean_ctor_get(v___x_2629_, 0);
v_newName_x3f_2635_ = lean_ctor_get(v_val_2633_, 0);
lean_inc(v_newName_x3f_2635_);
lean_dec(v_val_2633_);
v___x_2636_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__40_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__40_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__40_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
lean_inc(v_name_2634_);
v___x_2637_ = l_Lean_MessageData_ofName(v_name_2634_);
v___x_2638_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2638_, 0, v___x_2636_);
lean_ctor_set(v___x_2638_, 1, v___x_2637_);
v___x_2639_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__42_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__42_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__42_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2640_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2640_, 0, v___x_2638_);
lean_ctor_set(v___x_2640_, 1, v___x_2639_);
v___x_2641_ = l_Lean_MessageData_note(v___x_2640_);
if (!lean_is_scalar(v_newName_x3f_2635_))
{
lean_object* v_val_2655_; uint8_t v___x_2656_; 
v_val_2655_ = lean_ctor_get(v_newName_x3f_2635_, 0);
lean_inc(v_val_2655_);
lean_dec_ref_known(v_newName_x3f_2635_, 1);
v___x_2656_ = lean_name_eq(v_val_2655_, v_val_2619_);
if (v___x_2656_ == 0)
{
lean_object* v___x_2657_; lean_object* v___x_2658_; lean_object* v___x_2659_; lean_object* v___x_2660_; lean_object* v___x_2661_; lean_object* v___x_2662_; lean_object* v___x_2663_; lean_object* v___x_2664_; lean_object* v___x_2665_; lean_object* v___x_2666_; lean_object* v___x_2667_; lean_object* v___x_2668_; lean_object* v___x_2669_; lean_object* v___x_2670_; lean_object* v___x_2671_; lean_object* v___x_2672_; lean_object* v___x_2673_; 
v___x_2657_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
lean_inc(v_val_2619_);
v___x_2658_ = l_Lean_MessageData_ofConstName(v_val_2619_, v___x_2511_);
v___x_2659_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2659_, 0, v___x_2657_);
lean_ctor_set(v___x_2659_, 1, v___x_2658_);
v___x_2660_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__50_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__50_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__50_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2661_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2661_, 0, v___x_2659_);
lean_ctor_set(v___x_2661_, 1, v___x_2660_);
lean_inc(v_val_2655_);
v___x_2662_ = l_Lean_MessageData_ofConstName(v_val_2655_, v___x_2511_);
lean_inc_ref_n(v___x_2662_, 2);
v___x_2663_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2663_, 0, v___x_2661_);
lean_ctor_set(v___x_2663_, 1, v___x_2662_);
v___x_2664_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__52_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__52_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__52_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2665_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2665_, 0, v___x_2663_);
lean_ctor_set(v___x_2665_, 1, v___x_2664_);
lean_inc(v_declName_2405_);
v___x_2666_ = l_Lean_MessageData_ofConstName(v_declName_2405_, v___x_2511_);
v___x_2667_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2667_, 0, v___x_2665_);
lean_ctor_set(v___x_2667_, 1, v___x_2666_);
v___x_2668_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__54_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__54_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__54_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2669_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2669_, 0, v___x_2667_);
lean_ctor_set(v___x_2669_, 1, v___x_2668_);
v___x_2670_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2670_, 0, v___x_2669_);
lean_ctor_set(v___x_2670_, 1, v___x_2662_);
v___x_2671_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__56_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__56_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__56_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2672_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2672_, 0, v___x_2670_);
lean_ctor_set(v___x_2672_, 1, v___x_2671_);
v___x_2673_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2673_, 0, v___x_2672_);
lean_ctor_set(v___x_2673_, 1, v___x_2641_);
if (lean_obj_tag(v___y_2616_) == 1)
{
lean_object* v_val_2674_; lean_object* v___x_2675_; 
v_val_2674_ = lean_ctor_get(v___y_2616_, 0);
v___x_2675_ = l_Lean_Syntax_getRange_x3f(v_val_2674_, v___x_2511_);
if (!lean_is_scalar(v___x_2675_))
{
lean_object* v___x_2677_; uint8_t v_isShared_2678_; uint8_t v_isSharedCheck_2724_; 
v_isSharedCheck_2724_ = !lean_is_exclusive(v___x_2675_);
if (v_isSharedCheck_2724_ == 0)
{
lean_object* v_unused_2725_; 
v_unused_2725_ = lean_ctor_get(v___x_2675_, 0);
lean_dec(v_unused_2725_);
v___x_2677_ = v___x_2675_;
v_isShared_2678_ = v_isSharedCheck_2724_;
goto v_resetjp_2676_;
}
else
{
lean_dec(v___x_2675_);
v___x_2677_ = lean_box(0);
v_isShared_2678_ = v_isSharedCheck_2724_;
goto v_resetjp_2676_;
}
v_resetjp_2676_:
{
uint8_t v___x_2679_; uint8_t v___x_2680_; uint8_t v___x_2681_; lean_object* v___x_2682_; uint64_t v___x_2683_; lean_object* v___x_2684_; lean_object* v___x_2685_; lean_object* v___x_2686_; lean_object* v___x_2687_; lean_object* v___x_2688_; lean_object* v___x_2689_; lean_object* v___x_2690_; lean_object* v___x_2691_; lean_object* v___x_2692_; lean_object* v___x_2693_; lean_object* v___x_2694_; lean_object* v___y_2695_; uint8_t v___y_2696_; 
v___x_2679_ = 1;
v___x_2680_ = 0;
v___x_2681_ = 2;
v___x_2682_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v___x_2682_, 0, v___x_2656_);
lean_ctor_set_uint8(v___x_2682_, 1, v___x_2656_);
lean_ctor_set_uint8(v___x_2682_, 2, v___x_2656_);
lean_ctor_set_uint8(v___x_2682_, 3, v___x_2656_);
lean_ctor_set_uint8(v___x_2682_, 4, v___x_2656_);
lean_ctor_set_uint8(v___x_2682_, 5, v___x_2630_);
lean_ctor_set_uint8(v___x_2682_, 6, v___x_2630_);
lean_ctor_set_uint8(v___x_2682_, 7, v___x_2656_);
lean_ctor_set_uint8(v___x_2682_, 8, v___x_2630_);
lean_ctor_set_uint8(v___x_2682_, 9, v___x_2679_);
lean_ctor_set_uint8(v___x_2682_, 10, v___x_2680_);
lean_ctor_set_uint8(v___x_2682_, 11, v___x_2630_);
lean_ctor_set_uint8(v___x_2682_, 12, v___x_2630_);
lean_ctor_set_uint8(v___x_2682_, 13, v___x_2630_);
lean_ctor_set_uint8(v___x_2682_, 14, v___x_2681_);
lean_ctor_set_uint8(v___x_2682_, 15, v___x_2630_);
lean_ctor_set_uint8(v___x_2682_, 16, v___x_2630_);
lean_ctor_set_uint8(v___x_2682_, 17, v___x_2630_);
lean_ctor_set_uint8(v___x_2682_, 18, v___x_2630_);
lean_ctor_set_uint8(v___x_2682_, 19, v___x_2656_);
lean_ctor_set_uint8(v___x_2682_, 20, v___x_2630_);
v___x_2683_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_2682_);
v___x_2684_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_2684_, 0, v___x_2682_);
lean_ctor_set_uint64(v___x_2684_, sizeof(void*)*1, v___x_2683_);
v___x_2685_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3);
v___x_2686_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__27_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__27_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__27_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2687_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__28_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2688_ = lean_box(0);
lean_inc_n(v___x_2402_, 2);
v___x_2689_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_2689_, 0, v___x_2684_);
lean_ctor_set(v___x_2689_, 1, v___x_2402_);
lean_ctor_set(v___x_2689_, 2, v___x_2686_);
lean_ctor_set(v___x_2689_, 3, v___x_2687_);
lean_ctor_set(v___x_2689_, 4, v___x_2688_);
lean_ctor_set(v___x_2689_, 5, v___x_2515_);
lean_ctor_set(v___x_2689_, 6, v___x_2688_);
lean_ctor_set_uint8(v___x_2689_, sizeof(void*)*7, v___x_2401_);
lean_ctor_set_uint8(v___x_2689_, sizeof(void*)*7 + 1, v___x_2401_);
lean_ctor_set_uint8(v___x_2689_, sizeof(void*)*7 + 2, v___x_2401_);
lean_ctor_set_uint8(v___x_2689_, sizeof(void*)*7 + 3, v___x_2511_);
v___x_2690_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__29_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__29_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__29_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2691_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__34_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__34_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__34_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2692_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__35_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__35_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__35_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2693_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2693_, 0, v___x_2690_);
lean_ctor_set(v___x_2693_, 1, v___x_2691_);
lean_ctor_set(v___x_2693_, 2, v___x_2402_);
lean_ctor_set(v___x_2693_, 3, v___x_2685_);
lean_ctor_set(v___x_2693_, 4, v___x_2692_);
v___x_2694_ = lean_st_mk_ref(v___x_2693_);
{
struct lean_results_1 _res = l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7(v_val_2655_, v___x_2401_, v___x_2689_, v___x_2694_, v___y_2617_, v___y_2618_);
v___y_2695_ = _res.v0;
v___y_2696_ = _res.v1;
}
lean_dec_ref_known(v___x_2689_, 7);
if (v___y_2696_ == 0)
{
lean_object* v___x_2697_; 
v___x_2697_ = lean_st_ref_get(v___x_2694_);
lean_dec(v___x_2694_);
lean_dec(v___x_2697_);
if (lean_obj_tag(v___y_2695_) == 1)
{
lean_object* v_val_2698_; lean_object* v___x_2700_; uint8_t v_isShared_2701_; uint8_t v_isSharedCheck_2722_; 
v_val_2698_ = lean_ctor_get(v___y_2695_, 0);
v_isSharedCheck_2722_ = !lean_is_exclusive(v___y_2695_);
if (v_isSharedCheck_2722_ == 0)
{
v___x_2700_ = v___y_2695_;
v_isShared_2701_ = v_isSharedCheck_2722_;
goto v_resetjp_2699_;
}
else
{
lean_inc(v_val_2698_);
lean_dec(v___y_2695_);
v___x_2700_ = lean_box(0);
v_isShared_2701_ = v_isSharedCheck_2722_;
goto v_resetjp_2699_;
}
v_resetjp_2699_:
{
lean_object* v___x_2702_; lean_object* v___x_2703_; lean_object* v___x_2704_; lean_object* v___x_2705_; lean_object* v___x_2706_; lean_object* v___x_2708_; 
v___x_2702_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__58_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__58_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__58_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2703_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2703_, 0, v___x_2702_);
lean_ctor_set(v___x_2703_, 1, v___x_2662_);
v___x_2704_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__60_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__60_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__60_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2705_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2705_, 0, v___x_2703_);
lean_ctor_set(v___x_2705_, 1, v___x_2704_);
v___x_2706_ = l_Lean_Name_toString(v_val_2698_, v___x_2511_);
if (v_isShared_2678_ == 0)
{
lean_ctor_set(v___x_2677_, 0, v___x_2706_);
v___x_2708_ = v___x_2677_;
goto v_reusejp_2707_;
}
else
{
lean_object* v_reuseFailAlloc_2721_; 
v_reuseFailAlloc_2721_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2721_, 0, v___x_2706_);
v___x_2708_ = v_reuseFailAlloc_2721_;
goto v_reusejp_2707_;
}
v_reusejp_2707_:
{
lean_object* v___x_2709_; uint8_t v___x_2710_; lean_object* v___x_2711_; lean_object* v___x_2712_; lean_object* v___x_2713_; lean_object* v___x_2715_; 
v___x_2709_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_2709_, 0, v___x_2708_);
lean_ctor_set(v___x_2709_, 1, v___x_2688_);
lean_ctor_set(v___x_2709_, 2, v___x_2688_);
lean_ctor_set(v___x_2709_, 3, v___x_2688_);
lean_ctor_set(v___x_2709_, 4, v___x_2688_);
lean_ctor_set(v___x_2709_, 5, v___x_2688_);
v___x_2710_ = 0;
v___x_2711_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_2711_, 0, v___x_2709_);
lean_ctor_set(v___x_2711_, 1, v___x_2688_);
lean_ctor_set(v___x_2711_, 2, v___x_2688_);
lean_ctor_set_uint8(v___x_2711_, sizeof(void*)*3, v___x_2710_);
v___x_2712_ = lean_mk_empty_array_with_capacity(v___x_2516_);
v___x_2713_ = lean_array_push(v___x_2712_, v___x_2711_);
lean_inc(v_val_2674_);
if (v_isShared_2701_ == 0)
{
lean_ctor_set(v___x_2700_, 0, v_val_2674_);
v___x_2715_ = v___x_2700_;
goto v_reusejp_2714_;
}
else
{
lean_object* v_reuseFailAlloc_2720_; 
v_reuseFailAlloc_2720_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2720_, 0, v_val_2674_);
v___x_2715_ = v_reuseFailAlloc_2720_;
goto v_reusejp_2714_;
}
v_reusejp_2714_:
{
lean_object* v___y_2716_; uint8_t v___y_2717_; 
{
struct lean_results_1 _res = l_Lean_MessageData_hint(v___x_2705_, v___x_2713_, v___x_2715_, v___x_2688_, v___x_2401_, v___y_2617_, v___y_2618_);
v___y_2716_ = _res.v0;
v___y_2717_ = _res.v1;
}
lean_dec_ref(v___x_2713_);
if (v___y_2717_ == 0)
{
lean_object* v___x_2718_; 
v___x_2718_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2718_, 0, v___x_2673_);
lean_ctor_set(v___x_2718_, 1, v___y_2716_);
v___y_2598_ = v___y_2612_;
v___y_2599_ = v___y_2613_;
v___y_2600_ = v_env_2623_;
v___y_2601_ = v___y_2614_;
v___y_2602_ = v___y_2615_;
v___y_2603_ = v___y_2616_;
v___y_2604_ = v_val_2619_;
v_msg_2605_ = v___x_2718_;
v___y_2606_ = v___y_2617_;
v___y_2607_ = v___y_2618_;
goto v___jp_2597_;
}
else
{
uint8_t v_tag_2719_; 
lean_dec_ref_known(v___y_2616_, 1);
lean_dec_ref_known(v___x_2673_, 2);
lean_dec_ref(v_env_2623_);
lean_dec(v_val_2619_);
lean_dec_ref_known(v___y_2614_, 1);
lean_dec(v___y_2615_);
lean_dec(v___y_2613_);
lean_dec(v___y_2612_);
lean_dec(v_stx_2406_);
lean_dec(v_declName_2405_);
lean_dec(v___x_2402_);
lean_dec_ref(v___f_2400_);
v_tag_2719_ = 1;
struct lean_results_1 _res = {v___y_2716_, v_tag_2719_};
return _res;
}
}
}
}
}
else
{
lean_dec(v___y_2695_);
lean_del_object(v___x_2677_);
lean_dec_ref(v___x_2662_);
v___y_2598_ = v___y_2612_;
v___y_2599_ = v___y_2613_;
v___y_2600_ = v_env_2623_;
v___y_2601_ = v___y_2614_;
v___y_2602_ = v___y_2615_;
v___y_2603_ = v___y_2616_;
v___y_2604_ = v_val_2619_;
v_msg_2605_ = v___x_2673_;
v___y_2606_ = v___y_2617_;
v___y_2607_ = v___y_2618_;
goto v___jp_2597_;
}
}
else
{
uint8_t v_tag_2723_; 
lean_dec(v___x_2694_);
lean_del_object(v___x_2677_);
lean_dec_ref_known(v___y_2616_, 1);
lean_dec_ref_known(v___x_2673_, 2);
lean_dec_ref(v___x_2662_);
lean_dec_ref(v_env_2623_);
lean_dec_ref_known(v___y_2614_, 1);
lean_dec(v_val_2619_);
lean_dec(v___y_2615_);
lean_dec(v___y_2613_);
lean_dec(v___y_2612_);
lean_dec(v_stx_2406_);
lean_dec(v_declName_2405_);
lean_dec(v___x_2402_);
lean_dec_ref(v___f_2400_);
v_tag_2723_ = 1;
struct lean_results_1 _res = {v___y_2695_, v_tag_2723_};
return _res;
}
}
}
else
{
lean_dec_ref(v___x_2662_);
lean_dec(v_val_2655_);
v___y_2598_ = v___y_2612_;
v___y_2599_ = v___y_2613_;
v___y_2600_ = v_env_2623_;
v___y_2601_ = v___y_2614_;
v___y_2602_ = v___y_2615_;
v___y_2603_ = v___y_2616_;
v___y_2604_ = v_val_2619_;
v_msg_2605_ = v___x_2673_;
v___y_2606_ = v___y_2617_;
v___y_2607_ = v___y_2618_;
goto v___jp_2597_;
}
}
else
{
lean_dec_ref(v___x_2662_);
lean_dec(v_val_2655_);
v___y_2598_ = v___y_2612_;
v___y_2599_ = v___y_2613_;
v___y_2600_ = v_env_2623_;
v___y_2601_ = v___y_2614_;
v___y_2602_ = v___y_2615_;
v___y_2603_ = v___y_2616_;
v___y_2604_ = v_val_2619_;
v_msg_2605_ = v___x_2673_;
v___y_2606_ = v___y_2617_;
v___y_2607_ = v___y_2618_;
goto v___jp_2597_;
}
}
else
{
lean_dec(v_val_2655_);
lean_dec_ref(v___x_2641_);
v___y_2556_ = v___y_2612_;
v___y_2557_ = v___y_2613_;
v___y_2558_ = v_env_2623_;
v___y_2559_ = v___y_2614_;
v___y_2560_ = v___y_2615_;
v___y_2561_ = v___y_2616_;
v___y_2562_ = v_val_2619_;
v___y_2563_ = v___y_2617_;
v___y_2564_ = v___y_2618_;
goto v___jp_2555_;
}
}
else
{
lean_object* v___x_2642_; lean_object* v___x_2643_; lean_object* v___x_2644_; lean_object* v___x_2645_; lean_object* v___x_2646_; lean_object* v___x_2647_; lean_object* v___x_2648_; lean_object* v___x_2649_; lean_object* v___x_2650_; lean_object* v___x_2651_; lean_object* v___y_2652_; uint8_t v___y_2653_; 
v___x_2642_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
lean_inc(v_val_2619_);
v___x_2643_ = l_Lean_MessageData_ofConstName(v_val_2619_, v___x_2511_);
v___x_2644_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2644_, 0, v___x_2642_);
lean_ctor_set(v___x_2644_, 1, v___x_2643_);
v___x_2645_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__46_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__46_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__46_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2646_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2646_, 0, v___x_2644_);
lean_ctor_set(v___x_2646_, 1, v___x_2645_);
lean_inc(v_declName_2405_);
v___x_2647_ = l_Lean_MessageData_ofConstName(v_declName_2405_, v___x_2511_);
v___x_2648_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2648_, 0, v___x_2646_);
lean_ctor_set(v___x_2648_, 1, v___x_2647_);
v___x_2649_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__48_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__48_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__48_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2650_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2650_, 0, v___x_2648_);
lean_ctor_set(v___x_2650_, 1, v___x_2649_);
v___x_2651_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2651_, 0, v___x_2650_);
lean_ctor_set(v___x_2651_, 1, v___x_2641_);
{
struct lean_results_1 _res = l_Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1(v___x_2651_, v___y_2617_, v___y_2618_);
v___y_2652_ = _res.v0;
v___y_2653_ = _res.v1;
}
if (v___y_2653_ == 0)
{
lean_dec(v___y_2652_);
v___y_2556_ = v___y_2612_;
v___y_2557_ = v___y_2613_;
v___y_2558_ = v_env_2623_;
v___y_2559_ = v___y_2614_;
v___y_2560_ = v___y_2615_;
v___y_2561_ = v___y_2616_;
v___y_2562_ = v_val_2619_;
v___y_2563_ = v___y_2617_;
v___y_2564_ = v___y_2618_;
goto v___jp_2555_;
}
else
{
uint8_t v_tag_2654_; 
lean_dec_ref(v_env_2623_);
lean_dec_ref_known(v___y_2614_, 1);
lean_dec(v_val_2619_);
lean_dec(v___y_2616_);
lean_dec(v___y_2615_);
lean_dec(v___y_2613_);
lean_dec(v___y_2612_);
lean_dec(v_stx_2406_);
lean_dec(v_declName_2405_);
lean_dec(v___x_2402_);
lean_dec_ref(v___f_2400_);
v_tag_2654_ = 1;
struct lean_results_1 _res = {v___y_2652_, v_tag_2654_};
return _res;
}
}
}
else
{
lean_dec(v___x_2632_);
v___y_2556_ = v___y_2612_;
v___y_2557_ = v___y_2613_;
v___y_2558_ = v_env_2623_;
v___y_2559_ = v___y_2614_;
v___y_2560_ = v___y_2615_;
v___y_2561_ = v___y_2616_;
v___y_2562_ = v_val_2619_;
v___y_2563_ = v___y_2617_;
v___y_2564_ = v___y_2618_;
goto v___jp_2555_;
}
}
}
}
else
{
uint8_t v_tag_2726_; 
lean_dec_ref_known(v___y_2614_, 1);
lean_dec(v_val_2619_);
lean_dec(v___y_2616_);
lean_dec(v___y_2615_);
lean_dec(v___y_2613_);
lean_dec(v___y_2612_);
lean_dec(v_stx_2406_);
lean_dec(v_declName_2405_);
lean_dec_ref(v___x_2403_);
lean_dec(v___x_2402_);
lean_dec_ref(v___f_2400_);
v_tag_2726_ = 1;
struct lean_results_1 _res = {v___y_2620_, v_tag_2726_};
return _res;
}
}
else
{
lean_dec(v___y_2615_);
lean_dec(v_declName_2405_);
lean_dec_ref(v___x_2403_);
lean_dec(v___x_2402_);
lean_dec_ref(v___f_2400_);
v___y_2459_ = v___y_2612_;
v___y_2460_ = v___y_2613_;
v___y_2461_ = v___y_2614_;
v___y_2462_ = v___y_2616_;
v___y_2463_ = v___y_2617_;
v___y_2464_ = v___y_2618_;
goto v___jp_2458_;
}
}
v___jp_2727_:
{
lean_object* v___x_2735_; uint8_t v___x_2736_; 
lean_inc(v_declName_2405_);
v___x_2735_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2735_, 0, v_declName_2405_);
v___x_2736_ = l_instBEqOption_beq___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__8(v_a_2734_, v___x_2735_);
lean_dec_ref_known(v___x_2735_, 1);
if (v___x_2736_ == 0)
{
v___y_2612_ = v___y_2729_;
v___y_2613_ = v___y_2730_;
v___y_2614_ = v_a_2734_;
v___y_2615_ = v___y_2731_;
v___y_2616_ = v___y_2733_;
v___y_2617_ = v___y_2732_;
v___y_2618_ = v___y_2728_;
goto v___jp_2611_;
}
else
{
lean_object* v___x_2737_; lean_object* v___x_2738_; lean_object* v___x_2739_; lean_object* v___x_2740_; lean_object* v___x_2741_; lean_object* v___y_2742_; uint8_t v___y_2743_; uint8_t v_tag_2744_; 
lean_dec(v_a_2734_);
lean_dec(v___y_2733_);
lean_dec(v___y_2731_);
lean_dec(v___y_2730_);
lean_dec(v___y_2729_);
lean_dec(v_stx_2406_);
lean_dec_ref(v___x_2403_);
lean_dec(v___x_2402_);
lean_dec_ref(v___f_2400_);
v___x_2737_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__62_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__62_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__62_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2738_ = l_Lean_MessageData_ofConstName(v_declName_2405_, v___x_2511_);
v___x_2739_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2739_, 0, v___x_2737_);
lean_ctor_set(v___x_2739_, 1, v___x_2738_);
v___x_2740_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__64_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__64_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__64_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2741_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2741_, 0, v___x_2739_);
lean_ctor_set(v___x_2741_, 1, v___x_2740_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___redArg(v___x_2741_, v___y_2732_, v___y_2728_);
v___y_2742_ = _res.v0;
v___y_2743_ = _res.v1;
}
v_tag_2744_ = 1;
struct lean_results_1 _res = {v___y_2742_, v_tag_2744_};
return _res;
}
}
v___jp_2745_:
{
if (!lean_is_scalar(v___y_2748_))
{
lean_object* v_val_2753_; lean_object* v___x_2754_; lean_object* v___y_2755_; uint8_t v___y_2756_; 
v_val_2753_ = lean_ctor_get(v___y_2748_, 0);
v___x_2754_ = lean_box(0);
lean_inc(v_val_2753_);
{
struct lean_results_1 _res = l_Lean_Elab_realizeGlobalConstNoOverloadWithInfo(v_val_2753_, v___x_2754_, v___y_2750_, v___y_2751_);
v___y_2755_ = _res.v0;
v___y_2756_ = _res.v1;
}
if (v___y_2756_ == 0)
{
lean_object* v___x_2757_; 
v___x_2757_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2757_, 0, v___y_2755_);
v___y_2728_ = v___y_2751_;
v___y_2729_ = v_since_x3f_2749_;
v___y_2730_ = v___y_2746_;
v___y_2731_ = v___y_2747_;
v___y_2732_ = v___y_2750_;
v___y_2733_ = v___y_2748_;
v_a_2734_ = v___x_2757_;
goto v___jp_2727_;
}
else
{
uint8_t v_tag_2758_; 
lean_dec_ref_known(v___y_2748_, 1);
lean_dec(v_since_x3f_2749_);
lean_dec(v___y_2747_);
lean_dec(v___y_2746_);
lean_dec(v_stx_2406_);
lean_dec(v_declName_2405_);
lean_dec_ref(v___x_2403_);
lean_dec(v___x_2402_);
lean_dec_ref(v___f_2400_);
v_tag_2758_ = 1;
struct lean_results_1 _res = {v___y_2755_, v_tag_2758_};
return _res;
}
}
else
{
lean_object* v___x_2752_; 
v___x_2752_ = lean_box(0);
v___y_2728_ = v___y_2751_;
v___y_2729_ = v_since_x3f_2749_;
v___y_2730_ = v___y_2746_;
v___y_2731_ = v___y_2747_;
v___y_2732_ = v___y_2750_;
v___y_2733_ = v___y_2748_;
v_a_2734_ = v___x_2752_;
goto v___jp_2727_;
}
}
v___jp_2759_:
{
lean_object* v___x_2766_; lean_object* v___x_2767_; uint8_t v___x_2768_; 
v___x_2766_ = lean_unsigned_to_nat(4u);
v___x_2767_ = l_Lean_Syntax_getArg(v_stx_2406_, v___x_2766_);
v___x_2768_ = l_Lean_Syntax_isNone(v___x_2767_);
if (v___x_2768_ == 0)
{
lean_object* v___x_2769_; uint8_t v___x_2770_; 
v___x_2769_ = lean_unsigned_to_nat(5u);
lean_inc(v___x_2767_);
v___x_2770_ = l_Lean_Syntax_matchesNull(v___x_2767_, v___x_2769_);
if (v___x_2770_ == 0)
{
lean_object* v___x_2771_; 
lean_dec(v___x_2767_);
lean_dec(v_typeChanged_x3f_2763_);
lean_dec(v___y_2762_);
lean_dec(v___y_2760_);
lean_dec(v_stx_2406_);
lean_dec(v_declName_2405_);
lean_dec_ref(v___x_2403_);
lean_dec(v___x_2402_);
lean_dec_ref(v___f_2400_);
v___x_2771_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
return l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___redArg(v___x_2771_, v___y_2764_, v___y_2765_);
}
else
{
lean_object* v___x_2774_; lean_object* v___x_2775_; 
v___x_2774_ = l_Lean_Syntax_getArg(v___x_2767_, v___y_2761_);
lean_dec(v___x_2767_);
v___x_2775_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2775_, 0, v___x_2774_);
v___y_2746_ = v___y_2760_;
v___y_2747_ = v_typeChanged_x3f_2763_;
v___y_2748_ = v___y_2762_;
v_since_x3f_2749_ = v___x_2775_;
v___y_2750_ = v___y_2764_;
v___y_2751_ = v___y_2765_;
goto v___jp_2745_;
}
}
else
{
lean_object* v___x_2776_; 
lean_dec(v___x_2767_);
v___x_2776_ = lean_box(0);
v___y_2746_ = v___y_2760_;
v___y_2747_ = v_typeChanged_x3f_2763_;
v___y_2748_ = v___y_2762_;
v_since_x3f_2749_ = v___x_2776_;
v___y_2750_ = v___y_2764_;
v___y_2751_ = v___y_2765_;
goto v___jp_2745_;
}
}
v___jp_2777_:
{
lean_object* v___x_2782_; lean_object* v___x_2783_; uint8_t v___x_2784_; 
v___x_2782_ = lean_unsigned_to_nat(3u);
v___x_2783_ = l_Lean_Syntax_getArg(v_stx_2406_, v___x_2782_);
v___x_2784_ = l_Lean_Syntax_isNone(v___x_2783_);
if (v___x_2784_ == 0)
{
uint8_t v___x_2785_; 
lean_inc(v___x_2783_);
v___x_2785_ = l_Lean_Syntax_matchesNull(v___x_2783_, v___x_2516_);
if (v___x_2785_ == 0)
{
lean_object* v___x_2786_; 
lean_dec(v___x_2783_);
lean_dec(v_text_x3f_2779_);
lean_dec(v___y_2778_);
lean_dec(v_stx_2406_);
lean_dec(v_declName_2405_);
lean_dec_ref(v___x_2403_);
lean_dec(v___x_2402_);
lean_dec_ref(v___f_2400_);
v___x_2786_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
return l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___redArg(v___x_2786_, v___y_2780_, v___y_2781_);
}
else
{
lean_object* v___x_2789_; lean_object* v___x_2790_; 
v___x_2789_ = l_Lean_Syntax_getArg(v___x_2783_, v___x_2515_);
lean_dec(v___x_2783_);
v___x_2790_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2790_, 0, v___x_2789_);
v___y_2760_ = v_text_x3f_2779_;
v___y_2761_ = v___x_2782_;
v___y_2762_ = v___y_2778_;
v_typeChanged_x3f_2763_ = v___x_2790_;
v___y_2764_ = v___y_2780_;
v___y_2765_ = v___y_2781_;
goto v___jp_2759_;
}
}
else
{
lean_object* v___x_2791_; 
lean_dec(v___x_2783_);
v___x_2791_ = lean_box(0);
v___y_2760_ = v_text_x3f_2779_;
v___y_2761_ = v___x_2782_;
v___y_2762_ = v___y_2778_;
v_typeChanged_x3f_2763_ = v___x_2791_;
v___y_2764_ = v___y_2780_;
v___y_2765_ = v___y_2781_;
goto v___jp_2759_;
}
}
v___jp_2792_:
{
lean_object* v___x_2796_; lean_object* v___x_2797_; uint8_t v___x_2798_; 
v___x_2796_ = lean_unsigned_to_nat(2u);
v___x_2797_ = l_Lean_Syntax_getArg(v_stx_2406_, v___x_2796_);
v___x_2798_ = l_Lean_Syntax_isNone(v___x_2797_);
if (v___x_2798_ == 0)
{
uint8_t v___x_2799_; 
lean_inc(v___x_2797_);
v___x_2799_ = l_Lean_Syntax_matchesNull(v___x_2797_, v___x_2516_);
if (v___x_2799_ == 0)
{
lean_object* v___x_2800_; 
lean_dec(v___x_2797_);
lean_dec(v_id_x3f_2793_);
lean_dec(v_stx_2406_);
lean_dec(v_declName_2405_);
lean_dec_ref(v___x_2403_);
lean_dec(v___x_2402_);
lean_dec_ref(v___f_2400_);
v___x_2800_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
return l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___redArg(v___x_2800_, v___y_2794_, v___y_2795_);
}
else
{
lean_object* v___x_2803_; lean_object* v___x_2804_; 
v___x_2803_ = l_Lean_Syntax_getArg(v___x_2797_, v___x_2515_);
lean_dec(v___x_2797_);
v___x_2804_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2804_, 0, v___x_2803_);
v___y_2778_ = v_id_x3f_2793_;
v_text_x3f_2779_ = v___x_2804_;
v___y_2780_ = v___y_2794_;
v___y_2781_ = v___y_2795_;
goto v___jp_2777_;
}
}
else
{
lean_object* v___x_2805_; 
lean_dec(v___x_2797_);
v___x_2805_ = lean_box(0);
v___y_2778_ = v_id_x3f_2793_;
v_text_x3f_2779_ = v___x_2805_;
v___y_2780_ = v___y_2794_;
v___y_2781_ = v___y_2795_;
goto v___jp_2777_;
}
}
}
v___jp_2410_:
{
lean_object* v___x_2414_; uint8_t v_tag_2415_; 
v___x_2414_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2414_, 0, v___y_2412_);
lean_ctor_set(v___x_2414_, 1, v___y_2413_);
lean_ctor_set(v___x_2414_, 2, v___y_2411_);
v_tag_2415_ = 0;
struct lean_results_1 _res = {v___x_2414_, v_tag_2415_};
return _res;
}
v___jp_2416_:
{
if (!lean_is_scalar(v___y_2417_))
{
lean_dec(v_stx_2406_);
v___y_2411_ = v___y_2417_;
v___y_2412_ = v___y_2418_;
v___y_2413_ = v___y_2419_;
goto v___jp_2410_;
}
else
{
lean_object* v___y_2422_; uint8_t v___y_2423_; 
{
struct lean_results_1 _res = l_Lean_Linter_mkSinceHint(v_stx_2406_, v___y_2420_, v___y_2421_);
v___y_2422_ = _res.v0;
v___y_2423_ = _res.v1;
}
if (v___y_2423_ == 0)
{
lean_object* v___x_2424_; lean_object* v___x_2425_; lean_object* v___y_2426_; uint8_t v___y_2427_; 
v___x_2424_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__1_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__1_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__1_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2425_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2425_, 0, v___x_2424_);
lean_ctor_set(v___x_2425_, 1, v___y_2422_);
{
struct lean_results_1 _res = l_Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1(v___x_2425_, v___y_2420_, v___y_2421_);
v___y_2426_ = _res.v0;
v___y_2427_ = _res.v1;
}
if (v___y_2427_ == 0)
{
lean_dec(v___y_2426_);
v___y_2411_ = v___y_2417_;
v___y_2412_ = v___y_2418_;
v___y_2413_ = v___y_2419_;
goto v___jp_2410_;
}
else
{
uint8_t v_tag_2428_; 
lean_dec(v___y_2419_);
lean_dec(v___y_2418_);
v_tag_2428_ = 1;
struct lean_results_1 _res = {v___y_2426_, v_tag_2428_};
return _res;
}
}
else
{
uint8_t v_tag_2429_; 
lean_dec(v___y_2419_);
lean_dec(v___y_2418_);
v_tag_2429_ = 1;
struct lean_results_1 _res = {v___y_2422_, v_tag_2429_};
return _res;
}
}
}
v___jp_2430_:
{
if (!lean_is_scalar(v___y_2433_))
{
lean_dec_ref_known(v___y_2433_, 1);
v___y_2417_ = v___y_2436_;
v___y_2418_ = v___y_2431_;
v___y_2419_ = v___y_2435_;
v___y_2420_ = v___y_2432_;
v___y_2421_ = v___y_2434_;
goto v___jp_2416_;
}
else
{
if (!lean_is_scalar(v___y_2435_))
{
v___y_2417_ = v___y_2436_;
v___y_2418_ = v___y_2431_;
v___y_2419_ = v___y_2435_;
v___y_2420_ = v___y_2432_;
v___y_2421_ = v___y_2434_;
goto v___jp_2416_;
}
else
{
lean_object* v___x_2437_; lean_object* v___y_2438_; uint8_t v___y_2439_; 
v___x_2437_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__4_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
{
struct lean_results_1 _res = l_Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1(v___x_2437_, v___y_2432_, v___y_2434_);
v___y_2438_ = _res.v0;
v___y_2439_ = _res.v1;
}
if (v___y_2439_ == 0)
{
lean_dec(v___y_2438_);
v___y_2417_ = v___y_2436_;
v___y_2418_ = v___y_2431_;
v___y_2419_ = v___y_2435_;
v___y_2420_ = v___y_2432_;
v___y_2421_ = v___y_2434_;
goto v___jp_2416_;
}
else
{
uint8_t v_tag_2440_; 
lean_dec(v___y_2436_);
lean_dec(v___y_2431_);
lean_dec(v_stx_2406_);
v_tag_2440_ = 1;
struct lean_results_1 _res = {v___y_2438_, v_tag_2440_};
return _res;
}
}
}
}
v___jp_2441_:
{
if (!lean_is_scalar(v___y_2442_))
{
lean_object* v_val_2449_; lean_object* v___x_2451_; uint8_t v_isShared_2452_; uint8_t v_isSharedCheck_2457_; 
v_val_2449_ = lean_ctor_get(v___y_2442_, 0);
v_isSharedCheck_2457_ = !lean_is_exclusive(v___y_2442_);
if (v_isSharedCheck_2457_ == 0)
{
v___x_2451_ = v___y_2442_;
v_isShared_2452_ = v_isSharedCheck_2457_;
goto v_resetjp_2450_;
}
else
{
lean_inc(v_val_2449_);
lean_dec(v___y_2442_);
v___x_2451_ = lean_box(0);
v_isShared_2452_ = v_isSharedCheck_2457_;
goto v_resetjp_2450_;
}
v_resetjp_2450_:
{
lean_object* v___x_2453_; lean_object* v___x_2455_; 
v___x_2453_ = l_Lean_TSyntax_getString(v_val_2449_);
lean_dec(v_val_2449_);
if (v_isShared_2452_ == 0)
{
lean_ctor_set(v___x_2451_, 0, v___x_2453_);
v___x_2455_ = v___x_2451_;
goto v_reusejp_2454_;
}
else
{
lean_object* v_reuseFailAlloc_2456_; 
v_reuseFailAlloc_2456_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2456_, 0, v___x_2453_);
v___x_2455_ = v_reuseFailAlloc_2456_;
goto v_reusejp_2454_;
}
v_reusejp_2454_:
{
v___y_2431_ = v___y_2443_;
v___y_2432_ = v___y_2444_;
v___y_2433_ = v___y_2445_;
v___y_2434_ = v___y_2446_;
v___y_2435_ = v___y_2447_;
v___y_2436_ = v___x_2455_;
goto v___jp_2430_;
}
}
}
else
{
lean_object* v___x_2448_; 
v___x_2448_ = lean_box(0);
v___y_2431_ = v___y_2443_;
v___y_2432_ = v___y_2444_;
v___y_2433_ = v___y_2445_;
v___y_2434_ = v___y_2446_;
v___y_2435_ = v___y_2447_;
v___y_2436_ = v___x_2448_;
goto v___jp_2430_;
}
}
v___jp_2458_:
{
if (!lean_is_scalar(v___y_2460_))
{
lean_object* v_val_2466_; lean_object* v___x_2468_; uint8_t v_isShared_2469_; uint8_t v_isSharedCheck_2474_; 
v_val_2466_ = lean_ctor_get(v___y_2460_, 0);
v_isSharedCheck_2474_ = !lean_is_exclusive(v___y_2460_);
if (v_isSharedCheck_2474_ == 0)
{
v___x_2468_ = v___y_2460_;
v_isShared_2469_ = v_isSharedCheck_2474_;
goto v_resetjp_2467_;
}
else
{
lean_inc(v_val_2466_);
lean_dec(v___y_2460_);
v___x_2468_ = lean_box(0);
v_isShared_2469_ = v_isSharedCheck_2474_;
goto v_resetjp_2467_;
}
v_resetjp_2467_:
{
lean_object* v___x_2470_; lean_object* v___x_2472_; 
v___x_2470_ = l_Lean_TSyntax_getString(v_val_2466_);
lean_dec(v_val_2466_);
if (v_isShared_2469_ == 0)
{
lean_ctor_set(v___x_2468_, 0, v___x_2470_);
v___x_2472_ = v___x_2468_;
goto v_reusejp_2471_;
}
else
{
lean_object* v_reuseFailAlloc_2473_; 
v_reuseFailAlloc_2473_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2473_, 0, v___x_2470_);
v___x_2472_ = v_reuseFailAlloc_2473_;
goto v_reusejp_2471_;
}
v_reusejp_2471_:
{
v___y_2442_ = v___y_2459_;
v___y_2443_ = v___y_2461_;
v___y_2444_ = v___y_2463_;
v___y_2445_ = v___y_2462_;
v___y_2446_ = v___y_2464_;
v___y_2447_ = v___x_2472_;
goto v___jp_2441_;
}
}
}
else
{
lean_object* v___x_2465_; 
v___x_2465_ = lean_box(0);
v___y_2442_ = v___y_2459_;
v___y_2443_ = v___y_2461_;
v___y_2444_ = v___y_2463_;
v___y_2445_ = v___y_2462_;
v___y_2446_ = v___y_2464_;
v___y_2447_ = v___x_2465_;
goto v___jp_2441_;
}
}
v___jp_2475_:
{
lean_object* v_type_2485_; lean_object* v_type_2486_; lean_object* v___x_2487_; lean_object* v___x_2488_; lean_object* v___x_2489_; lean_object* v___x_2490_; lean_object* v___x_2491_; lean_object* v___x_2492_; lean_object* v___x_2493_; lean_object* v___x_2494_; lean_object* v___x_2495_; lean_object* v___x_2496_; lean_object* v___y_2497_; uint8_t v___y_2498_; 
v_type_2485_ = lean_ctor_get(v___y_2477_, 2);
lean_inc_ref(v_type_2485_);
lean_dec_ref(v___y_2477_);
v_type_2486_ = lean_ctor_get(v___y_2478_, 2);
lean_inc_ref(v_type_2486_);
lean_dec_ref(v___y_2478_);
v___x_2487_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__6_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__6_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__6_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2488_ = l_Lean_indentExpr(v_type_2485_);
v___x_2489_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2489_, 0, v___x_2487_);
lean_ctor_set(v___x_2489_, 1, v___x_2488_);
v___x_2490_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__8_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__8_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__8_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2491_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2491_, 0, v___x_2489_);
lean_ctor_set(v___x_2491_, 1, v___x_2490_);
v___x_2492_ = l_Lean_indentExpr(v_type_2486_);
v___x_2493_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2493_, 0, v___x_2491_);
lean_ctor_set(v___x_2493_, 1, v___x_2492_);
v___x_2494_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__10_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__10_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__10_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2495_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2495_, 0, v___x_2493_);
lean_ctor_set(v___x_2495_, 1, v___x_2494_);
v___x_2496_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2496_, 0, v___x_2495_);
lean_ctor_set(v___x_2496_, 1, v_hint_2482_);
{
struct lean_results_1 _res = l_Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1(v___x_2496_, v___y_2483_, v___y_2484_);
v___y_2497_ = _res.v0;
v___y_2498_ = _res.v1;
}
if (v___y_2498_ == 0)
{
lean_dec(v___y_2497_);
v___y_2459_ = v___y_2476_;
v___y_2460_ = v___y_2479_;
v___y_2461_ = v___y_2480_;
v___y_2462_ = v___y_2481_;
v___y_2463_ = v___y_2483_;
v___y_2464_ = v___y_2484_;
goto v___jp_2458_;
}
else
{
uint8_t v_tag_2499_; 
lean_dec(v___y_2481_);
lean_dec(v___y_2480_);
lean_dec(v___y_2479_);
lean_dec(v___y_2476_);
lean_dec(v_stx_2406_);
v_tag_2499_ = 1;
struct lean_results_1 _res = {v___y_2497_, v_tag_2499_};
return _res;
}
}
v___jp_2500_:
{
lean_object* v___x_2509_; 
v___x_2509_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__14_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__14_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__14_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___y_2476_ = v___y_2502_;
v___y_2477_ = v___y_2501_;
v___y_2478_ = v___y_2503_;
v___y_2479_ = v___y_2504_;
v___y_2480_ = v___y_2506_;
v___y_2481_ = v___y_2508_;
v_hint_2482_ = v___x_2509_;
v___y_2483_ = v___y_2505_;
v___y_2484_ = v___y_2507_;
goto v___jp_2475_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2____boxed(lean_object* v___x_2815_, lean_object* v___x_2816_, lean_object* v___f_2817_, lean_object* v___x_2818_, lean_object* v___x_2819_, lean_object* v___x_2820_, lean_object* v_a_2821_, lean_object* v_declName_2822_, lean_object* v_stx_2823_, lean_object* v___y_2824_, lean_object* v___y_2825_, lean_object* v___y_2826_){
_start:
{
uint8_t v___x_40766__boxed_2827_; lean_object* v_res_2828_; 
v___x_40766__boxed_2827_ = lean_unbox(v___x_2818_);
{
struct lean_results_1 _res = l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(v___x_2815_, v___x_2816_, v___f_2817_, v___x_40766__boxed_2827_, v___x_2819_, v___x_2820_, v_a_2821_, v_declName_2822_, v_stx_2823_, v___y_2824_, v___y_2825_);
v_res_2828_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2828_, 0, _res.v0);
}
lean_dec(v___y_2825_);
lean_dec_ref(v___y_2824_);
lean_dec_ref(v_a_2821_);
return v_res_2828_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_2846_; lean_object* v___f_2847_; lean_object* v___f_2848_; lean_object* v___x_2849_; lean_object* v___x_2850_; lean_object* v___x_2851_; lean_object* v___x_2852_; uint8_t v___x_2853_; lean_object* v___y_2854_; uint8_t v___y_2855_; 
v___f_2846_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___f_2847_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___f_2848_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__2_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2849_ = lean_box(1);
v___x_2850_ = ((lean_object*)(l_Lean_Linter_instInhabitedDeprecationEntry_default));
v___x_2851_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__5_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4_));
v___x_2852_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2853_ = 0;
{
struct lean_results_1 _res = l_Lean_registerParametricAttributeExt___redArg(v___x_2852_, v___x_2853_, v___f_2846_, v___x_2853_);
v___y_2854_ = _res.v0;
v___y_2855_ = _res.v1;
}
if (v___y_2855_ == 0)
{
lean_object* v___x_2856_; lean_object* v___x_2857_; lean_object* v___f_2858_; lean_object* v___x_2859_; lean_object* v___x_2860_; 
v___x_2856_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4_));
v___x_2857_ = lean_box(v___x_2853_);
lean_inc(v___y_2854_);
v___f_2858_ = lean_alloc_closure((void*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2____boxed), 12, 7);
lean_closure_set(v___f_2858_, 0, v___x_2851_);
lean_closure_set(v___f_2858_, 1, v___x_2856_);
lean_closure_set(v___f_2858_, 2, v___f_2847_);
lean_closure_set(v___f_2858_, 3, v___x_2857_);
lean_closure_set(v___f_2858_, 4, v___x_2849_);
lean_closure_set(v___f_2858_, 5, v___x_2850_);
lean_closure_set(v___f_2858_, 6, v___y_2854_);
v___x_2859_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2860_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_2860_, 0, v___x_2859_);
lean_ctor_set(v___x_2860_, 1, v___f_2858_);
lean_ctor_set(v___x_2860_, 2, v___f_2848_);
lean_ctor_set(v___x_2860_, 3, v___f_2846_);
lean_ctor_set_uint8(v___x_2860_, sizeof(void*)*4, v___x_2853_);
return l_Lean_registerParametricAttributeForExt___redArg(v___x_2860_, v___y_2854_);
}
else
{
uint8_t v_tag_2863_; 
v_tag_2863_ = 1;
struct lean_results_1 _res = {v___y_2854_, v_tag_2863_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2____boxed(lean_object* v_a_2864_){
_start:
{
lean_object* v_res_2865_; 
{
struct lean_results_1 _res = l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_();
v_res_2865_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2865_, 0, _res.v0);
}
return v_res_2865_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0(lean_object* v_00_u03b1_2866_, lean_object* v_msg_2867_, lean_object* v___y_2868_, lean_object* v___y_2869_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___redArg(v_msg_2867_, v___y_2868_, v___y_2869_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___boxed(lean_object* v_00_u03b1_2873_, lean_object* v_msg_2874_, lean_object* v___y_2875_, lean_object* v___y_2876_, lean_object* v___y_2877_){
_start:
{
lean_object* v_res_2878_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0(v_00_u03b1_2873_, v_msg_2874_, v___y_2875_, v___y_2876_);
v_res_2878_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2878_, 0, _res.v0);
}
lean_dec(v___y_2876_);
lean_dec_ref(v___y_2875_);
return v_res_2878_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8(lean_object* v_00_u03b2_2879_){
_start:
{
lean_object* v___x_2880_; 
v___x_2880_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
return v___x_2880_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3___redArg(){
_start:
{
lean_object* v___x_2882_; 
v___x_2882_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
return v___x_2882_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3___redArg___boxed(lean_object* v___dummy_2883_){
_start:
{
lean_object* v_res_2884_; 
v_res_2884_ = l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3___redArg();
return v_res_2884_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3(lean_object* v_00_u03b2_2885_){
_start:
{
lean_object* v___x_2886_; 
v___x_2886_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
return v___x_2886_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11(lean_object* v_o_2887_, lean_object* v___y_2888_, lean_object* v___y_2889_){
_start:
{
return l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11___redArg(v_o_2887_, v___y_2889_);
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11___boxed(lean_object* v_o_2893_, lean_object* v___y_2894_, lean_object* v___y_2895_, lean_object* v___y_2896_){
_start:
{
lean_object* v_res_2897_; 
{
struct lean_results_1 _res = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11(v_o_2893_, v___y_2894_, v___y_2895_);
v_res_2897_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2897_, 0, _res.v0);
}
lean_dec(v___y_2895_);
lean_dec_ref(v___y_2894_);
return v_res_2897_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6(lean_object* v_00_u03b2_2898_, lean_object* v_m_2899_, lean_object* v_a_2900_){
_start:
{
lean_object* v___x_2901_; 
v___x_2901_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6___redArg(v_m_2899_, v_a_2900_);
return v___x_2901_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6___boxed(lean_object* v_00_u03b2_2902_, lean_object* v_m_2903_, lean_object* v_a_2904_){
_start:
{
lean_object* v_res_2905_; 
v_res_2905_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6(v_00_u03b2_2902_, v_m_2903_, v_a_2904_);
lean_dec(v_a_2904_);
lean_dec_ref(v_m_2903_);
return v_res_2905_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9(lean_object* v_00_u03b2_2906_, lean_object* v_x_2907_, lean_object* v_x_2908_){
_start:
{
uint8_t v___x_2909_; 
v___x_2909_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9___redArg(v_x_2907_, v_x_2908_);
return v___x_2909_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9___boxed(lean_object* v_00_u03b2_2910_, lean_object* v_x_2911_, lean_object* v_x_2912_){
_start:
{
uint8_t v_res_2913_; lean_object* v_r_2914_; 
v_res_2913_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9(v_00_u03b2_2910_, v_x_2911_, v_x_2912_);
lean_dec_ref(v_x_2912_);
lean_dec_ref(v_x_2911_);
v_r_2914_ = lean_box(v_res_2913_);
return v_r_2914_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6_spec__13(lean_object* v_00_u03b2_2915_, lean_object* v_a_2916_, lean_object* v_x_2917_){
_start:
{
lean_object* v___x_2918_; 
v___x_2918_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6_spec__13___redArg(v_a_2916_, v_x_2917_);
return v___x_2918_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6_spec__13___boxed(lean_object* v_00_u03b2_2919_, lean_object* v_a_2920_, lean_object* v_x_2921_){
_start:
{
lean_object* v_res_2922_; 
v_res_2922_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6_spec__13(v_00_u03b2_2919_, v_a_2920_, v_x_2921_);
lean_dec(v_x_2921_);
lean_dec(v_a_2920_);
return v_res_2922_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15(lean_object* v_00_u03b2_2923_, lean_object* v_x_2924_, size_t v_x_2925_, lean_object* v_x_2926_){
_start:
{
uint8_t v___x_2927_; 
v___x_2927_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15___redArg(v_x_2924_, v_x_2925_, v_x_2926_);
return v___x_2927_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15___boxed(lean_object* v_00_u03b2_2928_, lean_object* v_x_2929_, lean_object* v_x_2930_, lean_object* v_x_2931_){
_start:
{
size_t v_x_41851__boxed_2932_; uint8_t v_res_2933_; lean_object* v_r_2934_; 
v_x_41851__boxed_2932_ = lean_unbox_usize(v_x_2930_);
lean_dec(v_x_2930_);
v_res_2933_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15(v_00_u03b2_2928_, v_x_2929_, v_x_41851__boxed_2932_, v_x_2931_);
lean_dec_ref(v_x_2931_);
lean_dec_ref(v_x_2929_);
v_r_2934_ = lean_box(v_res_2933_);
return v_r_2934_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__22(lean_object* v_00_u03b4_2935_, lean_object* v_t_2936_, lean_object* v_k_2937_){
_start:
{
lean_object* v___x_2938_; 
v___x_2938_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__22___redArg(v_t_2936_, v_k_2937_);
return v___x_2938_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__22___boxed(lean_object* v_00_u03b4_2939_, lean_object* v_t_2940_, lean_object* v_k_2941_){
_start:
{
lean_object* v_res_2942_; 
v_res_2942_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__22(v_00_u03b4_2939_, v_t_2940_, v_k_2941_);
lean_dec(v_k_2941_);
lean_dec(v_t_2940_);
return v_res_2942_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22_spec__28(lean_object* v_n_u2080_2943_, lean_object* v_filter_2944_, lean_object* v_view_x3f_2945_, lean_object* v_inst_2946_, lean_object* v_R_2947_, lean_object* v_a_2948_, lean_object* v_b_2949_, lean_object* v_c_2950_, lean_object* v___y_2951_, lean_object* v___y_2952_, lean_object* v___y_2953_, lean_object* v___y_2954_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22_spec__28___redArg(v_n_u2080_2943_, v_filter_2944_, v_view_x3f_2945_, v_a_2948_, v_b_2949_, v___y_2951_, v___y_2952_, v___y_2953_, v___y_2954_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22_spec__28___boxed(lean_object* v_n_u2080_2958_, lean_object* v_filter_2959_, lean_object* v_view_x3f_2960_, lean_object* v_inst_2961_, lean_object* v_R_2962_, lean_object* v_a_2963_, lean_object* v_b_2964_, lean_object* v_c_2965_, lean_object* v___y_2966_, lean_object* v___y_2967_, lean_object* v___y_2968_, lean_object* v___y_2969_, lean_object* v___y_2970_){
_start:
{
lean_object* v_res_2971_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22_spec__28(v_n_u2080_2958_, v_filter_2959_, v_view_x3f_2960_, v_inst_2961_, v_R_2962_, v_a_2963_, v_b_2964_, v_c_2965_, v___y_2966_, v___y_2967_, v___y_2968_, v___y_2969_);
v_res_2971_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2971_, 0, _res.v0);
}
lean_dec(v___y_2969_);
lean_dec_ref(v___y_2968_);
lean_dec(v___y_2967_);
lean_dec_ref(v___y_2966_);
lean_dec(v_n_u2080_2958_);
return v_res_2971_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15_spec__20(lean_object* v_00_u03b2_2972_, lean_object* v_keys_2973_, lean_object* v_vals_2974_, lean_object* v_heq_2975_, lean_object* v_k_2976_, uint8_t v_miss_2977_, size_t v_i_2978_){
_start:
{
uint8_t v___x_2979_; 
v___x_2979_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15_spec__20___redArg(v_keys_2973_, v_k_2976_, v_miss_2977_, v_i_2978_);
return v___x_2979_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15_spec__20___boxed(lean_object* v_00_u03b2_2980_, lean_object* v_keys_2981_, lean_object* v_vals_2982_, lean_object* v_heq_2983_, lean_object* v_k_2984_, lean_object* v_miss_2985_, lean_object* v_i_2986_){
_start:
{
uint8_t v_miss_boxed_2987_; size_t v_i_boxed_2988_; uint8_t v_res_2989_; lean_object* v_r_2990_; 
v_miss_boxed_2987_ = lean_unbox(v_miss_2985_);
v_i_boxed_2988_ = lean_unbox_usize(v_i_2986_);
lean_dec(v_i_2986_);
v_res_2989_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15_spec__20(v_00_u03b2_2980_, v_keys_2981_, v_vals_2982_, v_heq_2983_, v_k_2984_, v_miss_boxed_2987_, v_i_boxed_2988_);
lean_dec_ref(v_k_2984_);
lean_dec_ref(v_vals_2982_);
lean_dec_ref(v_keys_2981_);
v_r_2990_ = lean_box(v_res_2989_);
return v_r_2990_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__26(lean_object* v_givenName_2991_, lean_object* v_auxDeclToFullName_2992_, lean_object* v___x_2993_, lean_object* v_givenNameView_2994_, lean_object* v_as_2995_, lean_object* v_i_2996_, lean_object* v_a_2997_){
_start:
{
lean_object* v___x_2998_; 
v___x_2998_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__26___redArg(v_givenName_2991_, v_auxDeclToFullName_2992_, v___x_2993_, v_givenNameView_2994_, v_as_2995_, v_i_2996_);
return v___x_2998_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__26___boxed(lean_object* v_givenName_2999_, lean_object* v_auxDeclToFullName_3000_, lean_object* v___x_3001_, lean_object* v_givenNameView_3002_, lean_object* v_as_3003_, lean_object* v_i_3004_, lean_object* v_a_3005_){
_start:
{
lean_object* v_res_3006_; 
v_res_3006_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__26(v_givenName_2999_, v_auxDeclToFullName_3000_, v___x_3001_, v_givenNameView_3002_, v_as_3003_, v_i_3004_, v_a_3005_);
lean_dec_ref(v_as_3003_);
lean_dec(v_auxDeclToFullName_3000_);
lean_dec(v_givenName_2999_);
return v_res_3006_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__29(lean_object* v_localDecl_x3f_3007_, lean_object* v_givenName_3008_, lean_object* v_as_3009_, lean_object* v_i_3010_, lean_object* v_a_3011_){
_start:
{
lean_object* v___x_3012_; 
v___x_3012_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__29___redArg(v_localDecl_x3f_3007_, v_givenName_3008_, v_as_3009_, v_i_3010_);
return v___x_3012_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__29___boxed(lean_object* v_localDecl_x3f_3013_, lean_object* v_givenName_3014_, lean_object* v_as_3015_, lean_object* v_i_3016_, lean_object* v_a_3017_){
_start:
{
lean_object* v_res_3018_; 
v_res_3018_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__29(v_localDecl_x3f_3013_, v_givenName_3014_, v_as_3015_, v_i_3016_, v_a_3017_);
lean_dec_ref(v_as_3015_);
lean_dec(v_givenName_3014_);
lean_dec(v_localDecl_x3f_3013_);
return v_res_3018_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__27_spec__32(lean_object* v_givenName_3019_, lean_object* v_auxDeclToFullName_3020_, lean_object* v___x_3021_, lean_object* v_givenNameView_3022_, lean_object* v_as_3023_, lean_object* v_i_3024_, lean_object* v_a_3025_){
_start:
{
lean_object* v___x_3026_; 
v___x_3026_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__27_spec__32___redArg(v_givenName_3019_, v_auxDeclToFullName_3020_, v___x_3021_, v_givenNameView_3022_, v_as_3023_, v_i_3024_);
return v___x_3026_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__27_spec__32___boxed(lean_object* v_givenName_3027_, lean_object* v_auxDeclToFullName_3028_, lean_object* v___x_3029_, lean_object* v_givenNameView_3030_, lean_object* v_as_3031_, lean_object* v_i_3032_, lean_object* v_a_3033_){
_start:
{
lean_object* v_res_3034_; 
v_res_3034_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__27_spec__32(v_givenName_3027_, v_auxDeclToFullName_3028_, v___x_3029_, v_givenNameView_3030_, v_as_3031_, v_i_3032_, v_a_3033_);
lean_dec_ref(v_as_3031_);
lean_dec(v_auxDeclToFullName_3028_);
lean_dec(v_givenName_3027_);
return v_res_3034_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__30_spec__36(lean_object* v_localDecl_x3f_3035_, lean_object* v_givenName_3036_, lean_object* v_as_3037_, lean_object* v_i_3038_, lean_object* v_a_3039_){
_start:
{
lean_object* v___x_3040_; 
v___x_3040_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__30_spec__36___redArg(v_localDecl_x3f_3035_, v_givenName_3036_, v_as_3037_, v_i_3038_);
return v___x_3040_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__30_spec__36___boxed(lean_object* v_localDecl_x3f_3041_, lean_object* v_givenName_3042_, lean_object* v_as_3043_, lean_object* v_i_3044_, lean_object* v_a_3045_){
_start:
{
lean_object* v_res_3046_; 
v_res_3046_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__30_spec__36(v_localDecl_x3f_3041_, v_givenName_3042_, v_as_3043_, v_i_3044_, v_a_3045_);
lean_dec_ref(v_as_3043_);
lean_dec(v_givenName_3042_);
lean_dec(v_localDecl_x3f_3041_);
return v_res_3046_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__45(lean_object* v_opt_3047_, lean_object* v___y_3048_, lean_object* v___y_3049_, lean_object* v___y_3050_, lean_object* v___y_3051_){
_start:
{
return l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__45___redArg(v_opt_3047_, v___y_3050_);
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__45___boxed(lean_object* v_opt_3055_, lean_object* v___y_3056_, lean_object* v___y_3057_, lean_object* v___y_3058_, lean_object* v___y_3059_, lean_object* v___y_3060_){
_start:
{
lean_object* v_res_3061_; 
{
struct lean_results_1 _res = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__45(v_opt_3055_, v___y_3056_, v___y_3057_, v___y_3058_, v___y_3059_);
v_res_3061_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3061_, 0, _res.v0);
}
lean_dec(v___y_3059_);
lean_dec_ref(v___y_3058_);
lean_dec(v___y_3057_);
lean_dec_ref(v___y_3056_);
lean_dec_ref(v_opt_3055_);
return v_res_3061_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__42(lean_object* v_opt_3062_, lean_object* v___y_3063_, lean_object* v___y_3064_, lean_object* v___y_3065_, lean_object* v___y_3066_){
_start:
{
return l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__42___redArg(v_opt_3062_, v___y_3065_);
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__42___boxed(lean_object* v_opt_3070_, lean_object* v___y_3071_, lean_object* v___y_3072_, lean_object* v___y_3073_, lean_object* v___y_3074_, lean_object* v___y_3075_){
_start:
{
lean_object* v_res_3076_; 
{
struct lean_results_1 _res = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__42(v_opt_3070_, v___y_3071_, v___y_3072_, v___y_3073_, v___y_3074_);
v_res_3076_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3076_, 0, _res.v0);
}
lean_dec(v___y_3074_);
lean_dec_ref(v___y_3073_);
lean_dec(v___y_3072_);
lean_dec_ref(v___y_3071_);
lean_dec_ref(v_opt_3070_);
return v_res_3076_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_setDeprecated___redArg___lam__0(lean_object* v_declName_3077_, lean_object* v_entry_3078_, lean_object* v_inst_3079_, lean_object* v_inst_3080_, lean_object* v_inst_3081_, lean_object* v_env_3082_){
_start:
{
lean_object* v___x_3083_; lean_object* v___y_3084_; uint8_t v___y_3085_; 
v___x_3083_ = l_Lean_Linter_deprecatedAttr;
{
struct lean_results_1 _res = l_Lean_ParametricAttribute_setParam___redArg(v___x_3083_, v_env_3082_, v_declName_3077_, v_entry_3078_);
v___y_3084_ = _res.v0;
v___y_3085_ = _res.v1;
}
if (v___y_3085_ == 0)
{
lean_object* v___x_3086_; lean_object* v___x_3087_; lean_object* v___x_3088_; 
lean_dec_ref(v_inst_3081_);
v___x_3086_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3086_, 0, v___y_3084_);
v___x_3087_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3087_, 0, v___x_3086_);
v___x_3088_ = l_Lean_throwError___redArg(v_inst_3079_, v_inst_3080_, v___x_3087_);
return v___x_3088_;
}
else
{
lean_object* v___x_3089_; 
lean_dec_ref(v_inst_3080_);
lean_dec_ref(v_inst_3079_);
v___x_3089_ = l_Lean_setEnv___redArg(v_inst_3081_, v___y_3084_);
return v___x_3089_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_setDeprecated___redArg(lean_object* v_inst_3090_, lean_object* v_inst_3091_, lean_object* v_inst_3092_, lean_object* v_declName_3093_, lean_object* v_entry_3094_){
_start:
{
lean_object* v_toBind_3095_; lean_object* v_getEnv_3096_; lean_object* v___f_3097_; lean_object* v___x_3098_; 
v_toBind_3095_ = lean_ctor_get(v_inst_3090_, 1);
lean_inc(v_toBind_3095_);
v_getEnv_3096_ = lean_ctor_get(v_inst_3091_, 0);
lean_inc(v_getEnv_3096_);
v___f_3097_ = lean_alloc_closure((void*)(l_Lean_Linter_setDeprecated___redArg___lam__0), 6, 5);
lean_closure_set(v___f_3097_, 0, v_declName_3093_);
lean_closure_set(v___f_3097_, 1, v_entry_3094_);
lean_closure_set(v___f_3097_, 2, v_inst_3090_);
lean_closure_set(v___f_3097_, 3, v_inst_3092_);
lean_closure_set(v___f_3097_, 4, v_inst_3091_);
v___x_3098_ = lean_apply_4(v_toBind_3095_, lean_box(0), lean_box(0), v_getEnv_3096_, v___f_3097_);
return v___x_3098_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_setDeprecated(lean_object* v_m_3099_, lean_object* v_inst_3100_, lean_object* v_inst_3101_, lean_object* v_inst_3102_, lean_object* v_declName_3103_, lean_object* v_entry_3104_){
_start:
{
lean_object* v___x_3105_; 
v___x_3105_ = l_Lean_Linter_setDeprecated___redArg(v_inst_3100_, v_inst_3101_, v_inst_3102_, v_declName_3103_, v_entry_3104_);
return v___x_3105_;
}
}
LEAN_EXPORT uint8_t l_Lean_Linter_isDeprecated(lean_object* v_env_3106_, lean_object* v_declName_3107_){
_start:
{
lean_object* v___x_3108_; lean_object* v___x_3109_; lean_object* v___x_3110_; lean_object* v___x_3111_; 
v___x_3108_ = ((lean_object*)(l_Lean_Linter_instInhabitedDeprecationEntry_default));
v___x_3109_ = l_Lean_Linter_deprecatedAttr;
v___x_3110_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_3106_, v_declName_3107_);
v___x_3111_ = l_Lean_ParametricAttribute_getParam_x3f___redArg(v___x_3108_, v___x_3109_, v_env_3106_, v_declName_3107_, v___x_3110_);
lean_dec(v___x_3110_);
if (!lean_is_scalar(v___x_3111_))
{
uint8_t v___x_3113_; 
lean_dec_ref_known(v___x_3111_, 1);
v___x_3113_ = 1;
return v___x_3113_;
}
else
{
uint8_t v___x_3112_; 
v___x_3112_ = 0;
return v___x_3112_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_isDeprecated___boxed(lean_object* v_env_3114_, lean_object* v_declName_3115_){
_start:
{
uint8_t v_res_3116_; lean_object* v_r_3117_; 
v_res_3116_ = l_Lean_Linter_isDeprecated(v_env_3114_, v_declName_3115_);
lean_dec_ref(v_env_3114_);
v_r_3117_ = lean_box(v_res_3116_);
return v_r_3117_;
}
}
LEAN_EXPORT uint8_t l_Lean_MessageData_isDeprecationWarning___lam__0(lean_object* v_x_3118_){
_start:
{
lean_object* v___x_3119_; uint8_t v___x_3120_; 
v___x_3119_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_3120_ = lean_name_eq(v_x_3118_, v___x_3119_);
return v___x_3120_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_isDeprecationWarning___lam__0___boxed(lean_object* v_x_3121_){
_start:
{
uint8_t v_res_3122_; lean_object* v_r_3123_; 
v_res_3122_ = l_Lean_MessageData_isDeprecationWarning___lam__0(v_x_3121_);
lean_dec(v_x_3121_);
v_r_3123_ = lean_box(v_res_3122_);
return v_r_3123_;
}
}
LEAN_EXPORT uint8_t l_Lean_MessageData_isDeprecationWarning(lean_object* v_msg_3125_){
_start:
{
lean_object* v___f_3126_; uint8_t v___x_3127_; 
v___f_3126_ = ((lean_object*)(l_Lean_MessageData_isDeprecationWarning___closed__0));
v___x_3127_ = l_Lean_MessageData_hasTag(v___f_3126_, v_msg_3125_);
return v___x_3127_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_isDeprecationWarning___boxed(lean_object* v_msg_3128_){
_start:
{
uint8_t v_res_3129_; lean_object* v_r_3130_; 
v_res_3129_ = l_Lean_MessageData_isDeprecationWarning(v_msg_3128_);
v_r_3130_ = lean_box(v_res_3129_);
return v_r_3130_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_getDeprecatedNewName(lean_object* v_env_3131_, lean_object* v_declName_3132_){
_start:
{
lean_object* v___x_3133_; lean_object* v___x_3134_; lean_object* v___x_3135_; lean_object* v___x_3136_; 
v___x_3133_ = ((lean_object*)(l_Lean_Linter_instInhabitedDeprecationEntry_default));
v___x_3134_ = l_Lean_Linter_deprecatedAttr;
v___x_3135_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_3131_, v_declName_3132_);
v___x_3136_ = l_Lean_ParametricAttribute_getParam_x3f___redArg(v___x_3133_, v___x_3134_, v_env_3131_, v_declName_3132_, v___x_3135_);
lean_dec(v___x_3135_);
if (!lean_is_scalar(v___x_3136_))
{
lean_object* v_val_3138_; lean_object* v_newName_x3f_3139_; 
v_val_3138_ = lean_ctor_get(v___x_3136_, 0);
lean_inc(v_val_3138_);
lean_dec_ref_known(v___x_3136_, 1);
v_newName_x3f_3139_ = lean_ctor_get(v_val_3138_, 0);
lean_inc(v_newName_x3f_3139_);
lean_dec(v_val_3138_);
return v_newName_x3f_3139_;
}
else
{
lean_object* v___x_3137_; 
v___x_3137_ = lean_box(0);
return v___x_3137_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_getDeprecatedNewName___boxed(lean_object* v_env_3140_, lean_object* v_declName_3141_){
_start:
{
lean_object* v_res_3142_; 
v_res_3142_ = l_Lean_Linter_getDeprecatedNewName(v_env_3140_, v_declName_3141_);
lean_dec_ref(v_env_3140_);
return v_res_3142_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_ctorIdx___impl(lean_object* v_x_3143_){
_start:
{
lean_object* v___x_3144_; 
v___x_3144_ = lean_obj_tag_nat(v_x_3143_);
return v___x_3144_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_ctorIdx___impl___boxed(lean_object* v_x_3145_){
_start:
{
lean_object* v_res_3146_; 
v_res_3146_ = l_Lean_Linter_DeprecationHint_ctorIdx___impl(v_x_3145_);
lean_dec(v_x_3145_);
return v_res_3146_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_ctorElim___redArg(lean_object* v_t_3147_, lean_object* v_k_3148_){
_start:
{
if (lean_obj_tag(v_t_3147_) == 2)
{
lean_object* v_mk_3149_; lean_object* v___x_3150_; 
v_mk_3149_ = lean_ctor_get(v_t_3147_, 0);
lean_inc_ref(v_mk_3149_);
lean_dec_ref_known(v_t_3147_, 1);
v___x_3150_ = lean_apply_1(v_k_3148_, v_mk_3149_);
return v___x_3150_;
}
else
{
lean_dec(v_t_3147_);
return v_k_3148_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_ctorElim(lean_object* v_motive_3151_, lean_object* v_ctorIdx_3152_, lean_object* v_t_3153_, lean_object* v_h_3154_, lean_object* v_k_3155_){
_start:
{
lean_object* v___x_3156_; 
v___x_3156_ = l_Lean_Linter_DeprecationHint_ctorElim___redArg(v_t_3153_, v_k_3155_);
return v___x_3156_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_ctorElim___boxed(lean_object* v_motive_3157_, lean_object* v_ctorIdx_3158_, lean_object* v_t_3159_, lean_object* v_h_3160_, lean_object* v_k_3161_){
_start:
{
lean_object* v_res_3162_; 
v_res_3162_ = l_Lean_Linter_DeprecationHint_ctorElim(v_motive_3157_, v_ctorIdx_3158_, v_t_3159_, v_h_3160_, v_k_3161_);
lean_dec(v_ctorIdx_3158_);
return v_res_3162_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_none_elim___redArg(lean_object* v_t_3163_, lean_object* v_none_3164_){
_start:
{
lean_object* v___x_3165_; 
v___x_3165_ = l_Lean_Linter_DeprecationHint_ctorElim___redArg(v_t_3163_, v_none_3164_);
return v___x_3165_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_none_elim(lean_object* v_motive_3166_, lean_object* v_t_3167_, lean_object* v_h_3168_, lean_object* v_none_3169_){
_start:
{
lean_object* v___x_3170_; 
v___x_3170_ = l_Lean_Linter_DeprecationHint_ctorElim___redArg(v_t_3167_, v_none_3169_);
return v___x_3170_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_ident_elim___redArg(lean_object* v_t_3171_, lean_object* v_ident_3172_){
_start:
{
lean_object* v___x_3173_; 
v___x_3173_ = l_Lean_Linter_DeprecationHint_ctorElim___redArg(v_t_3171_, v_ident_3172_);
return v___x_3173_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_ident_elim(lean_object* v_motive_3174_, lean_object* v_t_3175_, lean_object* v_h_3176_, lean_object* v_ident_3177_){
_start:
{
lean_object* v___x_3178_; 
v___x_3178_ = l_Lean_Linter_DeprecationHint_ctorElim___redArg(v_t_3175_, v_ident_3177_);
return v___x_3178_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_custom_elim___redArg(lean_object* v_t_3179_, lean_object* v_custom_3180_){
_start:
{
lean_object* v___x_3181_; 
v___x_3181_ = l_Lean_Linter_DeprecationHint_ctorElim___redArg(v_t_3179_, v_custom_3180_);
return v___x_3181_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_custom_elim(lean_object* v_motive_3182_, lean_object* v_t_3183_, lean_object* v_h_3184_, lean_object* v_custom_3185_){
_start:
{
lean_object* v___x_3186_; 
v___x_3186_ = l_Lean_Linter_DeprecationHint_ctorElim___redArg(v_t_3183_, v_custom_3185_);
return v___x_3186_;
}
}
static lean_object* _init_l_Lean_Linter_mkReplacementHint___redArg___closed__1(void){
_start:
{
lean_object* v___x_3188_; lean_object* v___x_3189_; 
v___x_3188_ = ((lean_object*)(l_Lean_Linter_mkReplacementHint___redArg___closed__0));
v___x_3189_ = l_Lean_stringToMessageData(v___x_3188_);
return v___x_3189_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_mkReplacementHint___redArg(lean_object* v_ref_3190_, lean_object* v_replacement_3191_, lean_object* v_a_3192_, lean_object* v_a_3193_){
_start:
{
uint8_t v___x_3195_; lean_object* v___x_3196_; 
v___x_3195_ = 1;
v___x_3196_ = l_Lean_Syntax_getRange_x3f(v_ref_3190_, v___x_3195_);
if (!lean_is_scalar(v___x_3196_))
{
lean_object* v___x_3200_; uint8_t v_isShared_3201_; uint8_t v_isSharedCheck_3217_; 
v_isSharedCheck_3217_ = !lean_is_exclusive(v___x_3196_);
if (v_isSharedCheck_3217_ == 0)
{
lean_object* v_unused_3218_; 
v_unused_3218_ = lean_ctor_get(v___x_3196_, 0);
lean_dec(v_unused_3218_);
v___x_3200_ = v___x_3196_;
v_isShared_3201_ = v_isSharedCheck_3217_;
goto v_resetjp_3199_;
}
else
{
lean_dec(v___x_3196_);
v___x_3200_ = lean_box(0);
v_isShared_3201_ = v_isSharedCheck_3217_;
goto v_resetjp_3199_;
}
v_resetjp_3199_:
{
lean_object* v___x_3202_; lean_object* v___x_3203_; lean_object* v___x_3204_; lean_object* v___x_3205_; uint8_t v___x_3206_; lean_object* v___x_3207_; lean_object* v___x_3208_; lean_object* v___x_3209_; lean_object* v___x_3210_; lean_object* v___x_3212_; 
v___x_3202_ = lean_obj_once(&l_Lean_Linter_mkReplacementHint___redArg___closed__1, &l_Lean_Linter_mkReplacementHint___redArg___closed__1_once, _init_l_Lean_Linter_mkReplacementHint___redArg___closed__1);
v___x_3203_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3203_, 0, v_replacement_3191_);
v___x_3204_ = lean_box(0);
v___x_3205_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_3205_, 0, v___x_3203_);
lean_ctor_set(v___x_3205_, 1, v___x_3204_);
lean_ctor_set(v___x_3205_, 2, v___x_3204_);
lean_ctor_set(v___x_3205_, 3, v___x_3204_);
lean_ctor_set(v___x_3205_, 4, v___x_3204_);
lean_ctor_set(v___x_3205_, 5, v___x_3204_);
v___x_3206_ = 0;
v___x_3207_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_3207_, 0, v___x_3205_);
lean_ctor_set(v___x_3207_, 1, v___x_3204_);
lean_ctor_set(v___x_3207_, 2, v___x_3204_);
lean_ctor_set_uint8(v___x_3207_, sizeof(void*)*3, v___x_3206_);
v___x_3208_ = lean_unsigned_to_nat(1u);
v___x_3209_ = lean_mk_empty_array_with_capacity(v___x_3208_);
v___x_3210_ = lean_array_push(v___x_3209_, v___x_3207_);
if (v_isShared_3201_ == 0)
{
lean_ctor_set(v___x_3200_, 0, v_ref_3190_);
v___x_3212_ = v___x_3200_;
goto v_reusejp_3211_;
}
else
{
lean_object* v_reuseFailAlloc_3216_; 
v_reuseFailAlloc_3216_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3216_, 0, v_ref_3190_);
v___x_3212_ = v_reuseFailAlloc_3216_;
goto v_reusejp_3211_;
}
v_reusejp_3211_:
{
uint8_t v___x_3213_; lean_object* v___y_3214_; uint8_t v___y_3215_; 
v___x_3213_ = 0;
{
struct lean_results_1 _res = l_Lean_MessageData_hint(v___x_3202_, v___x_3210_, v___x_3212_, v___x_3204_, v___x_3213_, v_a_3192_, v_a_3193_);
v___y_3214_ = _res.v0;
v___y_3215_ = _res.v1;
}
lean_dec_ref(v___x_3210_);
struct lean_results_1 _res = {v___y_3214_, v___y_3215_};
return _res;
}
}
}
else
{
lean_object* v___x_3197_; uint8_t v_tag_3198_; 
lean_dec_ref(v_replacement_3191_);
lean_dec(v_ref_3190_);
v___x_3197_ = l_Lean_MessageData_nil;
v_tag_3198_ = 0;
struct lean_results_1 _res = {v___x_3197_, v_tag_3198_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_mkReplacementHint___redArg___boxed(lean_object* v_ref_3219_, lean_object* v_replacement_3220_, lean_object* v_a_3221_, lean_object* v_a_3222_, lean_object* v_a_3223_){
_start:
{
lean_object* v_res_3224_; 
{
struct lean_results_1 _res = l_Lean_Linter_mkReplacementHint___redArg(v_ref_3219_, v_replacement_3220_, v_a_3221_, v_a_3222_);
v_res_3224_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3224_, 0, _res.v0);
}
lean_dec(v_a_3222_);
lean_dec_ref(v_a_3221_);
return v_res_3224_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_mkReplacementHint(lean_object* v_ref_3225_, lean_object* v_replacement_3226_, lean_object* v_a_3227_, lean_object* v_a_3228_, lean_object* v_a_3229_, lean_object* v_a_3230_){
_start:
{
return l_Lean_Linter_mkReplacementHint___redArg(v_ref_3225_, v_replacement_3226_, v_a_3229_, v_a_3230_);
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_mkReplacementHint___boxed(lean_object* v_ref_3234_, lean_object* v_replacement_3235_, lean_object* v_a_3236_, lean_object* v_a_3237_, lean_object* v_a_3238_, lean_object* v_a_3239_, lean_object* v_a_3240_){
_start:
{
lean_object* v_res_3241_; 
{
struct lean_results_1 _res = l_Lean_Linter_mkReplacementHint(v_ref_3234_, v_replacement_3235_, v_a_3236_, v_a_3237_, v_a_3238_, v_a_3239_);
v_res_3241_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3241_, 0, _res.v0);
}
lean_dec(v_a_3239_);
lean_dec_ref(v_a_3238_);
lean_dec(v_a_3237_);
lean_dec_ref(v_a_3236_);
return v_res_3241_;
}
}
LEAN_EXPORT uint8_t l_List_beq___at___00List_beq___at___00Lean_Linter_mkIdentHint_spec__0_spec__0(lean_object* v_x_3242_, lean_object* v_x_3243_){
_start:
{
if (!lean_is_scalar(v_x_3242_))
{
if (!lean_is_scalar(v_x_3243_))
{
lean_object* v_head_3247_; lean_object* v_tail_3248_; lean_object* v_head_3249_; lean_object* v_tail_3250_; uint8_t v___x_3251_; 
v_head_3247_ = lean_ctor_get(v_x_3242_, 0);
v_tail_3248_ = lean_ctor_get(v_x_3242_, 1);
v_head_3249_ = lean_ctor_get(v_x_3243_, 0);
v_tail_3250_ = lean_ctor_get(v_x_3243_, 1);
v___x_3251_ = lean_string_dec_eq(v_head_3247_, v_head_3249_);
if (v___x_3251_ == 0)
{
return v___x_3251_;
}
else
{
v_x_3242_ = v_tail_3248_;
v_x_3243_ = v_tail_3250_;
goto _start;
}
}
else
{
uint8_t v___x_3246_; 
v___x_3246_ = 0;
return v___x_3246_;
}
}
else
{
if (!lean_is_scalar(v_x_3243_))
{
uint8_t v___x_3245_; 
v___x_3245_ = 0;
return v___x_3245_;
}
else
{
uint8_t v___x_3244_; 
v___x_3244_ = 1;
return v___x_3244_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_beq___at___00List_beq___at___00Lean_Linter_mkIdentHint_spec__0_spec__0___boxed(lean_object* v_x_3253_, lean_object* v_x_3254_){
_start:
{
uint8_t v_res_3255_; lean_object* v_r_3256_; 
v_res_3255_ = l_List_beq___at___00List_beq___at___00Lean_Linter_mkIdentHint_spec__0_spec__0(v_x_3253_, v_x_3254_);
lean_dec(v_x_3254_);
lean_dec(v_x_3253_);
v_r_3256_ = lean_box(v_res_3255_);
return v_r_3256_;
}
}
LEAN_EXPORT uint8_t l_List_beq___at___00Lean_Linter_mkIdentHint_spec__0(lean_object* v_x_3257_, lean_object* v_x_3258_){
_start:
{
if (!lean_is_scalar(v_x_3257_))
{
if (!lean_is_scalar(v_x_3258_))
{
lean_object* v_head_3262_; lean_object* v_head_3263_; lean_object* v_tail_3264_; lean_object* v_tail_3265_; lean_object* v_fst_3266_; lean_object* v_snd_3267_; lean_object* v_fst_3268_; lean_object* v_snd_3269_; uint8_t v___x_3270_; 
v_head_3262_ = lean_ctor_get(v_x_3257_, 0);
v_head_3263_ = lean_ctor_get(v_x_3258_, 0);
v_tail_3264_ = lean_ctor_get(v_x_3257_, 1);
v_tail_3265_ = lean_ctor_get(v_x_3258_, 1);
v_fst_3266_ = lean_ctor_get(v_head_3262_, 0);
v_snd_3267_ = lean_ctor_get(v_head_3262_, 1);
v_fst_3268_ = lean_ctor_get(v_head_3263_, 0);
v_snd_3269_ = lean_ctor_get(v_head_3263_, 1);
v___x_3270_ = lean_name_eq(v_fst_3266_, v_fst_3268_);
if (v___x_3270_ == 0)
{
return v___x_3270_;
}
else
{
uint8_t v___x_3271_; 
v___x_3271_ = l_List_beq___at___00List_beq___at___00Lean_Linter_mkIdentHint_spec__0_spec__0(v_snd_3267_, v_snd_3269_);
if (v___x_3271_ == 0)
{
return v___x_3271_;
}
else
{
v_x_3257_ = v_tail_3264_;
v_x_3258_ = v_tail_3265_;
goto _start;
}
}
}
else
{
uint8_t v___x_3261_; 
v___x_3261_ = 0;
return v___x_3261_;
}
}
else
{
if (!lean_is_scalar(v_x_3258_))
{
uint8_t v___x_3260_; 
v___x_3260_ = 0;
return v___x_3260_;
}
else
{
uint8_t v___x_3259_; 
v___x_3259_ = 1;
return v___x_3259_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_beq___at___00Lean_Linter_mkIdentHint_spec__0___boxed(lean_object* v_x_3273_, lean_object* v_x_3274_){
_start:
{
uint8_t v_res_3275_; lean_object* v_r_3276_; 
v_res_3275_ = l_List_beq___at___00Lean_Linter_mkIdentHint_spec__0(v_x_3273_, v_x_3274_);
lean_dec(v_x_3274_);
lean_dec(v_x_3273_);
v_r_3276_ = lean_box(v_res_3275_);
return v_r_3276_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_mkIdentHint(lean_object* v_declName_3277_, lean_object* v_newName_3278_, lean_object* v_a_3279_, lean_object* v_a_3280_, lean_object* v_a_3281_, lean_object* v_a_3282_){
_start:
{
lean_object* v_ref_3284_; 
v_ref_3284_ = lean_ctor_get(v_a_3281_, 2);
if (lean_obj_tag(v_ref_3284_) == 3)
{
lean_object* v_val_3285_; uint8_t v___x_3286_; 
v_val_3285_ = lean_ctor_get(v_ref_3284_, 2);
v___x_3286_ = l_Lean_Name_hasMacroScopes(v_val_3285_);
if (v___x_3286_ == 0)
{
uint8_t v___x_3287_; lean_object* v___y_3288_; uint8_t v___y_3289_; 
v___x_3287_ = 1;
lean_inc(v_val_3285_);
{
struct lean_results_1 _res = l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32(v_val_3285_, v___x_3287_, v_a_3279_, v_a_3280_, v_a_3281_, v_a_3282_);
v___y_3288_ = _res.v0;
v___y_3289_ = _res.v1;
}
if (v___y_3289_ == 0)
{
lean_object* v___x_3290_; lean_object* v___x_3291_; lean_object* v___x_3292_; uint8_t v___x_3293_; 
v___x_3290_ = lean_box(0);
v___x_3291_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3291_, 0, v_declName_3277_);
lean_ctor_set(v___x_3291_, 1, v___x_3290_);
v___x_3292_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3292_, 0, v___x_3291_);
lean_ctor_set(v___x_3292_, 1, v___x_3290_);
v___x_3293_ = l_List_beq___at___00Lean_Linter_mkIdentHint_spec__0(v___y_3288_, v___x_3292_);
lean_dec_ref_known(v___x_3292_, 2);
lean_dec(v___y_3288_);
if (v___x_3293_ == 0)
{
lean_object* v___x_3294_; uint8_t v_tag_3295_; 
lean_dec(v_newName_3278_);
v___x_3294_ = l_Lean_MessageData_nil;
v_tag_3295_ = 0;
struct lean_results_1 _res = {v___x_3294_, v_tag_3295_};
return _res;
}
else
{
lean_object* v___y_3296_; uint8_t v___y_3297_; 
{
struct lean_results_1 _res = l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7(v_newName_3278_, v___x_3286_, v_a_3279_, v_a_3280_, v_a_3281_, v_a_3282_);
v___y_3296_ = _res.v0;
v___y_3297_ = _res.v1;
}
if (v___y_3297_ == 0)
{
if (lean_obj_tag(v___y_3296_) == 1)
{
lean_object* v_val_3298_; lean_object* v___x_3299_; 
v_val_3298_ = lean_ctor_get(v___y_3296_, 0);
lean_inc(v_val_3298_);
lean_dec_ref_known(v___y_3296_, 1);
v___x_3299_ = l_Lean_Name_toString(v_val_3298_, v___x_3287_);
lean_inc_ref(v_ref_3284_);
return l_Lean_Linter_mkReplacementHint___redArg(v_ref_3284_, v___x_3299_, v_a_3281_, v_a_3282_);
}
else
{
lean_object* v___x_3302_; uint8_t v_tag_3303_; 
lean_dec(v___y_3296_);
v___x_3302_ = l_Lean_MessageData_nil;
v_tag_3303_ = 0;
struct lean_results_1 _res = {v___x_3302_, v_tag_3303_};
return _res;
}
}
else
{
uint8_t v_tag_3304_; 
v_tag_3304_ = 1;
struct lean_results_1 _res = {v___y_3296_, v_tag_3304_};
return _res;
}
}
}
else
{
uint8_t v_tag_3305_; 
lean_dec(v_newName_3278_);
lean_dec(v_declName_3277_);
v_tag_3305_ = 1;
struct lean_results_1 _res = {v___y_3288_, v_tag_3305_};
return _res;
}
}
else
{
lean_object* v___x_3306_; uint8_t v_tag_3307_; 
lean_dec(v_newName_3278_);
lean_dec(v_declName_3277_);
v___x_3306_ = l_Lean_MessageData_nil;
v_tag_3307_ = 0;
struct lean_results_1 _res = {v___x_3306_, v_tag_3307_};
return _res;
}
}
else
{
lean_object* v___x_3308_; uint8_t v_tag_3309_; 
lean_dec(v_newName_3278_);
lean_dec(v_declName_3277_);
v___x_3308_ = l_Lean_MessageData_nil;
v_tag_3309_ = 0;
struct lean_results_1 _res = {v___x_3308_, v_tag_3309_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_mkIdentHint___boxed(lean_object* v_declName_3310_, lean_object* v_newName_3311_, lean_object* v_a_3312_, lean_object* v_a_3313_, lean_object* v_a_3314_, lean_object* v_a_3315_, lean_object* v_a_3316_){
_start:
{
lean_object* v_res_3317_; 
{
struct lean_results_1 _res = l_Lean_Linter_mkIdentHint(v_declName_3310_, v_newName_3311_, v_a_3312_, v_a_3313_, v_a_3314_, v_a_3315_);
v_res_3317_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3317_, 0, _res.v0);
}
lean_dec(v_a_3315_);
lean_dec_ref(v_a_3314_);
lean_dec(v_a_3313_);
lean_dec_ref(v_a_3312_);
return v_res_3317_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Linter_checkDeprecated_spec__1___redArg(lean_object* v_a_3318_, lean_object* v_b_3319_){
_start:
{
lean_object* v_countdown_3320_; lean_object* v_inner_3321_; lean_object* v___x_3323_; uint8_t v_isShared_3324_; uint8_t v_isSharedCheck_3344_; 
v_countdown_3320_ = lean_ctor_get(v_a_3318_, 0);
v_inner_3321_ = lean_ctor_get(v_a_3318_, 1);
v_isSharedCheck_3344_ = !lean_is_exclusive(v_a_3318_);
if (v_isSharedCheck_3344_ == 0)
{
v___x_3323_ = v_a_3318_;
v_isShared_3324_ = v_isSharedCheck_3344_;
goto v_resetjp_3322_;
}
else
{
lean_inc(v_inner_3321_);
lean_inc(v_countdown_3320_);
lean_dec(v_a_3318_);
v___x_3323_ = lean_box(0);
v_isShared_3324_ = v_isSharedCheck_3344_;
goto v_resetjp_3322_;
}
v_resetjp_3322_:
{
lean_object* v___x_3325_; lean_object* v_it_3327_; lean_object* v_out_3328_; uint8_t v___x_3335_; 
v___x_3325_ = lean_unsigned_to_nat(1u);
v___x_3335_ = lean_nat_dec_eq(v_countdown_3320_, v___x_3325_);
if (v___x_3335_ == 0)
{
switch(lean_obj_tag(v_inner_3321_))
{
case 0:
{
lean_del_object(v___x_3323_);
lean_dec(v_countdown_3320_);
return v_b_3319_;
}
case 1:
{
lean_object* v_pre_3336_; lean_object* v_str_3337_; lean_object* v___x_3338_; lean_object* v___x_3339_; 
v_pre_3336_ = lean_ctor_get(v_inner_3321_, 0);
lean_inc(v_pre_3336_);
v_str_3337_ = lean_ctor_get(v_inner_3321_, 1);
lean_inc_ref(v_str_3337_);
lean_dec_ref_known(v_inner_3321_, 2);
v___x_3338_ = lean_box(0);
v___x_3339_ = l_Lean_Name_str___override(v___x_3338_, v_str_3337_);
v_it_3327_ = v_pre_3336_;
v_out_3328_ = v___x_3339_;
goto v___jp_3326_;
}
case 2:
{
lean_object* v_pre_3340_; lean_object* v_i_3341_; lean_object* v___x_3342_; lean_object* v___x_3343_; 
v_pre_3340_ = lean_ctor_get(v_inner_3321_, 0);
lean_inc(v_pre_3340_);
v_i_3341_ = lean_ctor_get(v_inner_3321_, 1);
lean_inc(v_i_3341_);
lean_dec_ref_known(v_inner_3321_, 2);
v___x_3342_ = lean_box(0);
v___x_3343_ = l_Lean_Name_num___override(v___x_3342_, v_i_3341_);
v_it_3327_ = v_pre_3340_;
v_out_3328_ = v___x_3343_;
goto v___jp_3326_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_del_object(v___x_3323_);
lean_dec(v_inner_3321_);
lean_dec(v_countdown_3320_);
return v_b_3319_;
}
v___jp_3326_:
{
lean_object* v___x_3329_; lean_object* v___x_3331_; 
v___x_3329_ = lean_nat_sub(v_countdown_3320_, v___x_3325_);
lean_dec(v_countdown_3320_);
if (v_isShared_3324_ == 0)
{
lean_ctor_set(v___x_3323_, 1, v_it_3327_);
lean_ctor_set(v___x_3323_, 0, v___x_3329_);
v___x_3331_ = v___x_3323_;
goto v_reusejp_3330_;
}
else
{
lean_object* v_reuseFailAlloc_3334_; 
v_reuseFailAlloc_3334_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3334_, 0, v___x_3329_);
lean_ctor_set(v_reuseFailAlloc_3334_, 1, v_it_3327_);
v___x_3331_ = v_reuseFailAlloc_3334_;
goto v_reusejp_3330_;
}
v_reusejp_3330_:
{
lean_object* v___x_3332_; 
v___x_3332_ = lean_array_push(v_b_3319_, v_out_3328_);
v_a_3318_ = v___x_3331_;
v_b_3319_ = v___x_3332_;
goto _start;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0_spec__0___redArg(lean_object* v_o_3345_, lean_object* v___y_3346_){
_start:
{
lean_object* v___x_3348_; lean_object* v_env_3349_; lean_object* v___x_3350_; lean_object* v_toEnvExtension_3351_; lean_object* v_asyncMode_3352_; lean_object* v___x_3353_; uint8_t v___x_3354_; lean_object* v___x_3355_; lean_object* v___x_3356_; lean_object* v_state_3357_; lean_object* v_merged_3358_; lean_object* v___x_3360_; uint8_t v_isShared_3361_; uint8_t v_isSharedCheck_3366_; 
v___x_3348_ = lean_st_ref_get(v___y_3346_);
v_env_3349_ = lean_ctor_get(v___x_3348_, 0);
lean_inc_ref(v_env_3349_);
lean_dec(v___x_3348_);
v___x_3350_ = l_Lean_Linter_linterSetsExt;
v_toEnvExtension_3351_ = lean_ctor_get(v___x_3350_, 0);
v_asyncMode_3352_ = lean_ctor_get(v_toEnvExtension_3351_, 2);
v___x_3353_ = lean_box(0);
v___x_3354_ = 0;
v___x_3355_ = lean_obj_once(&l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11___redArg___closed__0, &l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11___redArg___closed__0_once, _init_l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11___redArg___closed__0);
v___x_3356_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_3355_, v_toEnvExtension_3351_, v_env_3349_, v_asyncMode_3352_, v___x_3353_, v___x_3354_);
lean_dec_ref(v_env_3349_);
v_state_3357_ = lean_ctor_get(v___x_3356_, 1);
lean_inc(v_state_3357_);
lean_dec(v___x_3356_);
v_merged_3358_ = lean_ctor_get(v_state_3357_, 0);
v_isSharedCheck_3366_ = !lean_is_exclusive(v_state_3357_);
if (v_isSharedCheck_3366_ == 0)
{
lean_object* v_unused_3367_; 
v_unused_3367_ = lean_ctor_get(v_state_3357_, 1);
lean_dec(v_unused_3367_);
v___x_3360_ = v_state_3357_;
v_isShared_3361_ = v_isSharedCheck_3366_;
goto v_resetjp_3359_;
}
else
{
lean_inc(v_merged_3358_);
lean_dec(v_state_3357_);
v___x_3360_ = lean_box(0);
v_isShared_3361_ = v_isSharedCheck_3366_;
goto v_resetjp_3359_;
}
v_resetjp_3359_:
{
lean_object* v___x_3363_; 
if (v_isShared_3361_ == 0)
{
lean_ctor_set(v___x_3360_, 1, v_merged_3358_);
lean_ctor_set(v___x_3360_, 0, v_o_3345_);
v___x_3363_ = v___x_3360_;
goto v_reusejp_3362_;
}
else
{
lean_object* v_reuseFailAlloc_3365_; 
v_reuseFailAlloc_3365_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3365_, 0, v_o_3345_);
lean_ctor_set(v_reuseFailAlloc_3365_, 1, v_merged_3358_);
v___x_3363_ = v_reuseFailAlloc_3365_;
goto v_reusejp_3362_;
}
v_reusejp_3362_:
{
uint8_t v_tag_3364_; 
v_tag_3364_ = 0;
struct lean_results_1 _res = {v___x_3363_, v_tag_3364_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0_spec__0___redArg___boxed(lean_object* v_o_3368_, lean_object* v___y_3369_, lean_object* v___y_3370_){
_start:
{
lean_object* v_res_3371_; 
{
struct lean_results_1 _res = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0_spec__0___redArg(v_o_3368_, v___y_3369_);
v_res_3371_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3371_, 0, _res.v0);
}
lean_dec(v___y_3369_);
return v_res_3371_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0(lean_object* v___y_3372_, lean_object* v___y_3373_, lean_object* v___y_3374_, lean_object* v___y_3375_){
_start:
{
lean_object* v___x_3377_; 
v___x_3377_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_3374_);
return l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0_spec__0___redArg(v___x_3377_, v___y_3375_);
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0___boxed(lean_object* v___y_3380_, lean_object* v___y_3381_, lean_object* v___y_3382_, lean_object* v___y_3383_, lean_object* v___y_3384_){
_start:
{
lean_object* v_res_3385_; 
{
struct lean_results_1 _res = l_Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0(v___y_3380_, v___y_3381_, v___y_3382_, v___y_3383_);
v_res_3385_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3385_, 0, _res.v0);
}
lean_dec(v___y_3383_);
lean_dec_ref(v___y_3382_);
lean_dec(v___y_3381_);
lean_dec_ref(v___y_3380_);
return v_res_3385_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__1(void){
_start:
{
lean_object* v___x_3387_; lean_object* v___x_3388_; 
v___x_3387_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__0));
v___x_3388_ = l_Lean_stringToMessageData(v___x_3387_);
return v___x_3388_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__3(void){
_start:
{
lean_object* v___x_3390_; lean_object* v___x_3391_; 
v___x_3390_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__2));
v___x_3391_ = l_Lean_stringToMessageData(v___x_3390_);
return v___x_3391_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__5(void){
_start:
{
lean_object* v___x_3393_; lean_object* v___x_3394_; 
v___x_3393_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__4));
v___x_3394_ = l_Lean_stringToMessageData(v___x_3393_);
return v___x_3394_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__7(void){
_start:
{
lean_object* v___x_3396_; lean_object* v___x_3397_; 
v___x_3396_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__6));
v___x_3397_ = l_Lean_stringToMessageData(v___x_3396_);
return v___x_3397_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__9(void){
_start:
{
lean_object* v___x_3399_; lean_object* v___x_3400_; 
v___x_3399_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__8));
v___x_3400_ = l_Lean_stringToMessageData(v___x_3399_);
return v___x_3400_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__13(void){
_start:
{
lean_object* v___x_3406_; lean_object* v___x_3407_; 
v___x_3406_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__12));
v___x_3407_ = l_Lean_stringToMessageData(v___x_3406_);
return v___x_3407_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__15(void){
_start:
{
lean_object* v___x_3409_; lean_object* v___x_3410_; 
v___x_3409_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__14));
v___x_3410_ = l_Lean_stringToMessageData(v___x_3409_);
return v___x_3410_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__17(void){
_start:
{
lean_object* v___x_3412_; lean_object* v___x_3413_; 
v___x_3412_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__16));
v___x_3413_ = l_Lean_stringToMessageData(v___x_3412_);
return v___x_3413_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__19(void){
_start:
{
lean_object* v___x_3415_; lean_object* v___x_3416_; 
v___x_3415_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__18));
v___x_3416_ = l_Lean_stringToMessageData(v___x_3415_);
return v___x_3416_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__21(void){
_start:
{
lean_object* v___x_3418_; lean_object* v___x_3419_; 
v___x_3418_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__20));
v___x_3419_ = l_Lean_stringToMessageData(v___x_3418_);
return v___x_3419_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__23(void){
_start:
{
lean_object* v___x_3421_; lean_object* v___x_3422_; 
v___x_3421_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__22));
v___x_3422_ = l_Lean_stringToMessageData(v___x_3421_);
return v___x_3422_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__25(void){
_start:
{
lean_object* v___x_3424_; lean_object* v___x_3425_; 
v___x_3424_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__24));
v___x_3425_ = l_Lean_stringToMessageData(v___x_3424_);
return v___x_3425_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__27(void){
_start:
{
lean_object* v___x_3427_; lean_object* v___x_3428_; 
v___x_3427_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__26));
v___x_3428_ = l_Lean_stringToMessageData(v___x_3427_);
return v___x_3428_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_checkDeprecated(lean_object* v_declName_3429_, lean_object* v_hint_3430_, lean_object* v_a_3431_, lean_object* v_a_3432_, lean_object* v_a_3433_, lean_object* v_a_3434_){
_start:
{
lean_object* v___x_3436_; lean_object* v___y_3437_; uint8_t v___y_3438_; lean_object* v___x_3439_; uint8_t v___x_3440_; lean_object* v_extraMsg_3442_; lean_object* v___y_3443_; lean_object* v___y_3444_; lean_object* v___y_3445_; lean_object* v___y_3446_; 
v___x_3436_ = ((lean_object*)(l_Lean_Linter_instInhabitedDeprecationEntry_default));
{
struct lean_results_1 _res = l_Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0(v_a_3431_, v_a_3432_, v_a_3433_, v_a_3434_);
v___y_3437_ = _res.v0;
v___y_3438_ = _res.v1;
}
v___x_3439_ = l_Lean_Linter_linter_deprecated;
v___x_3440_ = l_Lean_Linter_getLinterValue(v___x_3439_, v___y_3437_);
lean_dec(v___y_3437_);
if (v___x_3440_ == 0)
{
lean_object* v___x_3457_; uint8_t v_tag_3458_; 
lean_dec(v_hint_3430_);
lean_dec(v_declName_3429_);
v___x_3457_ = lean_box(0);
v_tag_3458_ = 0;
struct lean_results_1 _res = {v___x_3457_, v_tag_3458_};
return _res;
}
else
{
lean_object* v___x_3459_; lean_object* v_env_3460_; lean_object* v___x_3461_; lean_object* v___x_3462_; lean_object* v___x_3463_; 
v___x_3459_ = lean_st_ref_get(v_a_3434_);
v_env_3460_ = lean_ctor_get(v___x_3459_, 0);
lean_inc_ref(v_env_3460_);
lean_dec(v___x_3459_);
v___x_3461_ = l_Lean_Linter_deprecatedAttr;
v___x_3462_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_3460_, v_declName_3429_);
lean_inc(v_declName_3429_);
v___x_3463_ = l_Lean_ParametricAttribute_getParam_x3f___redArg(v___x_3436_, v___x_3461_, v_env_3460_, v_declName_3429_, v___x_3462_);
lean_dec(v___x_3462_);
lean_dec_ref(v_env_3460_);
if (lean_obj_tag(v___x_3463_) == 1)
{
lean_object* v_val_3464_; lean_object* v_text_x3f_3465_; 
v_val_3464_ = lean_ctor_get(v___x_3463_, 0);
lean_inc(v_val_3464_);
lean_dec_ref_known(v___x_3463_, 1);
v_text_x3f_3465_ = lean_ctor_get(v_val_3464_, 1);
if (!lean_is_scalar(v_text_x3f_3465_))
{
lean_object* v_val_3604_; lean_object* v___x_3605_; lean_object* v___x_3606_; lean_object* v___x_3607_; 
lean_inc_ref(v_text_x3f_3465_);
lean_dec(v_val_3464_);
lean_dec(v_hint_3430_);
v_val_3604_ = lean_ctor_get(v_text_x3f_3465_, 0);
lean_inc(v_val_3604_);
lean_dec_ref_known(v_text_x3f_3465_, 1);
v___x_3605_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__27, &l_Lean_Linter_checkDeprecated___closed__27_once, _init_l_Lean_Linter_checkDeprecated___closed__27);
v___x_3606_ = l_Lean_stringToMessageData(v_val_3604_);
v___x_3607_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3607_, 0, v___x_3605_);
lean_ctor_set(v___x_3607_, 1, v___x_3606_);
v_extraMsg_3442_ = v___x_3607_;
v___y_3443_ = v_a_3431_;
v___y_3444_ = v_a_3432_;
v___y_3445_ = v_a_3433_;
v___y_3446_ = v_a_3434_;
goto v___jp_3441_;
}
else
{
lean_object* v_newName_x3f_3466_; 
v_newName_x3f_3466_ = lean_ctor_get(v_val_3464_, 0);
lean_inc(v_newName_x3f_3466_);
lean_dec(v_val_3464_);
if (!lean_is_scalar(v_newName_x3f_3466_))
{
lean_object* v_val_3468_; lean_object* v___x_3469_; lean_object* v___x_3470_; lean_object* v___x_3471_; lean_object* v___x_3472_; lean_object* v___x_3473_; lean_object* v___x_3474_; lean_object* v_env_3475_; uint8_t v___x_3476_; lean_object* v___x_3477_; 
v_val_3468_ = lean_ctor_get(v_newName_x3f_3466_, 0);
lean_inc_n(v_val_3468_, 2);
lean_dec_ref_known(v_newName_x3f_3466_, 1);
v___x_3469_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__3, &l_Lean_Linter_checkDeprecated___closed__3_once, _init_l_Lean_Linter_checkDeprecated___closed__3);
v___x_3470_ = l_Lean_MessageData_ofConstName(v_val_3468_, v___x_3440_);
lean_inc_ref(v___x_3470_);
v___x_3471_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3471_, 0, v___x_3469_);
lean_ctor_set(v___x_3471_, 1, v___x_3470_);
v___x_3472_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__56_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__56_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__56_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_3473_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3473_, 0, v___x_3471_);
lean_ctor_set(v___x_3473_, 1, v___x_3472_);
v___x_3474_ = lean_st_ref_get(v_a_3434_);
v_env_3475_ = lean_ctor_get(v___x_3474_, 0);
lean_inc_ref(v_env_3475_);
lean_dec(v___x_3474_);
v___x_3476_ = 0;
v___x_3477_ = l_Lean_Environment_findConstVal_x3f(v_env_3475_, v_declName_3429_, v___x_3476_);
if (lean_obj_tag(v___x_3477_) == 1)
{
lean_object* v_val_3478_; lean_object* v___x_3479_; 
v_val_3478_ = lean_ctor_get(v___x_3477_, 0);
lean_inc(v_val_3478_);
lean_dec_ref_known(v___x_3477_, 1);
v___x_3479_ = l_Lean_Environment_findConstVal_x3f(v_env_3475_, v_val_3468_, v___x_3476_);
if (lean_obj_tag(v___x_3479_) == 1)
{
lean_object* v_val_3480_; lean_object* v___x_3481_; lean_object* v___x_3482_; lean_object* v___y_3483_; uint8_t v___y_3484_; 
v_val_3480_ = lean_ctor_get(v___x_3479_, 0);
lean_inc(v_val_3480_);
lean_dec_ref_known(v___x_3479_, 1);
v___x_3481_ = l_Lean_Name_getPrefix(v_declName_3429_);
v___x_3482_ = l_Lean_Name_getPrefix(v_val_3468_);
{
struct lean_results_1 _res = l___private_Lean_Linter_Deprecated_0__Lean_Linter_areTypesReduciblyDefEq(v_val_3478_, v_val_3480_, v_a_3431_, v_a_3432_, v_a_3433_, v_a_3434_);
v___y_3483_ = _res.v0;
v___y_3484_ = _res.v1;
}
if (v___y_3484_ == 0)
{
lean_object* v_msg_3486_; lean_object* v___y_3487_; lean_object* v___y_3488_; lean_object* v___y_3489_; lean_object* v___y_3490_; lean_object* v___y_3503_; lean_object* v___y_3504_; lean_object* v___y_3505_; lean_object* v___y_3506_; lean_object* v___y_3507_; lean_object* v___y_3508_; lean_object* v___y_3523_; lean_object* v___y_3524_; lean_object* v___y_3525_; lean_object* v___y_3526_; lean_object* v___y_3527_; lean_object* v___y_3530_; lean_object* v___y_3531_; lean_object* v___y_3532_; lean_object* v___y_3533_; lean_object* v___y_3534_; lean_object* v___y_3535_; lean_object* v_msg_3543_; lean_object* v___y_3544_; lean_object* v___y_3545_; lean_object* v___y_3546_; lean_object* v___y_3547_; uint8_t v___x_3591_; 
v___x_3591_ = lean_unbox(v___y_3483_);
if (v___x_3591_ == 0)
{
lean_object* v_type_3592_; lean_object* v_type_3593_; lean_object* v___x_3594_; lean_object* v___x_3595_; lean_object* v___x_3596_; lean_object* v___x_3597_; lean_object* v___x_3598_; lean_object* v___x_3599_; lean_object* v___x_3600_; lean_object* v___x_3601_; lean_object* v___x_3602_; 
v_type_3592_ = lean_ctor_get(v_val_3480_, 2);
lean_inc_ref(v_type_3592_);
lean_dec(v_val_3480_);
v_type_3593_ = lean_ctor_get(v_val_3478_, 2);
lean_inc_ref(v_type_3593_);
lean_dec(v_val_3478_);
v___x_3594_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__6_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__6_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__6_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_3595_ = l_Lean_indentExpr(v_type_3592_);
v___x_3596_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3596_, 0, v___x_3594_);
lean_ctor_set(v___x_3596_, 1, v___x_3595_);
v___x_3597_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__8_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__8_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__8_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_3598_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3598_, 0, v___x_3596_);
lean_ctor_set(v___x_3598_, 1, v___x_3597_);
v___x_3599_ = l_Lean_indentExpr(v_type_3593_);
v___x_3600_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3600_, 0, v___x_3598_);
lean_ctor_set(v___x_3600_, 1, v___x_3599_);
v___x_3601_ = l_Lean_MessageData_note(v___x_3600_);
v___x_3602_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3602_, 0, v___x_3473_);
lean_ctor_set(v___x_3602_, 1, v___x_3601_);
v_msg_3543_ = v___x_3602_;
v___y_3544_ = v_a_3431_;
v___y_3545_ = v_a_3432_;
v___y_3546_ = v_a_3433_;
v___y_3547_ = v_a_3434_;
goto v___jp_3542_;
}
else
{
lean_dec(v_val_3480_);
lean_dec(v_val_3478_);
v_msg_3543_ = v___x_3473_;
v___y_3544_ = v_a_3431_;
v___y_3545_ = v_a_3432_;
v___y_3546_ = v_a_3433_;
v___y_3547_ = v_a_3434_;
goto v___jp_3542_;
}
v___jp_3485_:
{
uint8_t v___x_3491_; 
v___x_3491_ = lean_unbox(v___y_3483_);
lean_dec(v___y_3483_);
if (v___x_3491_ == 0)
{
lean_dec(v_val_3468_);
lean_dec(v_hint_3430_);
v_extraMsg_3442_ = v_msg_3486_;
v___y_3443_ = v___y_3487_;
v___y_3444_ = v___y_3488_;
v___y_3445_ = v___y_3489_;
v___y_3446_ = v___y_3490_;
goto v___jp_3441_;
}
else
{
if (!lean_is_scalar(v_hint_3430_))
{
lean_object* v_mk_3496_; lean_object* v___x_3497_; 
v_mk_3496_ = lean_ctor_get(v_hint_3430_, 0);
lean_inc_ref(v_mk_3496_);
lean_dec_ref_known(v_hint_3430_, 1);
lean_inc(v___y_3490_);
lean_inc_ref(v___y_3489_);
lean_inc(v___y_3488_);
lean_inc_ref(v___y_3487_);
v___x_3497_ = lean_apply_6(v_mk_3496_, v_val_3468_, v___y_3487_, v___y_3488_, v___y_3489_, v___y_3490_, lean_box(0));
if (lean_ptr_tag(v___x_3497_) == 0)
{
lean_object* v_a_3498_; lean_object* v___x_3499_; 
v_a_3498_ = lean_ctor_get(v___x_3497_, 0);
lean_inc(v_a_3498_);
lean_dec_ref_known(v___x_3497_, 1);
v___x_3499_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3499_, 0, v_msg_3486_);
lean_ctor_set(v___x_3499_, 1, v_a_3498_);
v_extraMsg_3442_ = v___x_3499_;
v___y_3443_ = v___y_3487_;
v___y_3444_ = v___y_3488_;
v___y_3445_ = v___y_3489_;
v___y_3446_ = v___y_3490_;
goto v___jp_3441_;
}
else
{
lean_object* v_a_3500_; uint8_t v_tag_3501_; 
lean_dec_ref(v_msg_3486_);
lean_dec(v_declName_3429_);
v_a_3500_ = lean_ctor_get(v___x_3497_, 0);
lean_inc(v_a_3500_);
lean_dec_ref_known(v___x_3497_, 1);
v_tag_3501_ = 1;
struct lean_results_1 _res = {v_a_3500_, v_tag_3501_};
return _res;
}
}
else
switch(lean_unbox(v_hint_3430_))
{
case 0:
{
lean_dec(v_val_3468_);
v_extraMsg_3442_ = v_msg_3486_;
v___y_3443_ = v___y_3487_;
v___y_3444_ = v___y_3488_;
v___y_3445_ = v___y_3489_;
v___y_3446_ = v___y_3490_;
goto v___jp_3441_;
}
case 1:
{
lean_object* v___y_3492_; uint8_t v___y_3493_; 
lean_inc(v_declName_3429_);
{
struct lean_results_1 _res = l_Lean_Linter_mkIdentHint(v_declName_3429_, v_val_3468_, v___y_3487_, v___y_3488_, v___y_3489_, v___y_3490_);
v___y_3492_ = _res.v0;
v___y_3493_ = _res.v1;
}
if (v___y_3493_ == 0)
{
lean_object* v___x_3494_; 
v___x_3494_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3494_, 0, v_msg_3486_);
lean_ctor_set(v___x_3494_, 1, v___y_3492_);
v_extraMsg_3442_ = v___x_3494_;
v___y_3443_ = v___y_3487_;
v___y_3444_ = v___y_3488_;
v___y_3445_ = v___y_3489_;
v___y_3446_ = v___y_3490_;
goto v___jp_3441_;
}
else
{
uint8_t v_tag_3495_; 
lean_dec_ref(v_msg_3486_);
lean_dec(v_declName_3429_);
v_tag_3495_ = 1;
struct lean_results_1 _res = {v___y_3492_, v_tag_3495_};
return _res;
}
}
default: LEAN_UNREACHABLE();
}
}
}
v___jp_3502_:
{
lean_object* v___x_3509_; lean_object* v___x_3510_; lean_object* v___x_3511_; lean_object* v___x_3512_; lean_object* v___x_3513_; lean_object* v___x_3514_; lean_object* v___x_3515_; lean_object* v___x_3516_; lean_object* v___x_3517_; lean_object* v___x_3518_; lean_object* v___x_3519_; lean_object* v___x_3520_; lean_object* v___x_3521_; 
v___x_3509_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_3510_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3510_, 0, v___x_3509_);
lean_ctor_set(v___x_3510_, 1, v___x_3470_);
v___x_3511_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__5, &l_Lean_Linter_checkDeprecated___closed__5_once, _init_l_Lean_Linter_checkDeprecated___closed__5);
v___x_3512_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3512_, 0, v___x_3510_);
lean_ctor_set(v___x_3512_, 1, v___x_3511_);
v___x_3513_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3513_, 0, v___x_3512_);
lean_ctor_set(v___x_3513_, 1, v___y_3508_);
v___x_3514_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__7, &l_Lean_Linter_checkDeprecated___closed__7_once, _init_l_Lean_Linter_checkDeprecated___closed__7);
v___x_3515_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3515_, 0, v___x_3513_);
lean_ctor_set(v___x_3515_, 1, v___x_3514_);
v___x_3516_ = l_Lean_MessageData_ofName(v___x_3482_);
v___x_3517_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3517_, 0, v___x_3515_);
lean_ctor_set(v___x_3517_, 1, v___x_3516_);
v___x_3518_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__9, &l_Lean_Linter_checkDeprecated___closed__9_once, _init_l_Lean_Linter_checkDeprecated___closed__9);
v___x_3519_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3519_, 0, v___x_3517_);
lean_ctor_set(v___x_3519_, 1, v___x_3518_);
v___x_3520_ = l_Lean_MessageData_note(v___x_3519_);
v___x_3521_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3521_, 0, v___y_3507_);
lean_ctor_set(v___x_3521_, 1, v___x_3520_);
v_msg_3486_ = v___x_3521_;
v___y_3487_ = v___y_3505_;
v___y_3488_ = v___y_3506_;
v___y_3489_ = v___y_3503_;
v___y_3490_ = v___y_3504_;
goto v___jp_3485_;
}
v___jp_3522_:
{
lean_object* v___x_3528_; 
v___x_3528_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__11));
v___y_3503_ = v___y_3523_;
v___y_3504_ = v___y_3525_;
v___y_3505_ = v___y_3524_;
v___y_3506_ = v___y_3526_;
v___y_3507_ = v___y_3527_;
v___y_3508_ = v___x_3528_;
goto v___jp_3502_;
}
v___jp_3529_:
{
lean_object* v___x_3536_; lean_object* v___x_3537_; lean_object* v___x_3538_; lean_object* v___x_3539_; lean_object* v___x_3540_; lean_object* v___x_3541_; 
v___x_3536_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__13, &l_Lean_Linter_checkDeprecated___closed__13_once, _init_l_Lean_Linter_checkDeprecated___closed__13);
v___x_3537_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3537_, 0, v___x_3536_);
lean_ctor_set(v___x_3537_, 1, v___y_3535_);
v___x_3538_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__15, &l_Lean_Linter_checkDeprecated___closed__15_once, _init_l_Lean_Linter_checkDeprecated___closed__15);
v___x_3539_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3539_, 0, v___x_3537_);
lean_ctor_set(v___x_3539_, 1, v___x_3538_);
v___x_3540_ = l_Lean_MessageData_note(v___x_3539_);
v___x_3541_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3541_, 0, v___y_3534_);
lean_ctor_set(v___x_3541_, 1, v___x_3540_);
v_msg_3486_ = v___x_3541_;
v___y_3487_ = v___y_3532_;
v___y_3488_ = v___y_3533_;
v___y_3489_ = v___y_3530_;
v___y_3490_ = v___y_3531_;
goto v___jp_3485_;
}
v___jp_3542_:
{
uint8_t v___x_3548_; 
v___x_3548_ = l_Lean_Name_isAnonymous(v___x_3481_);
if (v___x_3548_ == 0)
{
uint8_t v___x_3549_; 
v___x_3549_ = lean_name_eq(v___x_3481_, v___x_3482_);
lean_dec(v___x_3481_);
if (v___x_3549_ == 0)
{
lean_dec(v___x_3482_);
lean_dec_ref(v_env_3475_);
lean_dec_ref(v___x_3470_);
if (lean_obj_tag(v_declName_3429_) == 1)
{
lean_object* v_str_3550_; lean_object* v___x_3551_; lean_object* v___x_3552_; lean_object* v___x_3553_; lean_object* v___x_3554_; lean_object* v___x_3555_; lean_object* v___x_3556_; lean_object* v___x_3557_; lean_object* v___x_3558_; lean_object* v___x_3559_; 
v_str_3550_ = lean_ctor_get(v_declName_3429_, 1);
v___x_3551_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__17, &l_Lean_Linter_checkDeprecated___closed__17_once, _init_l_Lean_Linter_checkDeprecated___closed__17);
lean_inc_ref(v_str_3550_);
v___x_3552_ = l_Lean_stringToMessageData(v_str_3550_);
v___x_3553_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3553_, 0, v___x_3551_);
lean_ctor_set(v___x_3553_, 1, v___x_3552_);
v___x_3554_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__19, &l_Lean_Linter_checkDeprecated___closed__19_once, _init_l_Lean_Linter_checkDeprecated___closed__19);
v___x_3555_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3555_, 0, v___x_3553_);
lean_ctor_set(v___x_3555_, 1, v___x_3554_);
lean_inc(v_val_3468_);
v___x_3556_ = l_Lean_MessageData_ofConstName(v_val_3468_, v___x_3548_);
v___x_3557_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3557_, 0, v___x_3555_);
lean_ctor_set(v___x_3557_, 1, v___x_3556_);
v___x_3558_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__21, &l_Lean_Linter_checkDeprecated___closed__21_once, _init_l_Lean_Linter_checkDeprecated___closed__21);
v___x_3559_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3559_, 0, v___x_3557_);
lean_ctor_set(v___x_3559_, 1, v___x_3558_);
v___y_3530_ = v___y_3546_;
v___y_3531_ = v___y_3547_;
v___y_3532_ = v___y_3544_;
v___y_3533_ = v___y_3545_;
v___y_3534_ = v_msg_3543_;
v___y_3535_ = v___x_3559_;
goto v___jp_3529_;
}
else
{
lean_object* v___x_3560_; 
v___x_3560_ = l_Lean_MessageData_nil;
v___y_3530_ = v___y_3546_;
v___y_3531_ = v___y_3547_;
v___y_3532_ = v___y_3544_;
v___y_3533_ = v___y_3545_;
v___y_3534_ = v_msg_3543_;
v___y_3535_ = v___x_3560_;
goto v___jp_3529_;
}
}
else
{
uint8_t v___x_3561_; 
lean_inc(v_declName_3429_);
v___x_3561_ = l_Lean_isProtected(v_env_3475_, v_declName_3429_);
if (v___x_3561_ == 0)
{
uint8_t v___x_3562_; 
lean_inc(v_val_3468_);
v___x_3562_ = l_Lean_isProtected(v_env_3475_, v_val_3468_);
lean_dec_ref(v_env_3475_);
if (v___x_3562_ == 0)
{
lean_dec(v___x_3482_);
lean_dec_ref(v___x_3470_);
v_msg_3486_ = v_msg_3543_;
v___y_3487_ = v___y_3544_;
v___y_3488_ = v___y_3545_;
v___y_3489_ = v___y_3546_;
v___y_3490_ = v___y_3547_;
goto v___jp_3485_;
}
else
{
lean_object* v___x_3563_; lean_object* v___x_3564_; lean_object* v___x_3565_; lean_object* v___x_3566_; lean_object* v___x_3567_; lean_object* v___x_3568_; 
v___x_3563_ = l_Lean_Name_revIter(v___x_3482_);
v___x_3564_ = lean_unsigned_to_nat(3u);
v___x_3565_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3565_, 0, v___x_3564_);
lean_ctor_set(v___x_3565_, 1, v___x_3563_);
v___x_3566_ = ((lean_object*)(l_Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15___closed__0));
v___x_3567_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Linter_checkDeprecated_spec__1___redArg(v___x_3565_, v___x_3566_);
v___x_3568_ = lean_array_to_list(v___x_3567_);
if (lean_obj_tag(v___x_3568_) == 1)
{
lean_object* v_tail_3569_; 
v_tail_3569_ = lean_ctor_get(v___x_3568_, 1);
lean_inc(v_tail_3569_);
if (lean_obj_tag(v_tail_3569_) == 1)
{
lean_object* v_tail_3570_; lean_object* v___x_3572_; uint8_t v_isShared_3573_; uint8_t v_isSharedCheck_3589_; 
v_tail_3570_ = lean_ctor_get(v_tail_3569_, 1);
v_isSharedCheck_3589_ = !lean_is_exclusive(v_tail_3569_);
if (v_isSharedCheck_3589_ == 0)
{
lean_object* v_unused_3590_; 
v_unused_3590_ = lean_ctor_get(v_tail_3569_, 0);
lean_dec(v_unused_3590_);
v___x_3572_ = v_tail_3569_;
v_isShared_3573_ = v_isSharedCheck_3589_;
goto v_resetjp_3571_;
}
else
{
lean_inc(v_tail_3570_);
lean_dec(v_tail_3569_);
v___x_3572_ = lean_box(0);
v_isShared_3573_ = v_isSharedCheck_3589_;
goto v_resetjp_3571_;
}
v_resetjp_3571_:
{
if (lean_obj_tag(v_tail_3570_) == 0)
{
lean_object* v_head_3574_; lean_object* v___x_3576_; uint8_t v_isShared_3577_; uint8_t v_isSharedCheck_3587_; 
v_head_3574_ = lean_ctor_get(v___x_3568_, 0);
v_isSharedCheck_3587_ = !lean_is_exclusive(v___x_3568_);
if (v_isSharedCheck_3587_ == 0)
{
lean_object* v_unused_3588_; 
v_unused_3588_ = lean_ctor_get(v___x_3568_, 1);
lean_dec(v_unused_3588_);
v___x_3576_ = v___x_3568_;
v_isShared_3577_ = v_isSharedCheck_3587_;
goto v_resetjp_3575_;
}
else
{
lean_inc(v_head_3574_);
lean_dec(v___x_3568_);
v___x_3576_ = lean_box(0);
v_isShared_3577_ = v_isSharedCheck_3587_;
goto v_resetjp_3575_;
}
v_resetjp_3575_:
{
lean_object* v___x_3578_; lean_object* v___x_3579_; lean_object* v___x_3581_; 
v___x_3578_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__23, &l_Lean_Linter_checkDeprecated___closed__23_once, _init_l_Lean_Linter_checkDeprecated___closed__23);
v___x_3579_ = l_Lean_MessageData_ofName(v_head_3574_);
if (v_isShared_3573_ == 0)
{
lean_ctor_set_tag(v___x_3572_, 8);
lean_ctor_set(v___x_3572_, 1, v___x_3579_);
lean_ctor_set(v___x_3572_, 0, v___x_3578_);
v___x_3581_ = v___x_3572_;
goto v_reusejp_3580_;
}
else
{
lean_object* v_reuseFailAlloc_3586_; 
v_reuseFailAlloc_3586_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3586_, 0, v___x_3578_);
lean_ctor_set(v_reuseFailAlloc_3586_, 1, v___x_3579_);
v___x_3581_ = v_reuseFailAlloc_3586_;
goto v_reusejp_3580_;
}
v_reusejp_3580_:
{
lean_object* v___x_3582_; lean_object* v___x_3584_; 
v___x_3582_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__25, &l_Lean_Linter_checkDeprecated___closed__25_once, _init_l_Lean_Linter_checkDeprecated___closed__25);
if (v_isShared_3577_ == 0)
{
lean_ctor_set_tag(v___x_3576_, 8);
lean_ctor_set(v___x_3576_, 1, v___x_3582_);
lean_ctor_set(v___x_3576_, 0, v___x_3581_);
v___x_3584_ = v___x_3576_;
goto v_reusejp_3583_;
}
else
{
lean_object* v_reuseFailAlloc_3585_; 
v_reuseFailAlloc_3585_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3585_, 0, v___x_3581_);
lean_ctor_set(v_reuseFailAlloc_3585_, 1, v___x_3582_);
v___x_3584_ = v_reuseFailAlloc_3585_;
goto v_reusejp_3583_;
}
v_reusejp_3583_:
{
v___y_3503_ = v___y_3546_;
v___y_3504_ = v___y_3547_;
v___y_3505_ = v___y_3544_;
v___y_3506_ = v___y_3545_;
v___y_3507_ = v_msg_3543_;
v___y_3508_ = v___x_3584_;
goto v___jp_3502_;
}
}
}
}
else
{
lean_del_object(v___x_3572_);
lean_dec(v_tail_3570_);
lean_dec_ref_known(v___x_3568_, 2);
v___y_3523_ = v___y_3546_;
v___y_3524_ = v___y_3544_;
v___y_3525_ = v___y_3547_;
v___y_3526_ = v___y_3545_;
v___y_3527_ = v_msg_3543_;
goto v___jp_3522_;
}
}
}
else
{
lean_dec_ref_known(v___x_3568_, 2);
lean_dec(v_tail_3569_);
v___y_3523_ = v___y_3546_;
v___y_3524_ = v___y_3544_;
v___y_3525_ = v___y_3547_;
v___y_3526_ = v___y_3545_;
v___y_3527_ = v_msg_3543_;
goto v___jp_3522_;
}
}
else
{
lean_dec(v___x_3568_);
v___y_3523_ = v___y_3546_;
v___y_3524_ = v___y_3544_;
v___y_3525_ = v___y_3547_;
v___y_3526_ = v___y_3545_;
v___y_3527_ = v_msg_3543_;
goto v___jp_3522_;
}
}
}
else
{
lean_dec(v___x_3482_);
lean_dec_ref(v_env_3475_);
lean_dec_ref(v___x_3470_);
v_msg_3486_ = v_msg_3543_;
v___y_3487_ = v___y_3544_;
v___y_3488_ = v___y_3545_;
v___y_3489_ = v___y_3546_;
v___y_3490_ = v___y_3547_;
goto v___jp_3485_;
}
}
}
else
{
lean_dec(v___x_3482_);
lean_dec(v___x_3481_);
lean_dec_ref(v_env_3475_);
lean_dec_ref(v___x_3470_);
v_msg_3486_ = v_msg_3543_;
v___y_3487_ = v___y_3544_;
v___y_3488_ = v___y_3545_;
v___y_3489_ = v___y_3546_;
v___y_3490_ = v___y_3547_;
goto v___jp_3485_;
}
}
}
else
{
uint8_t v_tag_3603_; 
lean_dec(v___x_3482_);
lean_dec(v___x_3481_);
lean_dec(v_val_3480_);
lean_dec(v_val_3478_);
lean_dec_ref(v_env_3475_);
lean_dec_ref_known(v___x_3473_, 2);
lean_dec_ref(v___x_3470_);
lean_dec(v_val_3468_);
lean_dec(v_hint_3430_);
lean_dec(v_declName_3429_);
v_tag_3603_ = 1;
struct lean_results_1 _res = {v___y_3483_, v_tag_3603_};
return _res;
}
}
else
{
lean_dec(v___x_3479_);
lean_dec(v_val_3478_);
lean_dec_ref(v_env_3475_);
lean_dec_ref(v___x_3470_);
lean_dec(v_val_3468_);
lean_dec(v_hint_3430_);
v_extraMsg_3442_ = v___x_3473_;
v___y_3443_ = v_a_3431_;
v___y_3444_ = v_a_3432_;
v___y_3445_ = v_a_3433_;
v___y_3446_ = v_a_3434_;
goto v___jp_3441_;
}
}
else
{
lean_dec(v___x_3477_);
lean_dec_ref(v_env_3475_);
lean_dec_ref(v___x_3470_);
lean_dec(v_val_3468_);
lean_dec(v_hint_3430_);
v_extraMsg_3442_ = v___x_3473_;
v___y_3443_ = v_a_3431_;
v___y_3444_ = v_a_3432_;
v___y_3445_ = v_a_3433_;
v___y_3446_ = v_a_3434_;
goto v___jp_3441_;
}
}
else
{
lean_object* v___x_3467_; 
lean_dec(v_hint_3430_);
v___x_3467_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__12, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__12_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__12);
v_extraMsg_3442_ = v___x_3467_;
v___y_3443_ = v_a_3431_;
v___y_3444_ = v_a_3432_;
v___y_3445_ = v_a_3433_;
v___y_3446_ = v_a_3434_;
goto v___jp_3441_;
}
}
}
else
{
lean_object* v___x_3608_; uint8_t v_tag_3609_; 
lean_dec(v___x_3463_);
lean_dec(v_hint_3430_);
lean_dec(v_declName_3429_);
v___x_3608_ = lean_box(0);
v_tag_3609_ = 0;
struct lean_results_1 _res = {v___x_3608_, v_tag_3609_};
return _res;
}
}
v___jp_3441_:
{
lean_object* v___x_3447_; lean_object* v___x_3448_; lean_object* v___x_3449_; lean_object* v___x_3450_; lean_object* v___x_3451_; lean_object* v___x_3452_; lean_object* v___x_3453_; lean_object* v___x_3454_; 
v___x_3447_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_3448_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_3449_ = l_Lean_MessageData_ofConstName(v_declName_3429_, v___x_3440_);
v___x_3450_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3450_, 0, v___x_3448_);
lean_ctor_set(v___x_3450_, 1, v___x_3449_);
v___x_3451_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__1, &l_Lean_Linter_checkDeprecated___closed__1_once, _init_l_Lean_Linter_checkDeprecated___closed__1);
v___x_3452_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3452_, 0, v___x_3450_);
lean_ctor_set(v___x_3452_, 1, v___x_3451_);
v___x_3453_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3453_, 0, v___x_3452_);
lean_ctor_set(v___x_3453_, 1, v_extraMsg_3442_);
v___x_3454_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_3454_, 0, v___x_3447_);
lean_ctor_set(v___x_3454_, 1, v___x_3453_);
return l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__43(v___x_3454_, v___y_3443_, v___y_3444_, v___y_3445_, v___y_3446_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_checkDeprecated___boxed(lean_object* v_declName_3610_, lean_object* v_hint_3611_, lean_object* v_a_3612_, lean_object* v_a_3613_, lean_object* v_a_3614_, lean_object* v_a_3615_, lean_object* v_a_3616_){
_start:
{
lean_object* v_res_3617_; 
{
struct lean_results_1 _res = l_Lean_Linter_checkDeprecated(v_declName_3610_, v_hint_3611_, v_a_3612_, v_a_3613_, v_a_3614_, v_a_3615_);
v_res_3617_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3617_, 0, _res.v0);
}
lean_dec(v_a_3615_);
lean_dec_ref(v_a_3614_);
lean_dec(v_a_3613_);
lean_dec_ref(v_a_3612_);
return v_res_3617_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0_spec__0(lean_object* v_o_3618_, lean_object* v___y_3619_, lean_object* v___y_3620_, lean_object* v___y_3621_, lean_object* v___y_3622_){
_start:
{
return l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0_spec__0___redArg(v_o_3618_, v___y_3622_);
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0_spec__0___boxed(lean_object* v_o_3626_, lean_object* v___y_3627_, lean_object* v___y_3628_, lean_object* v___y_3629_, lean_object* v___y_3630_, lean_object* v___y_3631_){
_start:
{
lean_object* v_res_3632_; 
{
struct lean_results_1 _res = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0_spec__0(v_o_3626_, v___y_3627_, v___y_3628_, v___y_3629_, v___y_3630_);
v_res_3632_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3632_, 0, _res.v0);
}
lean_dec(v___y_3630_);
lean_dec_ref(v___y_3629_);
lean_dec(v___y_3628_);
lean_dec_ref(v___y_3627_);
return v_res_3632_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Linter_checkDeprecated_spec__1(lean_object* v_inst_3633_, lean_object* v_R_3634_, lean_object* v_a_3635_, lean_object* v_b_3636_){
_start:
{
lean_object* v___x_3637_; 
v___x_3637_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Linter_checkDeprecated_spec__1___redArg(v_a_3635_, v_b_3636_);
return v___x_3637_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_checkDeprecatedAt(lean_object* v_ref_3638_, lean_object* v_declName_3639_, lean_object* v_hint_3640_, lean_object* v_a_3641_, lean_object* v_a_3642_, lean_object* v_a_3643_, lean_object* v_a_3644_){
_start:
{
lean_object* v_toCold_3646_; lean_object* v_currRecDepth_3647_; lean_object* v_ref_3648_; uint16_t v_optionFlags_3649_; uint8_t v_suppressElabErrors_3650_; uint8_t v_checkDeprecated_3651_; uint8_t v_isRecordingDeps_3652_; lean_object* v_ref_3653_; lean_object* v___x_3654_; lean_object* v___y_3655_; uint8_t v___y_3656_; 
v_toCold_3646_ = lean_ctor_get(v_a_3643_, 0);
v_currRecDepth_3647_ = lean_ctor_get(v_a_3643_, 1);
v_ref_3648_ = lean_ctor_get(v_a_3643_, 2);
v_optionFlags_3649_ = lean_ctor_get_uint16(v_a_3643_, sizeof(void*)*3);
v_suppressElabErrors_3650_ = lean_ctor_get_uint8(v_a_3643_, sizeof(void*)*3 + 2);
v_checkDeprecated_3651_ = lean_ctor_get_uint8(v_a_3643_, sizeof(void*)*3 + 3);
v_isRecordingDeps_3652_ = lean_ctor_get_uint8(v_a_3643_, sizeof(void*)*3 + 4);
v_ref_3653_ = l_Lean_replaceRef(v_ref_3638_, v_ref_3648_);
lean_inc(v_currRecDepth_3647_);
lean_inc_ref(v_toCold_3646_);
v___x_3654_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_3654_, 0, v_toCold_3646_);
lean_ctor_set(v___x_3654_, 1, v_currRecDepth_3647_);
lean_ctor_set(v___x_3654_, 2, v_ref_3653_);
lean_ctor_set_uint16(v___x_3654_, sizeof(void*)*3, v_optionFlags_3649_);
lean_ctor_set_uint8(v___x_3654_, sizeof(void*)*3 + 2, v_suppressElabErrors_3650_);
lean_ctor_set_uint8(v___x_3654_, sizeof(void*)*3 + 3, v_checkDeprecated_3651_);
lean_ctor_set_uint8(v___x_3654_, sizeof(void*)*3 + 4, v_isRecordingDeps_3652_);
{
struct lean_results_1 _res = l_Lean_Core_shouldCheckDeprecated___redArg(v_ref_3638_, v___x_3654_);
v___y_3655_ = _res.v0;
v___y_3656_ = _res.v1;
}
if (v___y_3656_ == 0)
{
uint8_t v___x_3657_; 
v___x_3657_ = lean_unbox(v___y_3655_);
lean_dec(v___y_3655_);
if (v___x_3657_ == 0)
{
lean_object* v___x_3658_; uint8_t v_tag_3659_; 
lean_dec_ref_known(v___x_3654_, 3);
lean_dec(v_hint_3640_);
lean_dec(v_declName_3639_);
v___x_3658_ = lean_box(0);
v_tag_3659_ = 0;
struct lean_results_1 _res = {v___x_3658_, v_tag_3659_};
return _res;
}
else
{
lean_object* v___y_3660_; uint8_t v___y_3661_; 
{
struct lean_results_1 _res = l_Lean_Linter_checkDeprecated(v_declName_3639_, v_hint_3640_, v_a_3641_, v_a_3642_, v___x_3654_, v_a_3644_);
v___y_3660_ = _res.v0;
v___y_3661_ = _res.v1;
}
lean_dec_ref_known(v___x_3654_, 3);
struct lean_results_1 _res = {v___y_3660_, v___y_3661_};
return _res;
}
}
else
{
uint8_t v_tag_3662_; 
lean_dec_ref_known(v___x_3654_, 3);
lean_dec(v_hint_3640_);
lean_dec(v_declName_3639_);
v_tag_3662_ = 1;
struct lean_results_1 _res = {v___y_3655_, v_tag_3662_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_checkDeprecatedAt___boxed(lean_object* v_ref_3663_, lean_object* v_declName_3664_, lean_object* v_hint_3665_, lean_object* v_a_3666_, lean_object* v_a_3667_, lean_object* v_a_3668_, lean_object* v_a_3669_, lean_object* v_a_3670_){
_start:
{
lean_object* v_res_3671_; 
{
struct lean_results_1 _res = l_Lean_Linter_checkDeprecatedAt(v_ref_3663_, v_declName_3664_, v_hint_3665_, v_a_3666_, v_a_3667_, v_a_3668_, v_a_3669_);
v_res_3671_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3671_, 0, _res.v0);
}
lean_dec(v_a_3669_);
lean_dec_ref(v_a_3668_);
lean_dec(v_a_3667_);
lean_dec_ref(v_a_3666_);
lean_dec(v_ref_3663_);
return v_res_3671_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Linter_mkListRemovalSuggestion_spec__0(size_t v_sz_3672_, size_t v_i_3673_, lean_object* v_bs_3674_){
_start:
{
uint8_t v___x_3675_; 
v___x_3675_ = lean_usize_dec_lt(v_i_3673_, v_sz_3672_);
if (v___x_3675_ == 0)
{
lean_object* v___x_3676_; 
v___x_3676_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3676_, 0, v_bs_3674_);
return v___x_3676_;
}
else
{
lean_object* v_v_3677_; lean_object* v___x_3678_; 
v_v_3677_ = lean_array_uget_borrowed(v_bs_3674_, v_i_3673_);
v___x_3678_ = l_Lean_Syntax_getRange_x3f(v_v_3677_, v___x_3675_);
if (!lean_is_scalar(v___x_3678_))
{
lean_object* v_val_3680_; lean_object* v___x_3681_; lean_object* v_bs_x27_3682_; size_t v___x_3683_; size_t v___x_3684_; lean_object* v___x_3685_; 
v_val_3680_ = lean_ctor_get(v___x_3678_, 0);
lean_inc(v_val_3680_);
lean_dec_ref_known(v___x_3678_, 1);
v___x_3681_ = lean_unsigned_to_nat(0u);
v_bs_x27_3682_ = lean_array_uset(v_bs_3674_, v_i_3673_, v___x_3681_);
v___x_3683_ = ((size_t)1ULL);
v___x_3684_ = lean_usize_add(v_i_3673_, v___x_3683_);
v___x_3685_ = lean_array_uset(v_bs_x27_3682_, v_i_3673_, v_val_3680_);
v_i_3673_ = v___x_3684_;
v_bs_3674_ = v___x_3685_;
goto _start;
}
else
{
lean_object* v___x_3679_; 
lean_dec_ref(v_bs_3674_);
v___x_3679_ = lean_box(0);
return v___x_3679_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Linter_mkListRemovalSuggestion_spec__0___boxed(lean_object* v_sz_3687_, lean_object* v_i_3688_, lean_object* v_bs_3689_){
_start:
{
size_t v_sz_boxed_3690_; size_t v_i_boxed_3691_; lean_object* v_res_3692_; 
v_sz_boxed_3690_ = lean_unbox_usize(v_sz_3687_);
lean_dec(v_sz_3687_);
v_i_boxed_3691_ = lean_unbox_usize(v_i_3688_);
lean_dec(v_i_3688_);
v_res_3692_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Linter_mkListRemovalSuggestion_spec__0(v_sz_boxed_3690_, v_i_boxed_3691_, v_bs_3689_);
return v_res_3692_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_mkListRemovalSuggestion___redArg(lean_object* v_whole_3698_, lean_object* v_elems_3699_, lean_object* v_i_3700_, lean_object* v_a_3701_){
_start:
{
lean_object* v_toCold_3706_; lean_object* v_fileMap_3707_; lean_object* v_source_3708_; uint8_t v___x_3709_; lean_object* v___x_3710_; 
v_toCold_3706_ = lean_ctor_get(v_a_3701_, 0);
v_fileMap_3707_ = lean_ctor_get(v_toCold_3706_, 1);
v_source_3708_ = lean_ctor_get(v_fileMap_3707_, 0);
v___x_3709_ = 1;
v___x_3710_ = l_Lean_Syntax_getSubstring_x3f(v_whole_3698_, v___x_3709_, v___x_3709_);
if (!lean_is_scalar(v___x_3710_))
{
lean_object* v_val_3711_; lean_object* v___x_3713_; uint8_t v_isShared_3714_; uint8_t v_isSharedCheck_3781_; 
v_val_3711_ = lean_ctor_get(v___x_3710_, 0);
v_isSharedCheck_3781_ = !lean_is_exclusive(v___x_3710_);
if (v_isSharedCheck_3781_ == 0)
{
v___x_3713_ = v___x_3710_;
v_isShared_3714_ = v_isSharedCheck_3781_;
goto v_resetjp_3712_;
}
else
{
lean_inc(v_val_3711_);
lean_dec(v___x_3710_);
v___x_3713_ = lean_box(0);
v_isShared_3714_ = v_isSharedCheck_3781_;
goto v_resetjp_3712_;
}
v_resetjp_3712_:
{
lean_object* v_str_3715_; uint8_t v___x_3716_; 
v_str_3715_ = lean_ctor_get(v_val_3711_, 0);
lean_inc_ref(v_str_3715_);
lean_dec(v_val_3711_);
v___x_3716_ = lean_string_dec_eq(v_str_3715_, v_source_3708_);
lean_dec_ref(v_str_3715_);
if (v___x_3716_ == 0)
{
lean_del_object(v___x_3713_);
lean_dec_ref(v_elems_3699_);
lean_dec(v_whole_3698_);
goto v___jp_3703_;
}
else
{
lean_object* v___x_3717_; 
v___x_3717_ = l_Lean_Syntax_getRange_x3f(v_whole_3698_, v___x_3709_);
if (lean_obj_tag(v___x_3717_) == 1)
{
lean_object* v_val_3718_; lean_object* v___x_3720_; uint8_t v_isShared_3721_; uint8_t v_isSharedCheck_3778_; 
v_val_3718_ = lean_ctor_get(v___x_3717_, 0);
v_isSharedCheck_3778_ = !lean_is_exclusive(v___x_3717_);
if (v_isSharedCheck_3778_ == 0)
{
v___x_3720_ = v___x_3717_;
v_isShared_3721_ = v_isSharedCheck_3778_;
goto v_resetjp_3719_;
}
else
{
lean_inc(v_val_3718_);
lean_dec(v___x_3717_);
v___x_3720_ = lean_box(0);
v_isShared_3721_ = v_isSharedCheck_3778_;
goto v_resetjp_3719_;
}
v_resetjp_3719_:
{
lean_object* v_fst_3723_; lean_object* v_snd_3724_; size_t v_sz_3742_; size_t v___x_3743_; lean_object* v___x_3744_; 
v_sz_3742_ = lean_array_size(v_elems_3699_);
v___x_3743_ = ((size_t)0ULL);
v___x_3744_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Linter_mkListRemovalSuggestion_spec__0(v_sz_3742_, v___x_3743_, v_elems_3699_);
if (lean_obj_tag(v___x_3744_) == 1)
{
lean_object* v_val_3745_; lean_object* v___x_3747_; uint8_t v_isShared_3748_; uint8_t v_isSharedCheck_3775_; 
v_val_3745_ = lean_ctor_get(v___x_3744_, 0);
v_isSharedCheck_3775_ = !lean_is_exclusive(v___x_3744_);
if (v_isSharedCheck_3775_ == 0)
{
v___x_3747_ = v___x_3744_;
v_isShared_3748_ = v_isSharedCheck_3775_;
goto v_resetjp_3746_;
}
else
{
lean_inc(v_val_3745_);
lean_dec(v___x_3744_);
v___x_3747_ = lean_box(0);
v_isShared_3748_ = v_isSharedCheck_3775_;
goto v_resetjp_3746_;
}
v_resetjp_3746_:
{
lean_object* v___x_3749_; uint8_t v___x_3750_; 
v___x_3749_ = lean_array_get_size(v_val_3745_);
v___x_3750_ = lean_nat_dec_lt(v_i_3700_, v___x_3749_);
if (v___x_3750_ == 0)
{
lean_object* v___x_3751_; uint8_t v_tag_3752_; 
lean_del_object(v___x_3747_);
lean_dec(v_val_3745_);
lean_del_object(v___x_3720_);
lean_dec(v_val_3718_);
lean_del_object(v___x_3713_);
lean_dec(v_whole_3698_);
v___x_3751_ = lean_box(0);
v_tag_3752_ = 0;
struct lean_results_1 _res = {v___x_3751_, v_tag_3752_};
return _res;
}
else
{
lean_object* v___x_3753_; uint8_t v___x_3754_; 
v___x_3753_ = lean_unsigned_to_nat(1u);
v___x_3754_ = lean_nat_dec_eq(v___x_3749_, v___x_3753_);
if (v___x_3754_ == 0)
{
lean_object* v___x_3755_; lean_object* v___x_3756_; uint8_t v___x_3757_; 
lean_del_object(v___x_3747_);
v___x_3755_ = lean_array_fget_borrowed(v_val_3745_, v_i_3700_);
v___x_3756_ = lean_nat_add(v_i_3700_, v___x_3753_);
v___x_3757_ = lean_nat_dec_lt(v___x_3756_, v___x_3749_);
if (v___x_3757_ == 0)
{
lean_object* v___x_3758_; lean_object* v___x_3759_; lean_object* v___x_3760_; lean_object* v_stop_3761_; lean_object* v_stop_3762_; 
lean_inc(v___x_3755_);
lean_dec(v___x_3756_);
v___x_3758_ = l_Lean_Syntax_instInhabitedRange_default;
v___x_3759_ = lean_nat_sub(v_i_3700_, v___x_3753_);
v___x_3760_ = lean_array_get(v___x_3758_, v_val_3745_, v___x_3759_);
lean_dec(v___x_3759_);
lean_dec(v_val_3745_);
v_stop_3761_ = lean_ctor_get(v___x_3760_, 1);
lean_inc(v_stop_3761_);
lean_dec(v___x_3760_);
v_stop_3762_ = lean_ctor_get(v___x_3755_, 1);
lean_inc(v_stop_3762_);
lean_dec(v___x_3755_);
v_fst_3723_ = v_stop_3761_;
v_snd_3724_ = v_stop_3762_;
goto v___jp_3722_;
}
else
{
lean_object* v_start_3763_; lean_object* v___x_3764_; lean_object* v_start_3765_; 
v_start_3763_ = lean_ctor_get(v___x_3755_, 0);
lean_inc(v_start_3763_);
v___x_3764_ = lean_array_fget(v_val_3745_, v___x_3756_);
lean_dec(v___x_3756_);
lean_dec(v_val_3745_);
v_start_3765_ = lean_ctor_get(v___x_3764_, 0);
lean_inc(v_start_3765_);
lean_dec(v___x_3764_);
v_fst_3723_ = v_start_3763_;
v_snd_3724_ = v_start_3765_;
goto v___jp_3722_;
}
}
else
{
lean_object* v___x_3766_; lean_object* v___x_3767_; lean_object* v___x_3769_; 
lean_dec(v_val_3745_);
lean_del_object(v___x_3720_);
lean_dec(v_val_3718_);
lean_del_object(v___x_3713_);
v___x_3766_ = lean_box(0);
v___x_3767_ = ((lean_object*)(l_Lean_Linter_mkListRemovalSuggestion___redArg___closed__1));
if (v_isShared_3748_ == 0)
{
lean_ctor_set(v___x_3747_, 0, v_whole_3698_);
v___x_3769_ = v___x_3747_;
goto v_reusejp_3768_;
}
else
{
lean_object* v_reuseFailAlloc_3774_; 
v_reuseFailAlloc_3774_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3774_, 0, v_whole_3698_);
v___x_3769_ = v_reuseFailAlloc_3774_;
goto v_reusejp_3768_;
}
v_reusejp_3768_:
{
uint8_t v___x_3770_; lean_object* v___x_3771_; lean_object* v___x_3772_; uint8_t v_tag_3773_; 
v___x_3770_ = 0;
v___x_3771_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_3771_, 0, v___x_3767_);
lean_ctor_set(v___x_3771_, 1, v___x_3769_);
lean_ctor_set(v___x_3771_, 2, v___x_3766_);
lean_ctor_set_uint8(v___x_3771_, sizeof(void*)*3, v___x_3770_);
v___x_3772_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3772_, 0, v___x_3771_);
v_tag_3773_ = 0;
struct lean_results_1 _res = {v___x_3772_, v_tag_3773_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_3776_; uint8_t v_tag_3777_; 
lean_dec(v___x_3744_);
lean_del_object(v___x_3720_);
lean_dec(v_val_3718_);
lean_del_object(v___x_3713_);
lean_dec(v_whole_3698_);
v___x_3776_ = lean_box(0);
v_tag_3777_ = 0;
struct lean_results_1 _res = {v___x_3776_, v_tag_3777_};
return _res;
}
v___jp_3722_:
{
lean_object* v_start_3725_; lean_object* v_stop_3726_; lean_object* v___x_3727_; lean_object* v___x_3728_; lean_object* v___x_3729_; lean_object* v___x_3730_; lean_object* v___x_3731_; lean_object* v___x_3732_; lean_object* v___x_3734_; 
v_start_3725_ = lean_ctor_get(v_val_3718_, 0);
lean_inc(v_start_3725_);
v_stop_3726_ = lean_ctor_get(v_val_3718_, 1);
lean_inc(v_stop_3726_);
lean_dec(v_val_3718_);
v___x_3727_ = lean_string_utf8_extract(v_source_3708_, v_start_3725_, v_fst_3723_);
lean_dec(v_fst_3723_);
lean_dec(v_start_3725_);
v___x_3728_ = lean_string_utf8_extract(v_source_3708_, v_snd_3724_, v_stop_3726_);
lean_dec(v_stop_3726_);
lean_dec(v_snd_3724_);
v___x_3729_ = lean_string_append(v___x_3727_, v___x_3728_);
lean_dec_ref(v___x_3728_);
v___x_3730_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3730_, 0, v___x_3729_);
v___x_3731_ = lean_box(0);
v___x_3732_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_3732_, 0, v___x_3730_);
lean_ctor_set(v___x_3732_, 1, v___x_3731_);
lean_ctor_set(v___x_3732_, 2, v___x_3731_);
lean_ctor_set(v___x_3732_, 3, v___x_3731_);
lean_ctor_set(v___x_3732_, 4, v___x_3731_);
lean_ctor_set(v___x_3732_, 5, v___x_3731_);
if (v_isShared_3721_ == 0)
{
lean_ctor_set(v___x_3720_, 0, v_whole_3698_);
v___x_3734_ = v___x_3720_;
goto v_reusejp_3733_;
}
else
{
lean_object* v_reuseFailAlloc_3741_; 
v_reuseFailAlloc_3741_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3741_, 0, v_whole_3698_);
v___x_3734_ = v_reuseFailAlloc_3741_;
goto v_reusejp_3733_;
}
v_reusejp_3733_:
{
uint8_t v___x_3735_; lean_object* v___x_3736_; lean_object* v___x_3738_; 
v___x_3735_ = 0;
v___x_3736_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_3736_, 0, v___x_3732_);
lean_ctor_set(v___x_3736_, 1, v___x_3734_);
lean_ctor_set(v___x_3736_, 2, v___x_3731_);
lean_ctor_set_uint8(v___x_3736_, sizeof(void*)*3, v___x_3735_);
if (v_isShared_3714_ == 0)
{
lean_ctor_set(v___x_3713_, 0, v___x_3736_);
v___x_3738_ = v___x_3713_;
goto v_reusejp_3737_;
}
else
{
lean_object* v_reuseFailAlloc_3740_; 
v_reuseFailAlloc_3740_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3740_, 0, v___x_3736_);
v___x_3738_ = v_reuseFailAlloc_3740_;
goto v_reusejp_3737_;
}
v_reusejp_3737_:
{
uint8_t v_tag_3739_; 
v_tag_3739_ = 0;
struct lean_results_1 _res = {v___x_3738_, v_tag_3739_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_3779_; uint8_t v_tag_3780_; 
lean_dec(v___x_3717_);
lean_del_object(v___x_3713_);
lean_dec_ref(v_elems_3699_);
lean_dec(v_whole_3698_);
v___x_3779_ = lean_box(0);
v_tag_3780_ = 0;
struct lean_results_1 _res = {v___x_3779_, v_tag_3780_};
return _res;
}
}
}
}
else
{
lean_dec_ref(v_elems_3699_);
lean_dec(v_whole_3698_);
goto v___jp_3703_;
}
v___jp_3703_:
{
lean_object* v___x_3704_; uint8_t v_tag_3705_; 
v___x_3704_ = lean_box(0);
v_tag_3705_ = 0;
struct lean_results_1 _res = {v___x_3704_, v_tag_3705_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_mkListRemovalSuggestion___redArg___boxed(lean_object* v_whole_3782_, lean_object* v_elems_3783_, lean_object* v_i_3784_, lean_object* v_a_3785_, lean_object* v_a_3786_){
_start:
{
lean_object* v_res_3787_; 
{
struct lean_results_1 _res = l_Lean_Linter_mkListRemovalSuggestion___redArg(v_whole_3782_, v_elems_3783_, v_i_3784_, v_a_3785_);
v_res_3787_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3787_, 0, _res.v0);
}
lean_dec_ref(v_a_3785_);
lean_dec(v_i_3784_);
return v_res_3787_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_mkListRemovalSuggestion(lean_object* v_whole_3788_, lean_object* v_elems_3789_, lean_object* v_i_3790_, lean_object* v_a_3791_, lean_object* v_a_3792_){
_start:
{
return l_Lean_Linter_mkListRemovalSuggestion___redArg(v_whole_3788_, v_elems_3789_, v_i_3790_, v_a_3791_);
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_mkListRemovalSuggestion___boxed(lean_object* v_whole_3796_, lean_object* v_elems_3797_, lean_object* v_i_3798_, lean_object* v_a_3799_, lean_object* v_a_3800_, lean_object* v_a_3801_){
_start:
{
lean_object* v_res_3802_; 
{
struct lean_results_1 _res = l_Lean_Linter_mkListRemovalSuggestion(v_whole_3796_, v_elems_3797_, v_i_3798_, v_a_3799_, v_a_3800_);
v_res_3802_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3802_, 0, _res.v0);
}
lean_dec(v_a_3800_);
lean_dec_ref(v_a_3799_);
lean_dec(v_i_3798_);
return v_res_3802_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_ownerType_x3f_spec__0(lean_object* v_declName_3803_, lean_object* v_as_3804_, size_t v_i_3805_, size_t v_stop_3806_){
_start:
{
uint8_t v___x_3807_; 
v___x_3807_ = lean_usize_dec_eq(v_i_3805_, v_stop_3806_);
if (v___x_3807_ == 0)
{
lean_object* v___x_3808_; lean_object* v_projFn_3809_; uint8_t v___x_3810_; 
v___x_3808_ = lean_array_uget_borrowed(v_as_3804_, v_i_3805_);
v_projFn_3809_ = lean_ctor_get(v___x_3808_, 1);
v___x_3810_ = lean_name_eq(v_projFn_3809_, v_declName_3803_);
if (v___x_3810_ == 0)
{
size_t v___x_3811_; size_t v___x_3812_; 
v___x_3811_ = ((size_t)1ULL);
v___x_3812_ = lean_usize_add(v_i_3805_, v___x_3811_);
v_i_3805_ = v___x_3812_;
goto _start;
}
else
{
return v___x_3810_;
}
}
else
{
uint8_t v___x_3814_; 
v___x_3814_ = 0;
return v___x_3814_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_ownerType_x3f_spec__0___boxed(lean_object* v_declName_3815_, lean_object* v_as_3816_, lean_object* v_i_3817_, lean_object* v_stop_3818_){
_start:
{
size_t v_i_boxed_3819_; size_t v_stop_boxed_3820_; uint8_t v_res_3821_; lean_object* v_r_3822_; 
v_i_boxed_3819_ = lean_unbox_usize(v_i_3817_);
lean_dec(v_i_3817_);
v_stop_boxed_3820_ = lean_unbox_usize(v_stop_3818_);
lean_dec(v_stop_3818_);
v_res_3821_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_ownerType_x3f_spec__0(v_declName_3815_, v_as_3816_, v_i_boxed_3819_, v_stop_boxed_3820_);
lean_dec_ref(v_as_3816_);
lean_dec(v_declName_3815_);
v_r_3822_ = lean_box(v_res_3821_);
return v_r_3822_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_ownerType_x3f(lean_object* v_env_3823_, lean_object* v_declName_3824_){
_start:
{
lean_object* v___y_3848_; lean_object* v___x_3865_; 
lean_inc(v_declName_3824_);
v___x_3865_ = l_Lean_Environment_getProjectionFnInfo_x3f(v_env_3823_, v_declName_3824_);
if (!lean_is_scalar(v___x_3865_))
{
lean_object* v_val_3866_; lean_object* v_ctorName_3867_; 
v_val_3866_ = lean_ctor_get(v___x_3865_, 0);
lean_inc(v_val_3866_);
lean_dec_ref_known(v___x_3865_, 1);
v_ctorName_3867_ = lean_ctor_get(v_val_3866_, 0);
lean_inc(v_ctorName_3867_);
lean_dec(v_val_3866_);
v___y_3848_ = v_ctorName_3867_;
goto v___jp_3847_;
}
else
{
lean_inc(v_declName_3824_);
v___y_3848_ = v_declName_3824_;
goto v___jp_3847_;
}
v___jp_3825_:
{
lean_object* v_structName_3826_; lean_object* v___x_3827_; 
v_structName_3826_ = l_Lean_Name_getPrefix(v_declName_3824_);
lean_inc(v_structName_3826_);
v___x_3827_ = l_Lean_getStructureInfo_x3f(v_env_3823_, v_structName_3826_);
if (!lean_is_scalar(v___x_3827_))
{
lean_object* v_val_3829_; lean_object* v___x_3831_; uint8_t v_isShared_3832_; uint8_t v_isSharedCheck_3846_; 
v_val_3829_ = lean_ctor_get(v___x_3827_, 0);
v_isSharedCheck_3846_ = !lean_is_exclusive(v___x_3827_);
if (v_isSharedCheck_3846_ == 0)
{
v___x_3831_ = v___x_3827_;
v_isShared_3832_ = v_isSharedCheck_3846_;
goto v_resetjp_3830_;
}
else
{
lean_inc(v_val_3829_);
lean_dec(v___x_3827_);
v___x_3831_ = lean_box(0);
v_isShared_3832_ = v_isSharedCheck_3846_;
goto v_resetjp_3830_;
}
v_resetjp_3830_:
{
lean_object* v_parentInfo_3833_; lean_object* v___x_3834_; lean_object* v___x_3835_; uint8_t v___x_3836_; 
v_parentInfo_3833_ = lean_ctor_get(v_val_3829_, 3);
lean_inc_ref(v_parentInfo_3833_);
lean_dec(v_val_3829_);
v___x_3834_ = lean_unsigned_to_nat(0u);
v___x_3835_ = lean_array_get_size(v_parentInfo_3833_);
v___x_3836_ = lean_nat_dec_lt(v___x_3834_, v___x_3835_);
if (v___x_3836_ == 0)
{
lean_object* v___x_3837_; 
lean_dec_ref(v_parentInfo_3833_);
lean_del_object(v___x_3831_);
lean_dec(v_structName_3826_);
lean_dec(v_declName_3824_);
v___x_3837_ = lean_box(0);
return v___x_3837_;
}
else
{
if (v___x_3836_ == 0)
{
lean_object* v___x_3838_; 
lean_dec_ref(v_parentInfo_3833_);
lean_del_object(v___x_3831_);
lean_dec(v_structName_3826_);
lean_dec(v_declName_3824_);
v___x_3838_ = lean_box(0);
return v___x_3838_;
}
else
{
size_t v___x_3839_; size_t v___x_3840_; uint8_t v___x_3841_; 
v___x_3839_ = ((size_t)0ULL);
v___x_3840_ = lean_usize_of_nat(v___x_3835_);
v___x_3841_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_ownerType_x3f_spec__0(v_declName_3824_, v_parentInfo_3833_, v___x_3839_, v___x_3840_);
lean_dec_ref(v_parentInfo_3833_);
lean_dec(v_declName_3824_);
if (v___x_3841_ == 0)
{
lean_object* v___x_3842_; 
lean_del_object(v___x_3831_);
lean_dec(v_structName_3826_);
v___x_3842_ = lean_box(0);
return v___x_3842_;
}
else
{
lean_object* v___x_3844_; 
if (v_isShared_3832_ == 0)
{
lean_ctor_set(v___x_3831_, 0, v_structName_3826_);
v___x_3844_ = v___x_3831_;
goto v_reusejp_3843_;
}
else
{
lean_object* v_reuseFailAlloc_3845_; 
v_reuseFailAlloc_3845_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3845_, 0, v_structName_3826_);
v___x_3844_ = v_reuseFailAlloc_3845_;
goto v_reusejp_3843_;
}
v_reusejp_3843_:
{
return v___x_3844_;
}
}
}
}
}
}
else
{
lean_object* v___x_3828_; 
lean_dec(v_structName_3826_);
lean_dec(v_declName_3824_);
v___x_3828_ = lean_box(0);
return v___x_3828_;
}
}
v___jp_3847_:
{
uint8_t v___x_3849_; lean_object* v___x_3850_; 
v___x_3849_ = 0;
v___x_3850_ = l_Lean_Environment_findAsync_x3f(v_env_3823_, v___y_3848_, v___x_3849_);
lean_dec(v___y_3848_);
if (lean_obj_tag(v___x_3850_) == 1)
{
lean_object* v_val_3851_; lean_object* v___x_3853_; uint8_t v_isShared_3854_; uint8_t v_isSharedCheck_3864_; 
v_val_3851_ = lean_ctor_get(v___x_3850_, 0);
v_isSharedCheck_3864_ = !lean_is_exclusive(v___x_3850_);
if (v_isSharedCheck_3864_ == 0)
{
v___x_3853_ = v___x_3850_;
v_isShared_3854_ = v_isSharedCheck_3864_;
goto v_resetjp_3852_;
}
else
{
lean_inc(v_val_3851_);
lean_dec(v___x_3850_);
v___x_3853_ = lean_box(0);
v_isShared_3854_ = v_isSharedCheck_3864_;
goto v_resetjp_3852_;
}
v_resetjp_3852_:
{
uint8_t v_kind_3855_; uint8_t v___x_3856_; uint8_t v___x_3857_; 
v_kind_3855_ = lean_ctor_get_uint8(v_val_3851_, sizeof(void*)*3);
v___x_3856_ = 6;
v___x_3857_ = l_Lean_instBEqConstantKind_beq(v_kind_3855_, v___x_3856_);
if (v___x_3857_ == 0)
{
lean_del_object(v___x_3853_);
lean_dec(v_val_3851_);
goto v___jp_3825_;
}
else
{
lean_object* v___x_3858_; 
v___x_3858_ = l_Lean_AsyncConstantInfo_toConstantInfo(v_val_3851_);
if (lean_ptr_tag(v___x_3858_) == 6)
{
lean_object* v_val_3859_; lean_object* v_induct_3860_; lean_object* v___x_3862_; 
lean_dec(v_declName_3824_);
v_val_3859_ = lean_ctor_get(v___x_3858_, 0);
lean_inc_ref(v_val_3859_);
lean_dec_ref_known(v___x_3858_, 1);
v_induct_3860_ = lean_ctor_get(v_val_3859_, 1);
lean_inc(v_induct_3860_);
lean_dec_ref(v_val_3859_);
if (v_isShared_3854_ == 0)
{
lean_ctor_set(v___x_3853_, 0, v_induct_3860_);
v___x_3862_ = v___x_3853_;
goto v_reusejp_3861_;
}
else
{
lean_object* v_reuseFailAlloc_3863_; 
v_reuseFailAlloc_3863_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3863_, 0, v_induct_3860_);
v___x_3862_ = v_reuseFailAlloc_3863_;
goto v_reusejp_3861_;
}
v_reusejp_3861_:
{
return v___x_3862_;
}
}
else
{
lean_dec_ref(v___x_3858_);
lean_del_object(v___x_3853_);
goto v___jp_3825_;
}
}
}
}
else
{
lean_dec(v___x_3850_);
goto v___jp_3825_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_ownerType_x3f___boxed(lean_object* v_env_3868_, lean_object* v_declName_3869_){
_start:
{
lean_object* v_res_3870_; 
v_res_3870_ = l___private_Lean_Linter_Deprecated_0__Lean_Linter_ownerType_x3f(v_env_3868_, v_declName_3869_);
lean_dec_ref(v_env_3868_);
return v_res_3870_;
}
}
LEAN_EXPORT uint8_t l_Lean_Linter_checkDeprecatedAutomationAttr___lam__0(lean_object* v_env_3871_, uint8_t v___x_3872_, lean_object* v_n_3873_){
_start:
{
uint8_t v___x_3874_; 
lean_inc(v_n_3873_);
v___x_3874_ = l_Lean_Linter_isDeprecated(v_env_3871_, v_n_3873_);
if (v___x_3874_ == 0)
{
lean_object* v___x_3875_; 
v___x_3875_ = l___private_Lean_Linter_Deprecated_0__Lean_Linter_ownerType_x3f(v_env_3871_, v_n_3873_);
if (!lean_is_scalar(v___x_3875_))
{
lean_object* v_val_3876_; uint8_t v___x_3877_; 
v_val_3876_ = lean_ctor_get(v___x_3875_, 0);
lean_inc(v_val_3876_);
lean_dec_ref_known(v___x_3875_, 1);
v___x_3877_ = l_Lean_Linter_isDeprecated(v_env_3871_, v_val_3876_);
return v___x_3877_;
}
else
{
return v___x_3874_;
}
}
else
{
lean_dec(v_n_3873_);
return v___x_3872_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_checkDeprecatedAutomationAttr___lam__0___boxed(lean_object* v_env_3878_, lean_object* v___x_3879_, lean_object* v_n_3880_){
_start:
{
uint8_t v___x_2934__boxed_3881_; uint8_t v_res_3882_; lean_object* v_r_3883_; 
v___x_2934__boxed_3881_ = lean_unbox(v___x_3879_);
v_res_3882_ = l_Lean_Linter_checkDeprecatedAutomationAttr___lam__0(v_env_3878_, v___x_2934__boxed_3881_, v_n_3880_);
lean_dec_ref(v_env_3878_);
v_r_3883_ = lean_box(v_res_3882_);
return v_r_3883_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecatedAutomationAttr___closed__1(void){
_start:
{
lean_object* v___x_3885_; lean_object* v___x_3886_; 
v___x_3885_ = ((lean_object*)(l_Lean_Linter_checkDeprecatedAutomationAttr___closed__0));
v___x_3886_ = l_Lean_stringToMessageData(v___x_3885_);
return v___x_3886_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecatedAutomationAttr___closed__3(void){
_start:
{
lean_object* v___x_3888_; lean_object* v___x_3889_; 
v___x_3888_ = ((lean_object*)(l_Lean_Linter_checkDeprecatedAutomationAttr___closed__2));
v___x_3889_ = l_Lean_stringToMessageData(v___x_3888_);
return v___x_3889_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecatedAutomationAttr___closed__5(void){
_start:
{
lean_object* v___x_3891_; lean_object* v___x_3892_; 
v___x_3891_ = ((lean_object*)(l_Lean_Linter_checkDeprecatedAutomationAttr___closed__4));
v___x_3892_ = l_Lean_stringToMessageData(v___x_3891_);
return v___x_3892_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecatedAutomationAttr___closed__7(void){
_start:
{
lean_object* v___x_3894_; lean_object* v___x_3895_; 
v___x_3894_ = ((lean_object*)(l_Lean_Linter_checkDeprecatedAutomationAttr___closed__6));
v___x_3895_ = l_Lean_stringToMessageData(v___x_3894_);
return v___x_3895_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecatedAutomationAttr___closed__9(void){
_start:
{
lean_object* v___x_3897_; lean_object* v___x_3898_; 
v___x_3897_ = ((lean_object*)(l_Lean_Linter_checkDeprecatedAutomationAttr___closed__8));
v___x_3898_ = l_Lean_stringToMessageData(v___x_3897_);
return v___x_3898_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_checkDeprecatedAutomationAttr(lean_object* v_ref_3899_, lean_object* v_declName_3900_, lean_object* v_attrName_3901_, lean_object* v_removal_x3f_3902_, lean_object* v_a_3903_, lean_object* v_a_3904_, lean_object* v_a_3905_, lean_object* v_a_3906_){
_start:
{
lean_object* v_toCold_3908_; lean_object* v_currRecDepth_3909_; lean_object* v_ref_3910_; uint16_t v_optionFlags_3911_; uint8_t v_suppressElabErrors_3912_; uint8_t v_checkDeprecated_3913_; uint8_t v_isRecordingDeps_3914_; lean_object* v_ref_3915_; lean_object* v___x_3916_; lean_object* v___y_3917_; uint8_t v___y_3918_; lean_object* v___x_3919_; uint8_t v___x_3920_; 
v_toCold_3908_ = lean_ctor_get(v_a_3905_, 0);
v_currRecDepth_3909_ = lean_ctor_get(v_a_3905_, 1);
v_ref_3910_ = lean_ctor_get(v_a_3905_, 2);
v_optionFlags_3911_ = lean_ctor_get_uint16(v_a_3905_, sizeof(void*)*3);
v_suppressElabErrors_3912_ = lean_ctor_get_uint8(v_a_3905_, sizeof(void*)*3 + 2);
v_checkDeprecated_3913_ = lean_ctor_get_uint8(v_a_3905_, sizeof(void*)*3 + 3);
v_isRecordingDeps_3914_ = lean_ctor_get_uint8(v_a_3905_, sizeof(void*)*3 + 4);
v_ref_3915_ = l_Lean_replaceRef(v_ref_3899_, v_ref_3910_);
lean_inc(v_currRecDepth_3909_);
lean_inc_ref(v_toCold_3908_);
v___x_3916_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_3916_, 0, v_toCold_3908_);
lean_ctor_set(v___x_3916_, 1, v_currRecDepth_3909_);
lean_ctor_set(v___x_3916_, 2, v_ref_3915_);
lean_ctor_set_uint16(v___x_3916_, sizeof(void*)*3, v_optionFlags_3911_);
lean_ctor_set_uint8(v___x_3916_, sizeof(void*)*3 + 2, v_suppressElabErrors_3912_);
lean_ctor_set_uint8(v___x_3916_, sizeof(void*)*3 + 3, v_checkDeprecated_3913_);
lean_ctor_set_uint8(v___x_3916_, sizeof(void*)*3 + 4, v_isRecordingDeps_3914_);
{
struct lean_results_1 _res = l_Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0(v_a_3903_, v_a_3904_, v___x_3916_, v_a_3906_);
v___y_3917_ = _res.v0;
v___y_3918_ = _res.v1;
}
v___x_3919_ = l_Lean_Linter_linter_deprecated;
v___x_3920_ = l_Lean_Linter_getLinterValue(v___x_3919_, v___y_3917_);
lean_dec(v___y_3917_);
if (v___x_3920_ == 0)
{
lean_object* v___x_3921_; uint8_t v_tag_3922_; 
lean_dec_ref_known(v___x_3916_, 3);
lean_dec(v_removal_x3f_3902_);
lean_dec(v_attrName_3901_);
lean_dec(v_declName_3900_);
lean_dec(v_ref_3899_);
v___x_3921_ = lean_box(0);
v_tag_3922_ = 0;
struct lean_results_1 _res = {v___x_3921_, v_tag_3922_};
return _res;
}
else
{
lean_object* v___x_3923_; lean_object* v___x_3924_; uint8_t v___x_3925_; lean_object* v_hint_3927_; lean_object* v___y_3928_; lean_object* v___y_3929_; lean_object* v___y_3930_; lean_object* v___y_3931_; uint8_t v_a_3953_; 
v___x_3923_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___x_3916_);
v___x_3924_ = l_Lean_Linter_linter_deprecated_automationAttr;
v___x_3925_ = l_Lean_Option_get___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6(v___x_3923_, v___x_3924_);
lean_dec_ref(v___x_3923_);
if (v___x_3925_ == 0)
{
lean_object* v___x_3964_; uint8_t v_tag_3965_; 
lean_dec_ref_known(v___x_3916_, 3);
lean_dec(v_removal_x3f_3902_);
lean_dec(v_attrName_3901_);
lean_dec(v_declName_3900_);
lean_dec(v_ref_3899_);
v___x_3964_ = lean_box(0);
v_tag_3965_ = 0;
struct lean_results_1 _res = {v___x_3964_, v_tag_3965_};
return _res;
}
else
{
lean_object* v___x_3966_; 
v___x_3966_ = l_Lean_Syntax_getHeadInfo(v_ref_3899_);
if (lean_obj_tag(v___x_3966_) == 0)
{
lean_object* v___x_3967_; lean_object* v_env_3968_; uint8_t v___x_3969_; 
lean_dec_ref_known(v___x_3966_, 4);
v___x_3967_ = lean_st_ref_get(v_a_3906_);
v_env_3968_ = lean_ctor_get(v___x_3967_, 0);
lean_inc_ref(v_env_3968_);
lean_dec(v___x_3967_);
lean_inc(v_declName_3900_);
v___x_3969_ = l_Lean_Linter_isDeprecated(v_env_3968_, v_declName_3900_);
if (v___x_3969_ == 0)
{
lean_object* v___x_3970_; uint8_t v_tag_3971_; 
lean_dec_ref(v_env_3968_);
lean_dec_ref_known(v___x_3916_, 3);
lean_dec(v_removal_x3f_3902_);
lean_dec(v_attrName_3901_);
lean_dec(v_declName_3900_);
lean_dec(v_ref_3899_);
v___x_3970_ = lean_box(0);
v_tag_3971_ = 0;
struct lean_results_1 _res = {v___x_3970_, v_tag_3971_};
return _res;
}
else
{
lean_object* v___x_3972_; lean_object* v___f_3973_; lean_object* v___y_3974_; uint8_t v___y_3975_; 
v___x_3972_ = lean_box(v___x_3925_);
v___f_3973_ = lean_alloc_closure((void*)(l_Lean_Linter_checkDeprecatedAutomationAttr___lam__0___boxed), 3, 2);
lean_closure_set(v___f_3973_, 0, v_env_3968_);
lean_closure_set(v___f_3973_, 1, v___x_3972_);
lean_inc(v_declName_3900_);
{
struct lean_results_1 _res = l_Lean_isAutomationAttrGuardedBy(v_attrName_3901_, v___f_3973_, v_declName_3900_, v_ref_3899_, v___x_3916_, v_a_3906_);
v___y_3974_ = _res.v0;
v___y_3975_ = _res.v1;
}
if (v___y_3975_ == 0)
{
uint8_t v___x_3976_; 
v___x_3976_ = lean_unbox(v___y_3974_);
if (v___x_3976_ == 0)
{
uint8_t v___x_3977_; 
v___x_3977_ = lean_unbox(v___y_3974_);
lean_dec(v___y_3974_);
v_a_3953_ = v___x_3977_;
goto v___jp_3952_;
}
else
{
lean_object* v___x_3978_; uint8_t v_tag_3979_; 
lean_dec(v___y_3974_);
lean_dec_ref_known(v___x_3916_, 3);
lean_dec(v_removal_x3f_3902_);
lean_dec(v_attrName_3901_);
lean_dec(v_declName_3900_);
v___x_3978_ = lean_box(0);
v_tag_3979_ = 0;
struct lean_results_1 _res = {v___x_3978_, v_tag_3979_};
return _res;
}
}
else
{
uint8_t v___x_3980_; 
v___x_3980_ = l_Lean_Exception_isInterrupt(v___y_3974_);
if (v___x_3980_ == 0)
{
uint8_t v___x_3981_; 
lean_inc(v___y_3974_);
v___x_3981_ = l_Lean_Exception_isRuntime(v___y_3974_);
if (v___x_3981_ == 0)
{
lean_dec(v___y_3974_);
v_a_3953_ = v___x_3981_;
goto v___jp_3952_;
}
else
{
uint8_t v_tag_3982_; 
lean_dec_ref_known(v___x_3916_, 3);
lean_dec(v_removal_x3f_3902_);
lean_dec(v_attrName_3901_);
lean_dec(v_declName_3900_);
v_tag_3982_ = 1;
struct lean_results_1 _res = {v___y_3974_, v_tag_3982_};
return _res;
}
}
else
{
uint8_t v_tag_3983_; 
lean_dec_ref_known(v___x_3916_, 3);
lean_dec(v_removal_x3f_3902_);
lean_dec(v_attrName_3901_);
lean_dec(v_declName_3900_);
v_tag_3983_ = 1;
struct lean_results_1 _res = {v___y_3974_, v_tag_3983_};
return _res;
}
}
}
}
else
{
lean_object* v___x_3984_; uint8_t v_tag_3985_; 
lean_dec(v___x_3966_);
lean_dec_ref_known(v___x_3916_, 3);
lean_dec(v_removal_x3f_3902_);
lean_dec(v_attrName_3901_);
lean_dec(v_declName_3900_);
lean_dec(v_ref_3899_);
v___x_3984_ = lean_box(0);
v_tag_3985_ = 0;
struct lean_results_1 _res = {v___x_3984_, v_tag_3985_};
return _res;
}
}
v___jp_3926_:
{
lean_object* v_name_3932_; lean_object* v___x_3933_; lean_object* v___x_3934_; lean_object* v___x_3935_; lean_object* v___x_3936_; lean_object* v___x_3937_; lean_object* v___x_3938_; lean_object* v___x_3939_; lean_object* v___x_3940_; lean_object* v___x_3941_; lean_object* v___x_3942_; lean_object* v___x_3943_; lean_object* v___x_3944_; lean_object* v___x_3945_; lean_object* v___x_3946_; lean_object* v___x_3947_; lean_object* v___x_3948_; lean_object* v___x_3949_; lean_object* v___y_3950_; uint8_t v___y_3951_; 
v_name_3932_ = lean_ctor_get(v___x_3924_, 0);
v___x_3933_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_3934_ = l_Lean_MessageData_ofConstName(v_declName_3900_, v___x_3925_);
v___x_3935_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3935_, 0, v___x_3933_);
lean_ctor_set(v___x_3935_, 1, v___x_3934_);
v___x_3936_ = lean_obj_once(&l_Lean_Linter_checkDeprecatedAutomationAttr___closed__1, &l_Lean_Linter_checkDeprecatedAutomationAttr___closed__1_once, _init_l_Lean_Linter_checkDeprecatedAutomationAttr___closed__1);
v___x_3937_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3937_, 0, v___x_3935_);
lean_ctor_set(v___x_3937_, 1, v___x_3936_);
v___x_3938_ = l_Lean_MessageData_ofName(v_attrName_3901_);
v___x_3939_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3939_, 0, v___x_3937_);
lean_ctor_set(v___x_3939_, 1, v___x_3938_);
v___x_3940_ = lean_obj_once(&l_Lean_Linter_checkDeprecatedAutomationAttr___closed__3, &l_Lean_Linter_checkDeprecatedAutomationAttr___closed__3_once, _init_l_Lean_Linter_checkDeprecatedAutomationAttr___closed__3);
v___x_3941_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3941_, 0, v___x_3939_);
lean_ctor_set(v___x_3941_, 1, v___x_3940_);
v___x_3942_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3942_, 0, v___x_3941_);
lean_ctor_set(v___x_3942_, 1, v_hint_3927_);
v___x_3943_ = lean_obj_once(&l_Lean_Linter_checkDeprecatedAutomationAttr___closed__5, &l_Lean_Linter_checkDeprecatedAutomationAttr___closed__5_once, _init_l_Lean_Linter_checkDeprecatedAutomationAttr___closed__5);
lean_inc(v_name_3932_);
v___x_3944_ = l_Lean_MessageData_ofName(v_name_3932_);
v___x_3945_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3945_, 0, v___x_3943_);
lean_ctor_set(v___x_3945_, 1, v___x_3944_);
v___x_3946_ = lean_obj_once(&l_Lean_Linter_checkDeprecatedAutomationAttr___closed__7, &l_Lean_Linter_checkDeprecatedAutomationAttr___closed__7_once, _init_l_Lean_Linter_checkDeprecatedAutomationAttr___closed__7);
v___x_3947_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3947_, 0, v___x_3945_);
lean_ctor_set(v___x_3947_, 1, v___x_3946_);
v___x_3948_ = l_Lean_MessageData_note(v___x_3947_);
v___x_3949_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3949_, 0, v___x_3942_);
lean_ctor_set(v___x_3949_, 1, v___x_3948_);
{
struct lean_results_1 _res = l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__43(v___x_3949_, v___y_3928_, v___y_3929_, v___y_3930_, v___y_3931_);
v___y_3950_ = _res.v0;
v___y_3951_ = _res.v1;
}
lean_dec_ref(v___y_3930_);
struct lean_results_1 _res = {v___y_3950_, v___y_3951_};
return _res;
}
v___jp_3952_:
{
if (!lean_is_scalar(v_removal_x3f_3902_))
{
lean_object* v_val_3955_; lean_object* v___x_3956_; lean_object* v___x_3957_; lean_object* v___x_3958_; lean_object* v___x_3959_; lean_object* v___x_3960_; lean_object* v___y_3961_; uint8_t v___y_3962_; 
v_val_3955_ = lean_ctor_get(v_removal_x3f_3902_, 0);
lean_inc(v_val_3955_);
lean_dec_ref_known(v_removal_x3f_3902_, 1);
v___x_3956_ = lean_obj_once(&l_Lean_Linter_checkDeprecatedAutomationAttr___closed__9, &l_Lean_Linter_checkDeprecatedAutomationAttr___closed__9_once, _init_l_Lean_Linter_checkDeprecatedAutomationAttr___closed__9);
v___x_3957_ = lean_unsigned_to_nat(1u);
v___x_3958_ = lean_mk_empty_array_with_capacity(v___x_3957_);
v___x_3959_ = lean_array_push(v___x_3958_, v_val_3955_);
v___x_3960_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_MessageData_hint(v___x_3956_, v___x_3959_, v___x_3960_, v___x_3960_, v_a_3953_, v___x_3916_, v_a_3906_);
v___y_3961_ = _res.v0;
v___y_3962_ = _res.v1;
}
lean_dec_ref(v___x_3959_);
if (v___y_3962_ == 0)
{
v_hint_3927_ = v___y_3961_;
v___y_3928_ = v_a_3903_;
v___y_3929_ = v_a_3904_;
v___y_3930_ = v___x_3916_;
v___y_3931_ = v_a_3906_;
goto v___jp_3926_;
}
else
{
uint8_t v_tag_3963_; 
lean_dec_ref_known(v___x_3916_, 3);
lean_dec(v_attrName_3901_);
lean_dec(v_declName_3900_);
v_tag_3963_ = 1;
struct lean_results_1 _res = {v___y_3961_, v_tag_3963_};
return _res;
}
}
else
{
lean_object* v___x_3954_; 
v___x_3954_ = l_Lean_MessageData_nil;
v_hint_3927_ = v___x_3954_;
v___y_3928_ = v_a_3903_;
v___y_3929_ = v_a_3904_;
v___y_3930_ = v___x_3916_;
v___y_3931_ = v_a_3906_;
goto v___jp_3926_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_checkDeprecatedAutomationAttr___boxed(lean_object* v_ref_3986_, lean_object* v_declName_3987_, lean_object* v_attrName_3988_, lean_object* v_removal_x3f_3989_, lean_object* v_a_3990_, lean_object* v_a_3991_, lean_object* v_a_3992_, lean_object* v_a_3993_, lean_object* v_a_3994_){
_start:
{
lean_object* v_res_3995_; 
{
struct lean_results_1 _res = l_Lean_Linter_checkDeprecatedAutomationAttr(v_ref_3986_, v_declName_3987_, v_attrName_3988_, v_removal_x3f_3989_, v_a_3990_, v_a_3991_, v_a_3992_, v_a_3993_);
v_res_3995_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3995_, 0, _res.v0);
}
lean_dec(v_a_3993_);
lean_dec_ref(v_a_3992_);
lean_dec(v_a_3991_);
lean_dec_ref(v_a_3990_);
return v_res_3995_;
}
}
static uint64_t _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__1_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4002_; uint64_t v___x_4003_; 
v___x_4002_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__0_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_));
v___x_4003_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_4002_);
return v___x_4003_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__2_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_(void){
_start:
{
uint64_t v___x_4004_; lean_object* v___x_4005_; lean_object* v___x_4006_; 
v___x_4004_ = lean_uint64_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__1_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__1_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__1_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_);
v___x_4005_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__0_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_));
v___x_4006_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_4006_, 0, v___x_4005_);
lean_ctor_set_uint64(v___x_4006_, sizeof(void*)*1, v___x_4004_);
return v___x_4006_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_(lean_object* v___x_4007_, lean_object* v_ref_4008_, lean_object* v_declName_4009_, lean_object* v___y_4010_, lean_object* v___y_4011_){
_start:
{
lean_object* v___x_4013_; uint8_t v___x_4014_; uint8_t v___x_4015_; lean_object* v___x_4016_; lean_object* v___x_4017_; lean_object* v___x_4018_; lean_object* v___x_4019_; lean_object* v___x_4020_; lean_object* v___x_4021_; lean_object* v___x_4022_; lean_object* v___x_4023_; lean_object* v___x_4024_; lean_object* v___x_4025_; lean_object* v___x_4026_; lean_object* v___x_4027_; lean_object* v___y_4028_; uint8_t v___y_4029_; 
v___x_4013_ = lean_box(1);
v___x_4014_ = 0;
v___x_4015_ = 1;
v___x_4016_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__2_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__2_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__2_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_);
v___x_4017_ = lean_unsigned_to_nat(0u);
v___x_4018_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3);
v___x_4019_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__27_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__27_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__27_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_4020_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__28_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_4021_ = lean_box(0);
lean_inc(v___x_4007_);
v___x_4022_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_4022_, 0, v___x_4016_);
lean_ctor_set(v___x_4022_, 1, v___x_4007_);
lean_ctor_set(v___x_4022_, 2, v___x_4019_);
lean_ctor_set(v___x_4022_, 3, v___x_4020_);
lean_ctor_set(v___x_4022_, 4, v___x_4021_);
lean_ctor_set(v___x_4022_, 5, v___x_4017_);
lean_ctor_set(v___x_4022_, 6, v___x_4021_);
lean_ctor_set_uint8(v___x_4022_, sizeof(void*)*7, v___x_4014_);
lean_ctor_set_uint8(v___x_4022_, sizeof(void*)*7 + 1, v___x_4014_);
lean_ctor_set_uint8(v___x_4022_, sizeof(void*)*7 + 2, v___x_4014_);
lean_ctor_set_uint8(v___x_4022_, sizeof(void*)*7 + 3, v___x_4015_);
v___x_4023_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__29_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__29_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__29_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_4024_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__34_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__34_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__34_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_4025_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__35_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__35_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__35_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_4026_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4026_, 0, v___x_4023_);
lean_ctor_set(v___x_4026_, 1, v___x_4024_);
lean_ctor_set(v___x_4026_, 2, v___x_4007_);
lean_ctor_set(v___x_4026_, 3, v___x_4018_);
lean_ctor_set(v___x_4026_, 4, v___x_4025_);
v___x_4027_ = lean_st_mk_ref(v___x_4026_);
{
struct lean_results_1 _res = l_Lean_Linter_checkDeprecatedAt(v_ref_4008_, v_declName_4009_, v___x_4013_, v___x_4022_, v___x_4027_, v___y_4010_, v___y_4011_);
v___y_4028_ = _res.v0;
v___y_4029_ = _res.v1;
}
lean_dec_ref_known(v___x_4022_, 7);
if (v___y_4029_ == 0)
{
lean_object* v___x_4030_; uint8_t v_tag_4031_; 
v___x_4030_ = lean_st_ref_get(v___x_4027_);
lean_dec(v___x_4027_);
lean_dec(v___x_4030_);
v_tag_4031_ = 0;
struct lean_results_1 _res = {v___y_4028_, v_tag_4031_};
return _res;
}
else
{
lean_dec(v___x_4027_);
struct lean_results_1 _res = {v___y_4028_, v___y_4029_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2____boxed(lean_object* v___x_4032_, lean_object* v_ref_4033_, lean_object* v_declName_4034_, lean_object* v___y_4035_, lean_object* v___y_4036_, lean_object* v___y_4037_){
_start:
{
lean_object* v_res_4038_; 
{
struct lean_results_1 _res = l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_(v___x_4032_, v_ref_4033_, v_declName_4034_, v___y_4035_, v___y_4036_);
v_res_4038_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4038_, 0, _res.v0);
}
lean_dec(v___y_4036_);
lean_dec_ref(v___y_4035_);
lean_dec(v_ref_4033_);
return v_res_4038_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_4042_; lean_object* v___x_4043_; lean_object* v___x_4044_; lean_object* v___x_4045_; uint8_t v_tag_4046_; 
v___f_4042_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_));
v___x_4043_ = l_Lean_Core_checkDeprecatedAtRef;
v___x_4044_ = lean_box(0);
v___x_4045_ = lean_st_ref_swap(v___x_4043_, v___f_4042_);
lean_dec(v___x_4045_);
v_tag_4046_ = 0;
struct lean_results_1 _res = {v___x_4044_, v_tag_4046_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2____boxed(lean_object* v_a_4047_){
_start:
{
lean_object* v_res_4048_; 
{
struct lean_results_1 _res = l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_();
v_res_4048_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4048_, 0, _res.v0);
}
return v_res_4048_;
}
}
lean_object* runtime_initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Linter_Init(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_InfoTree_Main(uint8_t builtin);
lean_object* runtime_initialize_Lean_ExtraModUses(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Hint(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_MapIdx(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
lean_object* runtime_initialize_Std_Time_Format(uint8_t builtin);
lean_object* runtime_initialize_Std_Time_Zoned(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Linter_Deprecated(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Linter_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_InfoTree_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_ExtraModUses(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Hint(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_MapIdx(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Time_Format(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Time_Zoned(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Linter_linter_deprecated = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Linter_linter_deprecated);
lean_dec_ref(res);
res = l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_651724526____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Linter_linter_deprecated_deprecatedTarget = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Linter_linter_deprecated_deprecatedTarget);
lean_dec_ref(res);
res = l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_448960154____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Linter_linter_deprecated_automationAttr = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Linter_linter_deprecated_automationAttr);
lean_dec_ref(res);
res = l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Linter_deprecatedAttr = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Linter_deprecatedAttr);
lean_dec_ref(res);
res = l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Linter_Deprecated(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* initialize_Lean_Linter_Init(uint8_t builtin);
lean_object* initialize_Lean_Elab_InfoTree_Main(uint8_t builtin);
lean_object* initialize_Lean_ExtraModUses(uint8_t builtin);
lean_object* initialize_Lean_Meta_Hint(uint8_t builtin);
lean_object* initialize_Init_Data_List_MapIdx(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
lean_object* initialize_Std_Time_Format(uint8_t builtin);
lean_object* initialize_Std_Time_Zoned(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Linter_Deprecated(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Linter_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_InfoTree_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_ExtraModUses(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Hint(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_MapIdx(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Time_Format(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Time_Zoned(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Linter_Deprecated(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Linter_Deprecated(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Linter_Deprecated(builtin);
}
#ifdef __cplusplus
}
#endif
