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
lean_object* l_Lean_Core_shouldCheckDeprecated___redArg(lean_object*, lean_object*);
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
lean_object* l_Lean_registerParametricAttributeExt___redArg(lean_object*, uint8_t, lean_object*, uint8_t);
lean_object* lean_get_current_time();
lean_object* l_Std_Time_TimeZone_ZoneRules_fixedOffsetZone(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Time_TimeZone_ZoneRules_timezoneAt(lean_object*, lean_object*);
lean_object* lean_int_mul(lean_object*, lean_object*);
lean_object* lean_int_add(lean_object*, lean_object*);
lean_object* l_Std_Time_Duration_ofNanoseconds(lean_object*);
lean_object* l_Std_Time_PlainDateTime_ofWallTime(lean_object*);
lean_object* lean_mk_thunk(lean_object*);
lean_object* lean_thunk_get_own(lean_object*);
lean_object* l_Std_Time_Database_defaultGetLocalZoneRules();
lean_object* l_Std_Time_TimeZone_ZoneRules_findLocalTimeTypeForTimestamp(lean_object*, lean_object*);
lean_object* l_Std_Time_TimeZone_LocalTimeType_getTimeZone(lean_object*);
lean_object* l_Std_Time_PlainDate_toLeanDateString(lean_object*);
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
lean_object* l_Lean_Syntax_ofRange(lean_object*, uint8_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_hint(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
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
lean_object* l_Lean_Meta_isExprDefEqGuarded(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Elab_realizeGlobalConstNoOverloadWithInfo(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
lean_object* l_Lean_registerParametricAttributeForExt___redArg(lean_object*, lean_object*);
lean_object* l_Lean_ParametricAttribute_getParam_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_isProtected(lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_Lean_ParametricAttribute_setParam___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_throwError___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_setEnv___redArg(lean_object*, lean_object*);
lean_object* l_Lean_getStructureInfo_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Environment_findAsync_x3f(lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_instBEqConstantKind_beq(uint8_t, uint8_t);
lean_object* l_Lean_AsyncConstantInfo_toConstantInfo(lean_object*);
lean_object* l_Lean_Environment_getProjectionFnInfo_x3f(lean_object*, lean_object*);
lean_object* l_Rat_ofInt(lean_object*);
lean_object* l_Lean_Syntax_getHeadInfo(lean_object*);
lean_object* l_Lean_isAutomationAttrGuardedBy(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
extern lean_object* l_Lean_Core_checkDeprecatedAtRef;
lean_object* lean_st_ref_swap(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4_();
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
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_651724526____hygCtx___hyg_4_();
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
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_448960154____hygCtx___hyg_4_();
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
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate();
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
static lean_once_cell_t l_Lean_Linter_mkSinceHint___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_mkSinceHint___closed__4;
static const lean_string_object l_Lean_Linter_mkSinceHint___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l_Lean_Linter_mkSinceHint___closed__5 = (const lean_object*)&l_Lean_Linter_mkSinceHint___closed__5_value;
LEAN_EXPORT lean_object* l_Lean_Linter_mkSinceHint(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_mkSinceHint___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_mapIdx_go___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_areTypesReduciblyDefEq_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "_deprecated"};
static const lean_object* l_List_mapIdx_go___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_areTypesReduciblyDefEq_spec__0___closed__0 = (const lean_object*)&l_List_mapIdx_go___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_areTypesReduciblyDefEq_spec__0___closed__0_value;
static const lean_ctor_object l_List_mapIdx_go___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_areTypesReduciblyDefEq_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_mapIdx_go___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_areTypesReduciblyDefEq_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(123, 51, 129, 56, 173, 194, 28, 188)}};
static const lean_object* l_List_mapIdx_go___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_areTypesReduciblyDefEq_spec__0___closed__1 = (const lean_object*)&l_List_mapIdx_go___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_areTypesReduciblyDefEq_spec__0___closed__1_value;
LEAN_EXPORT lean_object* l_List_mapIdx_go___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_areTypesReduciblyDefEq_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapIdx_go___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_areTypesReduciblyDefEq_spec__0___boxed(lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_areTypesReduciblyDefEq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_areTypesReduciblyDefEq___closed__0 = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_areTypesReduciblyDefEq___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_areTypesReduciblyDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__2_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15_spec__20___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15_spec__20___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9___redArg___boxed(lean_object*, lean_object*);
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__10___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__10___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__10___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__10(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__5(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__45___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__45___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49_spec__51_spec__53(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49_spec__51_spec__53___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49_spec__51___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49_spec__51___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49_spec__51___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49_spec__51(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49_spec__51___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Private declaration `"};
static const lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__0 = (const lean_object*)&l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__0_value;
static lean_once_cell_t l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__1;
static const lean_string_object l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 167, .m_capacity = 167, .m_length = 166, .m_data = "` accessed publicly; this is allowed only because the `backward.privateInPublic` option is enabled. \n\nDisable `backward.privateInPublic.warn` to silence this warning."};
static const lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__2 = (const lean_object*)&l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__2_value;
static lean_once_cell_t l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__3;
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_find_x3f___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__40(lean_object*);
LEAN_EXPORT lean_object* l_List_find_x3f___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__40___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22___lam__0___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25___closed__0 = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25___closed__0_value;
static const lean_closure_object l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22___lam__0___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49_spec__51___closed__0_value)} };
static const lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25___closed__1 = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22_spec__28___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22_spec__28___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22___closed__0 = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_firstM_go___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__23(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_firstM_go___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__23___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__24(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__24___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15___closed__0 = (const lean_object*)&l_Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__43_spec__47_spec__50(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__43_spec__47_spec__50___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__43_spec__47(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__43_spec__47___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__43(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__43___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__42___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__42___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7___lam__0___boxed, .m_arity = 7, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7___closed__0 = (const lean_object*)&l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__0_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 134, .m_capacity = 134, .m_length = 133, .m_data = "`[deprecated]` attribute should specify the date or library version at which the deprecation was introduced, using `(since := \"...\")`"};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__0_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__0_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__1_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__1_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__2_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 83, .m_capacity = 83, .m_length = 82, .m_data = "`[deprecated]` attribute should specify either a new name or a deprecation message"};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__2_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__2_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__3_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__2_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value)}};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__3_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__3_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__4_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__4_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_;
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
static lean_once_cell_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__13_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__13_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_;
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
static lean_once_cell_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__19_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__19_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__20_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = " +typeChanged"};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__20_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__20_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__21_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__20_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value)}};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__21_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__21_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__22_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "+typeChanged"};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__22_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__22_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__23_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__22_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value)}};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__23_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__23_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__24_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__24_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__25_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__25_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_;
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
static lean_once_cell_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__38_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__38_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_;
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
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22_spec__28(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22_spec__28___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15_spec__20(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15_spec__20___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__26(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__26___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__29(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__29___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__27_spec__32(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__27_spec__32___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__30_spec__36(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__30_spec__36___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__45(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__45___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__42(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Linter_mkReplacementHint___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_mkReplacementHint___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_mkReplacementHint(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_mkReplacementHint___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_beq___at___00List_beq___at___00Lean_Linter_mkIdentHint_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_beq___at___00List_beq___at___00Lean_Linter_mkIdentHint_spec__0_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_beq___at___00Lean_Linter_mkIdentHint_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_beq___at___00Lean_Linter_mkIdentHint_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_mkIdentHint(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_mkIdentHint___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Linter_checkDeprecated_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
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
static lean_once_cell_t l_Lean_Linter_checkDeprecated___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_checkDeprecated___closed__11;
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
LEAN_EXPORT lean_object* l_Lean_Linter_checkDeprecated(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_checkDeprecated___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Linter_checkDeprecated_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_checkDeprecatedAt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_checkDeprecatedAt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Linter_mkListRemovalSuggestion_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Linter_mkListRemovalSuggestion_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Linter_mkListRemovalSuggestion___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___closed__0_value)}};
static const lean_object* l_Lean_Linter_mkListRemovalSuggestion___redArg___closed__0 = (const lean_object*)&l_Lean_Linter_mkListRemovalSuggestion___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Linter_mkListRemovalSuggestion___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*6 + 0, .m_other = 6, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Linter_mkListRemovalSuggestion___redArg___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Linter_mkListRemovalSuggestion___redArg___closed__1 = (const lean_object*)&l_Lean_Linter_mkListRemovalSuggestion___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Linter_mkListRemovalSuggestion___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_mkListRemovalSuggestion___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_mkListRemovalSuggestion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Linter_checkDeprecatedAutomationAttr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_checkDeprecatedAutomationAttr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__0_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 24, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 1, 1, 0),LEAN_SCALAR_PTR_LITERAL(1, 1, 0, 1, 1, 1, 2, 1),LEAN_SCALAR_PTR_LITERAL(1, 1, 1, 0, 1, 0, 0, 0)}};
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__0_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__0_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__1_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static uint64_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__1_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__2_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__2_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_;
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2____boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))} };
static const lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2__value;
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__spec__0(lean_object* v_name_1_, lean_object* v_decl_2_, lean_object* v_ref_3_){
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
lean_object* v___x_13_; uint8_t v_isShared_14_; uint8_t v_isSharedCheck_19_; 
v_isSharedCheck_19_ = !lean_is_exclusive(v___x_11_);
if (v_isSharedCheck_19_ == 0)
{
lean_object* v_unused_20_; 
v_unused_20_ = lean_ctor_get(v___x_11_, 0);
lean_dec(v_unused_20_);
v___x_13_ = v___x_11_;
v_isShared_14_ = v_isSharedCheck_19_;
goto v_resetjp_12_;
}
else
{
lean_dec(v___x_11_);
v___x_13_ = lean_box(0);
v_isShared_14_ = v_isSharedCheck_19_;
goto v_resetjp_12_;
}
v_resetjp_12_:
{
lean_object* v___x_15_; lean_object* v___x_17_; 
lean_inc(v_defValue_5_);
v___x_15_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_15_, 0, v_name_1_);
lean_ctor_set(v___x_15_, 1, v_defValue_5_);
if (v_isShared_14_ == 0)
{
lean_ctor_set(v___x_13_, 0, v___x_15_);
v___x_17_ = v___x_13_;
goto v_reusejp_16_;
}
else
{
lean_object* v_reuseFailAlloc_18_; 
v_reuseFailAlloc_18_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_18_, 0, v___x_15_);
v___x_17_ = v_reuseFailAlloc_18_;
goto v_reusejp_16_;
}
v_reusejp_16_:
{
return v___x_17_;
}
}
}
else
{
lean_object* v_a_21_; lean_object* v___x_23_; uint8_t v_isShared_24_; uint8_t v_isSharedCheck_28_; 
lean_dec(v_name_1_);
v_a_21_ = lean_ctor_get(v___x_11_, 0);
v_isSharedCheck_28_ = !lean_is_exclusive(v___x_11_);
if (v_isSharedCheck_28_ == 0)
{
v___x_23_ = v___x_11_;
v_isShared_24_ = v_isSharedCheck_28_;
goto v_resetjp_22_;
}
else
{
lean_inc(v_a_21_);
lean_dec(v___x_11_);
v___x_23_ = lean_box(0);
v_isShared_24_ = v_isSharedCheck_28_;
goto v_resetjp_22_;
}
v_resetjp_22_:
{
lean_object* v___x_26_; 
if (v_isShared_24_ == 0)
{
v___x_26_ = v___x_23_;
goto v_reusejp_25_;
}
else
{
lean_object* v_reuseFailAlloc_27_; 
v_reuseFailAlloc_27_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_27_, 0, v_a_21_);
v___x_26_ = v_reuseFailAlloc_27_;
goto v_reusejp_25_;
}
v_reusejp_25_:
{
return v___x_26_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_29_, lean_object* v_decl_30_, lean_object* v_ref_31_, lean_object* v_a_32_){
_start:
{
lean_object* v_res_33_; 
v_res_33_ = l_Lean_Option_register___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__spec__0(v_name_29_, v_decl_30_, v_ref_31_);
lean_dec_ref(v_decl_30_);
return v_res_33_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_53_; lean_object* v___x_54_; lean_object* v___x_55_; lean_object* v___x_56_; 
v___x_53_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__2_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4_));
v___x_54_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4_));
v___x_55_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4_));
v___x_56_ = l_Lean_Option_register___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__spec__0(v___x_53_, v___x_54_, v___x_55_);
return v___x_56_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4____boxed(lean_object* v_a_57_){
_start:
{
lean_object* v_res_58_; 
v_res_58_ = l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4_();
return v_res_58_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_651724526____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; 
v___x_77_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_Deprecated_651724526____hygCtx___hyg_4_));
v___x_78_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__3_00___x40_Lean_Linter_Deprecated_651724526____hygCtx___hyg_4_));
v___x_79_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_Deprecated_651724526____hygCtx___hyg_4_));
v___x_80_ = l_Lean_Option_register___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__spec__0(v___x_77_, v___x_78_, v___x_79_);
return v___x_80_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_651724526____hygCtx___hyg_4____boxed(lean_object* v_a_81_){
_start:
{
lean_object* v_res_82_; 
v_res_82_ = l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_651724526____hygCtx___hyg_4_();
return v_res_82_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_448960154____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_101_; lean_object* v___x_102_; lean_object* v___x_103_; lean_object* v___x_104_; 
v___x_101_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_Deprecated_448960154____hygCtx___hyg_4_));
v___x_102_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__3_00___x40_Lean_Linter_Deprecated_448960154____hygCtx___hyg_4_));
v___x_103_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_Deprecated_448960154____hygCtx___hyg_4_));
v___x_104_ = l_Lean_Option_register___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4__spec__0(v___x_101_, v___x_102_, v___x_103_);
return v___x_104_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_448960154____hygCtx___hyg_4____boxed(lean_object* v_a_105_){
_start:
{
lean_object* v_res_106_; 
v_res_106_ = l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_448960154____hygCtx___hyg_4_();
return v_res_106_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate_spec__1(lean_object* v_a_111_){
_start:
{
lean_object* v___x_112_; 
v___x_112_ = lean_nat_to_int(v_a_111_);
return v___x_112_;
}
}
LEAN_EXPORT lean_object* l_Int_cast___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate_spec__2(lean_object* v_a_113_){
_start:
{
lean_object* v___x_114_; 
v___x_114_ = l_Rat_ofInt(v_a_113_);
return v___x_114_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___lam__0___closed__0(void){
_start:
{
lean_object* v___x_115_; lean_object* v___x_116_; 
v___x_115_ = lean_unsigned_to_nat(1000000000u);
v___x_116_ = lean_nat_to_int(v___x_115_);
return v___x_116_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___lam__0(lean_object* v_tz_117_, lean_object* v_a_118_, lean_object* v___x_119_, lean_object* v_x_120_){
_start:
{
lean_object* v_offset_121_; lean_object* v_second_122_; lean_object* v_nano_123_; lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; lean_object* v_nanos_127_; lean_object* v___x_128_; lean_object* v_nanos_129_; lean_object* v___x_130_; lean_object* v___x_131_; lean_object* v___x_132_; 
v_offset_121_ = lean_ctor_get(v_tz_117_, 0);
v_second_122_ = lean_ctor_get(v_a_118_, 0);
v_nano_123_ = lean_ctor_get(v_a_118_, 1);
v___x_124_ = lean_nat_to_int(v___x_119_);
v___x_125_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___lam__0___closed__0, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___lam__0___closed__0_once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___lam__0___closed__0);
v___x_126_ = lean_int_mul(v_second_122_, v___x_125_);
v_nanos_127_ = lean_int_add(v___x_126_, v_nano_123_);
lean_dec(v___x_126_);
v___x_128_ = lean_int_mul(v_offset_121_, v___x_125_);
v_nanos_129_ = lean_int_add(v___x_128_, v___x_124_);
lean_dec(v___x_124_);
lean_dec(v___x_128_);
v___x_130_ = lean_int_add(v_nanos_127_, v_nanos_129_);
lean_dec(v_nanos_129_);
lean_dec(v_nanos_127_);
v___x_131_ = l_Std_Time_Duration_ofNanoseconds(v___x_130_);
lean_dec(v___x_130_);
v___x_132_ = l_Std_Time_PlainDateTime_ofWallTime(v___x_131_);
return v___x_132_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___lam__0___boxed(lean_object* v_tz_133_, lean_object* v_a_134_, lean_object* v___x_135_, lean_object* v_x_136_){
_start:
{
lean_object* v_res_137_; 
v_res_137_ = l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___lam__0(v_tz_133_, v_a_134_, v___x_135_, v_x_136_);
lean_dec_ref(v_a_134_);
lean_dec_ref(v_tz_133_);
return v_res_137_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___closed__0(void){
_start:
{
lean_object* v___x_138_; lean_object* v___x_139_; 
v___x_138_ = lean_unsigned_to_nat(0u);
v___x_139_ = lean_nat_to_int(v___x_138_);
return v___x_139_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___closed__3(void){
_start:
{
lean_object* v___x_143_; lean_object* v___x_144_; lean_object* v___x_145_; 
v___x_143_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___closed__2));
v___x_144_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___closed__0, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___closed__0_once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___closed__0);
v___x_145_ = l_Std_Time_TimeZone_ZoneRules_fixedOffsetZone(v___x_144_, v___x_143_, v___x_143_);
return v___x_145_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate(){
_start:
{
lean_object* v___x_172_; 
v___x_172_ = lean_get_current_time();
if (lean_ptr_tag(v___x_172_) == 0)
{
lean_object* v_a_173_; lean_object* v___x_174_; 
v_a_173_ = lean_ctor_get(v___x_172_, 0);
lean_inc(v_a_173_);
lean_dec_ref_known(v___x_172_, 1);
v___x_174_ = l_Std_Time_Database_defaultGetLocalZoneRules();
if (lean_ptr_tag(v___x_174_) == 0)
{
lean_object* v_a_175_; lean_object* v___x_177_; uint8_t v_isShared_178_; uint8_t v_isSharedCheck_197_; 
v_a_175_ = lean_ctor_get(v___x_174_, 0);
v_isSharedCheck_197_ = !lean_is_exclusive(v___x_174_);
if (v_isSharedCheck_197_ == 0)
{
v___x_177_ = v___x_174_;
v_isShared_178_ = v_isSharedCheck_197_;
goto v_resetjp_176_;
}
else
{
lean_inc(v_a_175_);
lean_dec(v___x_174_);
v___x_177_ = lean_box(0);
v_isShared_178_ = v_isSharedCheck_197_;
goto v_resetjp_176_;
}
v_resetjp_176_:
{
lean_object* v___x_179_; lean_object* v___x_180_; lean_object* v_offset_181_; lean_object* v_second_182_; lean_object* v_nano_183_; lean_object* v___x_184_; lean_object* v___x_185_; lean_object* v___x_186_; lean_object* v_nanos_187_; lean_object* v___x_188_; lean_object* v_nanos_189_; lean_object* v___x_190_; lean_object* v___x_191_; lean_object* v___x_192_; lean_object* v_date_193_; lean_object* v___x_195_; 
v___x_179_ = l_Std_Time_TimeZone_ZoneRules_findLocalTimeTypeForTimestamp(v_a_175_, v_a_173_);
v___x_180_ = l_Std_Time_TimeZone_LocalTimeType_getTimeZone(v___x_179_);
lean_dec_ref(v___x_179_);
v_offset_181_ = lean_ctor_get(v___x_180_, 0);
lean_inc(v_offset_181_);
lean_dec_ref(v___x_180_);
v_second_182_ = lean_ctor_get(v_a_173_, 0);
lean_inc(v_second_182_);
v_nano_183_ = lean_ctor_get(v_a_173_, 1);
lean_inc(v_nano_183_);
lean_dec(v_a_173_);
v___x_184_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___closed__0, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___closed__0_once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___closed__0);
v___x_185_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___lam__0___closed__0, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___lam__0___closed__0_once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___lam__0___closed__0);
v___x_186_ = lean_int_mul(v_second_182_, v___x_185_);
lean_dec(v_second_182_);
v_nanos_187_ = lean_int_add(v___x_186_, v_nano_183_);
lean_dec(v_nano_183_);
lean_dec(v___x_186_);
v___x_188_ = lean_int_mul(v_offset_181_, v___x_185_);
lean_dec(v_offset_181_);
v_nanos_189_ = lean_int_add(v___x_188_, v___x_184_);
lean_dec(v___x_188_);
v___x_190_ = lean_int_add(v_nanos_187_, v_nanos_189_);
lean_dec(v_nanos_189_);
lean_dec(v_nanos_187_);
v___x_191_ = l_Std_Time_Duration_ofNanoseconds(v___x_190_);
lean_dec(v___x_190_);
v___x_192_ = l_Std_Time_PlainDateTime_ofWallTime(v___x_191_);
v_date_193_ = lean_ctor_get(v___x_192_, 0);
lean_inc_ref(v_date_193_);
lean_dec_ref(v___x_192_);
if (v_isShared_178_ == 0)
{
lean_ctor_set(v___x_177_, 0, v_date_193_);
v___x_195_ = v___x_177_;
goto v_reusejp_194_;
}
else
{
lean_object* v_reuseFailAlloc_196_; 
v_reuseFailAlloc_196_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_196_, 0, v_date_193_);
v___x_195_ = v_reuseFailAlloc_196_;
goto v_reusejp_194_;
}
v_reusejp_194_:
{
return v___x_195_;
}
}
}
else
{
lean_dec_ref_known(v___x_174_, 1);
lean_dec(v_a_173_);
goto v___jp_147_;
}
}
else
{
lean_dec_ref_known(v___x_172_, 1);
goto v___jp_147_;
}
v___jp_147_:
{
lean_object* v___x_148_; 
v___x_148_ = lean_get_current_time();
if (lean_ptr_tag(v___x_148_) == 0)
{
lean_object* v_a_149_; lean_object* v___x_151_; uint8_t v_isShared_152_; uint8_t v_isSharedCheck_163_; 
v_a_149_ = lean_ctor_get(v___x_148_, 0);
v_isSharedCheck_163_ = !lean_is_exclusive(v___x_148_);
if (v_isSharedCheck_163_ == 0)
{
v___x_151_ = v___x_148_;
v_isShared_152_ = v_isSharedCheck_163_;
goto v_resetjp_150_;
}
else
{
lean_inc(v_a_149_);
lean_dec(v___x_148_);
v___x_151_ = lean_box(0);
v_isShared_152_ = v_isSharedCheck_163_;
goto v_resetjp_150_;
}
v_resetjp_150_:
{
lean_object* v___x_153_; lean_object* v___x_154_; lean_object* v_tz_155_; lean_object* v___f_156_; lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v_date_159_; lean_object* v___x_161_; 
v___x_153_ = lean_unsigned_to_nat(0u);
v___x_154_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___closed__3, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___closed__3_once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___closed__3);
v_tz_155_ = l_Std_Time_TimeZone_ZoneRules_timezoneAt(v___x_154_, v_a_149_);
v___f_156_ = lean_alloc_closure((void*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___lam__0___boxed), 4, 3);
lean_closure_set(v___f_156_, 0, v_tz_155_);
lean_closure_set(v___f_156_, 1, v_a_149_);
lean_closure_set(v___f_156_, 2, v___x_153_);
v___x_157_ = lean_mk_thunk(v___f_156_);
v___x_158_ = lean_thunk_get_own(v___x_157_);
lean_dec_ref(v___x_157_);
v_date_159_ = lean_ctor_get(v___x_158_, 0);
lean_inc_ref(v_date_159_);
lean_dec(v___x_158_);
if (v_isShared_152_ == 0)
{
lean_ctor_set(v___x_151_, 0, v_date_159_);
v___x_161_ = v___x_151_;
goto v_reusejp_160_;
}
else
{
lean_object* v_reuseFailAlloc_162_; 
v_reuseFailAlloc_162_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_162_, 0, v_date_159_);
v___x_161_ = v_reuseFailAlloc_162_;
goto v_reusejp_160_;
}
v_reusejp_160_:
{
return v___x_161_;
}
}
}
else
{
lean_object* v_a_164_; lean_object* v___x_166_; uint8_t v_isShared_167_; uint8_t v_isSharedCheck_171_; 
v_a_164_ = lean_ctor_get(v___x_148_, 0);
v_isSharedCheck_171_ = !lean_is_exclusive(v___x_148_);
if (v_isSharedCheck_171_ == 0)
{
v___x_166_ = v___x_148_;
v_isShared_167_ = v_isSharedCheck_171_;
goto v_resetjp_165_;
}
else
{
lean_inc(v_a_164_);
lean_dec(v___x_148_);
v___x_166_ = lean_box(0);
v_isShared_167_ = v_isSharedCheck_171_;
goto v_resetjp_165_;
}
v_resetjp_165_:
{
lean_object* v___x_169_; 
if (v_isShared_167_ == 0)
{
v___x_169_ = v___x_166_;
goto v_reusejp_168_;
}
else
{
lean_object* v_reuseFailAlloc_170_; 
v_reuseFailAlloc_170_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_170_, 0, v_a_164_);
v___x_169_ = v_reuseFailAlloc_170_;
goto v_reusejp_168_;
}
v_reusejp_168_:
{
return v___x_169_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate___boxed(lean_object* v_a_198_){
_start:
{
lean_object* v_res_199_; 
v_res_199_ = l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate();
return v_res_199_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate_spec__0(lean_object* v_a_200_){
_start:
{
lean_object* v___x_201_; lean_object* v___x_202_; 
v___x_201_ = lean_nat_to_int(v_a_200_);
v___x_202_ = l_Rat_ofInt(v___x_201_);
return v___x_202_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_mkSinceHint___lam__0(lean_object* v___x_204_, lean_object* v_x_205_){
_start:
{
lean_object* v___x_206_; lean_object* v___x_207_; 
v___x_206_ = ((lean_object*)(l_Lean_Linter_mkSinceHint___lam__0___closed__0));
v___x_207_ = lean_string_append(v___x_206_, v___x_204_);
return v___x_207_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_mkSinceHint___lam__0___boxed(lean_object* v___x_208_, lean_object* v_x_209_){
_start:
{
lean_object* v_res_210_; 
v_res_210_ = l_Lean_Linter_mkSinceHint___lam__0(v___x_208_, v_x_209_);
lean_dec_ref(v_x_209_);
lean_dec_ref(v___x_208_);
return v_res_210_;
}
}
static lean_object* _init_l_Lean_Linter_mkSinceHint___closed__4(void){
_start:
{
lean_object* v___x_216_; lean_object* v___x_217_; 
v___x_216_ = ((lean_object*)(l_Lean_Linter_mkSinceHint___closed__3));
v___x_217_ = l_Lean_MessageData_ofFormat(v___x_216_);
return v___x_217_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_mkSinceHint(lean_object* v_stx_219_, lean_object* v_a_220_, lean_object* v_a_221_){
_start:
{
uint8_t v___x_223_; lean_object* v___x_224_; 
v___x_223_ = 1;
v___x_224_ = l_Lean_Syntax_getTailPos_x3f(v_stx_219_, v___x_223_);
if (lean_obj_tag(v___x_224_) == 1)
{
lean_object* v_val_225_; lean_object* v___x_227_; uint8_t v_isShared_228_; uint8_t v_isSharedCheck_273_; 
v_val_225_ = lean_ctor_get(v___x_224_, 0);
v_isSharedCheck_273_ = !lean_is_exclusive(v___x_224_);
if (v_isSharedCheck_273_ == 0)
{
v___x_227_ = v___x_224_;
v_isShared_228_ = v_isSharedCheck_273_;
goto v_resetjp_226_;
}
else
{
lean_inc(v_val_225_);
lean_dec(v___x_224_);
v___x_227_ = lean_box(0);
v_isShared_228_ = v_isSharedCheck_273_;
goto v_resetjp_226_;
}
v_resetjp_226_:
{
lean_object* v_ref_229_; lean_object* v___x_230_; 
v_ref_229_ = lean_ctor_get(v_a_220_, 2);
v___x_230_ = l___private_Lean_Linter_Deprecated_0__Lean_Linter_currentDate();
if (lean_ptr_tag(v___x_230_) == 0)
{
lean_object* v_a_231_; lean_object* v___x_232_; lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v___x_235_; lean_object* v___x_236_; lean_object* v___f_237_; lean_object* v___x_238_; lean_object* v___x_239_; lean_object* v___x_240_; lean_object* v___x_241_; lean_object* v___x_242_; lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v___x_246_; 
v_a_231_ = lean_ctor_get(v___x_230_, 0);
lean_inc(v_a_231_);
lean_dec_ref_known(v___x_230_, 1);
v___x_232_ = ((lean_object*)(l_Lean_Linter_mkSinceHint___closed__0));
v___x_233_ = l_Std_Time_PlainDate_toLeanDateString(v_a_231_);
v___x_234_ = lean_string_append(v___x_232_, v___x_233_);
lean_dec_ref(v___x_233_);
v___x_235_ = ((lean_object*)(l_Lean_Linter_mkSinceHint___closed__1));
v___x_236_ = lean_string_append(v___x_234_, v___x_235_);
lean_inc_ref(v___x_236_);
v___f_237_ = lean_alloc_closure((void*)(l_Lean_Linter_mkSinceHint___lam__0___boxed), 2, 1);
lean_closure_set(v___f_237_, 0, v___x_236_);
v___x_238_ = lean_obj_once(&l_Lean_Linter_mkSinceHint___closed__4, &l_Lean_Linter_mkSinceHint___closed__4_once, _init_l_Lean_Linter_mkSinceHint___closed__4);
v___x_239_ = ((lean_object*)(l_Lean_Linter_mkSinceHint___closed__5));
v___x_240_ = lean_string_append(v___x_239_, v___x_236_);
v___x_241_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_241_, 0, v___x_240_);
v___x_242_ = lean_box(0);
v___x_243_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_243_, 0, v___x_236_);
v___x_244_ = l_Lean_MessageData_ofFormat(v___x_243_);
if (v_isShared_228_ == 0)
{
lean_ctor_set(v___x_227_, 0, v___x_244_);
v___x_246_ = v___x_227_;
goto v_reusejp_245_;
}
else
{
lean_object* v_reuseFailAlloc_260_; 
v_reuseFailAlloc_260_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_260_, 0, v___x_244_);
v___x_246_ = v_reuseFailAlloc_260_;
goto v_reusejp_245_;
}
v_reusejp_245_:
{
lean_object* v___x_247_; lean_object* v___x_248_; lean_object* v___x_249_; lean_object* v___x_250_; lean_object* v___x_251_; uint8_t v___x_252_; lean_object* v___x_253_; lean_object* v___x_254_; lean_object* v___x_255_; lean_object* v___x_256_; lean_object* v___x_257_; uint8_t v___x_258_; lean_object* v___x_259_; 
v___x_247_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_247_, 0, v___f_237_);
v___x_248_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_248_, 0, v___x_241_);
lean_ctor_set(v___x_248_, 1, v___x_242_);
lean_ctor_set(v___x_248_, 2, v___x_242_);
lean_ctor_set(v___x_248_, 3, v___x_242_);
lean_ctor_set(v___x_248_, 4, v___x_246_);
lean_ctor_set(v___x_248_, 5, v___x_247_);
lean_inc(v_val_225_);
v___x_249_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_249_, 0, v_val_225_);
lean_ctor_set(v___x_249_, 1, v_val_225_);
v___x_250_ = l_Lean_Syntax_ofRange(v___x_249_, v___x_223_);
v___x_251_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_251_, 0, v___x_250_);
v___x_252_ = 4;
v___x_253_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_253_, 0, v___x_248_);
lean_ctor_set(v___x_253_, 1, v___x_251_);
lean_ctor_set(v___x_253_, 2, v___x_242_);
lean_ctor_set_uint8(v___x_253_, sizeof(void*)*3, v___x_252_);
v___x_254_ = lean_unsigned_to_nat(1u);
v___x_255_ = lean_mk_empty_array_with_capacity(v___x_254_);
v___x_256_ = lean_array_push(v___x_255_, v___x_253_);
v___x_257_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_257_, 0, v_stx_219_);
v___x_258_ = 0;
v___x_259_ = l_Lean_MessageData_hint(v___x_238_, v___x_256_, v___x_257_, v___x_242_, v___x_258_, v_a_220_, v_a_221_);
lean_dec_ref(v___x_256_);
return v___x_259_;
}
}
else
{
lean_object* v_a_261_; lean_object* v___x_263_; uint8_t v_isShared_264_; uint8_t v_isSharedCheck_272_; 
lean_del_object(v___x_227_);
lean_dec(v_val_225_);
lean_dec(v_stx_219_);
v_a_261_ = lean_ctor_get(v___x_230_, 0);
v_isSharedCheck_272_ = !lean_is_exclusive(v___x_230_);
if (v_isSharedCheck_272_ == 0)
{
v___x_263_ = v___x_230_;
v_isShared_264_ = v_isSharedCheck_272_;
goto v_resetjp_262_;
}
else
{
lean_inc(v_a_261_);
lean_dec(v___x_230_);
v___x_263_ = lean_box(0);
v_isShared_264_ = v_isSharedCheck_272_;
goto v_resetjp_262_;
}
v_resetjp_262_:
{
lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v___x_267_; lean_object* v___x_268_; lean_object* v___x_270_; 
v___x_265_ = lean_io_error_to_string(v_a_261_);
v___x_266_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_266_, 0, v___x_265_);
v___x_267_ = l_Lean_MessageData_ofFormat(v___x_266_);
lean_inc(v_ref_229_);
v___x_268_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_268_, 0, v_ref_229_);
lean_ctor_set(v___x_268_, 1, v___x_267_);
if (v_isShared_264_ == 0)
{
lean_ctor_set(v___x_263_, 0, v___x_268_);
v___x_270_ = v___x_263_;
goto v_reusejp_269_;
}
else
{
lean_object* v_reuseFailAlloc_271_; 
v_reuseFailAlloc_271_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_271_, 0, v___x_268_);
v___x_270_ = v_reuseFailAlloc_271_;
goto v_reusejp_269_;
}
v_reusejp_269_:
{
return v___x_270_;
}
}
}
}
}
else
{
lean_object* v___x_274_; lean_object* v___x_275_; 
lean_dec(v___x_224_);
lean_dec(v_stx_219_);
v___x_274_ = l_Lean_MessageData_nil;
v___x_275_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_275_, 0, v___x_274_);
return v___x_275_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_mkSinceHint___boxed(lean_object* v_stx_276_, lean_object* v_a_277_, lean_object* v_a_278_, lean_object* v_a_279_){
_start:
{
lean_object* v_res_280_; 
v_res_280_ = l_Lean_Linter_mkSinceHint(v_stx_276_, v_a_277_, v_a_278_);
lean_dec(v_a_278_);
lean_dec_ref(v_a_277_);
return v_res_280_;
}
}
LEAN_EXPORT lean_object* l_List_mapIdx_go___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_areTypesReduciblyDefEq_spec__0(lean_object* v_a_284_, lean_object* v_a_285_){
_start:
{
if (!lean_is_scalar(v_a_284_))
{
lean_object* v_tail_287_; lean_object* v___x_288_; lean_object* v___x_289_; lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; 
v_tail_287_ = lean_ctor_get(v_a_284_, 1);
v___x_288_ = lean_array_get_size(v_a_285_);
v___x_289_ = ((lean_object*)(l_List_mapIdx_go___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_areTypesReduciblyDefEq_spec__0___closed__1));
v___x_290_ = l_Lean_Name_num___override(v___x_289_, v___x_288_);
v___x_291_ = l_Lean_mkLevelParam(v___x_290_);
v___x_292_ = lean_array_push(v_a_285_, v___x_291_);
v_a_284_ = v_tail_287_;
v_a_285_ = v___x_292_;
goto _start;
}
else
{
lean_object* v___x_286_; 
v___x_286_ = lean_array_to_list(v_a_285_);
return v___x_286_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapIdx_go___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_areTypesReduciblyDefEq_spec__0___boxed(lean_object* v_a_294_, lean_object* v_a_295_){
_start:
{
lean_object* v_res_296_; 
v_res_296_ = l_List_mapIdx_go___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_areTypesReduciblyDefEq_spec__0(v_a_294_, v_a_295_);
lean_dec(v_a_294_);
return v_res_296_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_areTypesReduciblyDefEq(lean_object* v_decl_u2081_299_, lean_object* v_decl_u2082_300_, lean_object* v_a_301_, lean_object* v_a_302_, lean_object* v_a_303_, lean_object* v_a_304_){
_start:
{
lean_object* v___y_307_; lean_object* v_levelParams_324_; lean_object* v_levelParams_325_; lean_object* v___x_326_; lean_object* v___x_327_; uint8_t v___x_328_; 
v_levelParams_324_ = lean_ctor_get(v_decl_u2081_299_, 1);
v_levelParams_325_ = lean_ctor_get(v_decl_u2082_300_, 1);
v___x_326_ = l_List_lengthTR___redArg(v_levelParams_324_);
v___x_327_ = l_List_lengthTR___redArg(v_levelParams_325_);
v___x_328_ = lean_nat_dec_eq(v___x_326_, v___x_327_);
lean_dec(v___x_327_);
lean_dec(v___x_326_);
if (v___x_328_ == 0)
{
lean_object* v___x_329_; lean_object* v___x_330_; 
v___x_329_ = lean_box(v___x_328_);
v___x_330_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_330_, 0, v___x_329_);
return v___x_330_;
}
else
{
lean_object* v___x_331_; uint8_t v_transparency_332_; lean_object* v___x_333_; lean_object* v_levels_334_; lean_object* v_type_u2081_335_; lean_object* v_type_u2082_336_; uint8_t v___x_337_; uint8_t v___x_338_; 
v___x_331_ = l_Lean_Meta_Context_config(v_a_301_);
v_transparency_332_ = lean_ctor_get_uint8(v___x_331_, 9);
lean_dec_ref(v___x_331_);
v___x_333_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_areTypesReduciblyDefEq___closed__0));
v_levels_334_ = l_List_mapIdx_go___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_areTypesReduciblyDefEq_spec__0(v_levelParams_324_, v___x_333_);
v_type_u2081_335_ = l_Lean_ConstantVal_instantiateTypeLevelParams(v_decl_u2081_299_, v_levels_334_);
v_type_u2082_336_ = l_Lean_ConstantVal_instantiateTypeLevelParams(v_decl_u2082_300_, v_levels_334_);
lean_dec(v_levels_334_);
v___x_337_ = 2;
v___x_338_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_332_, v___x_337_);
if (v___x_338_ == 0)
{
lean_object* v_keyedConfig_339_; uint8_t v_trackZetaDelta_340_; lean_object* v_zetaDeltaSet_341_; lean_object* v_lctx_342_; lean_object* v_localInstances_343_; lean_object* v_defEqCtx_x3f_344_; lean_object* v_synthPendingDepth_345_; lean_object* v_customCanUnfoldPredicate_x3f_346_; uint8_t v_univApprox_347_; uint8_t v_inTypeClassResolution_348_; uint8_t v_cacheInferType_349_; lean_object* v___x_350_; lean_object* v___x_351_; lean_object* v___x_352_; 
v_keyedConfig_339_ = lean_ctor_get(v_a_301_, 0);
v_trackZetaDelta_340_ = lean_ctor_get_uint8(v_a_301_, sizeof(void*)*7);
v_zetaDeltaSet_341_ = lean_ctor_get(v_a_301_, 1);
v_lctx_342_ = lean_ctor_get(v_a_301_, 2);
v_localInstances_343_ = lean_ctor_get(v_a_301_, 3);
v_defEqCtx_x3f_344_ = lean_ctor_get(v_a_301_, 4);
v_synthPendingDepth_345_ = lean_ctor_get(v_a_301_, 5);
v_customCanUnfoldPredicate_x3f_346_ = lean_ctor_get(v_a_301_, 6);
v_univApprox_347_ = lean_ctor_get_uint8(v_a_301_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_348_ = lean_ctor_get_uint8(v_a_301_, sizeof(void*)*7 + 2);
v_cacheInferType_349_ = lean_ctor_get_uint8(v_a_301_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_339_);
v___x_350_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_337_, v_keyedConfig_339_);
lean_inc(v_customCanUnfoldPredicate_x3f_346_);
lean_inc(v_synthPendingDepth_345_);
lean_inc(v_defEqCtx_x3f_344_);
lean_inc_ref(v_localInstances_343_);
lean_inc_ref(v_lctx_342_);
lean_inc(v_zetaDeltaSet_341_);
v___x_351_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_351_, 0, v___x_350_);
lean_ctor_set(v___x_351_, 1, v_zetaDeltaSet_341_);
lean_ctor_set(v___x_351_, 2, v_lctx_342_);
lean_ctor_set(v___x_351_, 3, v_localInstances_343_);
lean_ctor_set(v___x_351_, 4, v_defEqCtx_x3f_344_);
lean_ctor_set(v___x_351_, 5, v_synthPendingDepth_345_);
lean_ctor_set(v___x_351_, 6, v_customCanUnfoldPredicate_x3f_346_);
lean_ctor_set_uint8(v___x_351_, sizeof(void*)*7, v_trackZetaDelta_340_);
lean_ctor_set_uint8(v___x_351_, sizeof(void*)*7 + 1, v_univApprox_347_);
lean_ctor_set_uint8(v___x_351_, sizeof(void*)*7 + 2, v_inTypeClassResolution_348_);
lean_ctor_set_uint8(v___x_351_, sizeof(void*)*7 + 3, v_cacheInferType_349_);
v___x_352_ = l_Lean_Meta_isExprDefEqGuarded(v_type_u2081_335_, v_type_u2082_336_, v___x_351_, v_a_302_, v_a_303_, v_a_304_);
lean_dec_ref_known(v___x_351_, 7);
v___y_307_ = v___x_352_;
goto v___jp_306_;
}
else
{
lean_object* v___x_353_; 
v___x_353_ = l_Lean_Meta_isExprDefEqGuarded(v_type_u2081_335_, v_type_u2082_336_, v_a_301_, v_a_302_, v_a_303_, v_a_304_);
v___y_307_ = v___x_353_;
goto v___jp_306_;
}
}
v___jp_306_:
{
if (lean_ptr_tag(v___y_307_) == 0)
{
lean_object* v_a_308_; lean_object* v___x_310_; uint8_t v_isShared_311_; uint8_t v_isSharedCheck_315_; 
v_a_308_ = lean_ctor_get(v___y_307_, 0);
v_isSharedCheck_315_ = !lean_is_exclusive(v___y_307_);
if (v_isSharedCheck_315_ == 0)
{
v___x_310_ = v___y_307_;
v_isShared_311_ = v_isSharedCheck_315_;
goto v_resetjp_309_;
}
else
{
lean_inc(v_a_308_);
lean_dec(v___y_307_);
v___x_310_ = lean_box(0);
v_isShared_311_ = v_isSharedCheck_315_;
goto v_resetjp_309_;
}
v_resetjp_309_:
{
lean_object* v___x_313_; 
if (v_isShared_311_ == 0)
{
v___x_313_ = v___x_310_;
goto v_reusejp_312_;
}
else
{
lean_object* v_reuseFailAlloc_314_; 
v_reuseFailAlloc_314_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_314_, 0, v_a_308_);
v___x_313_ = v_reuseFailAlloc_314_;
goto v_reusejp_312_;
}
v_reusejp_312_:
{
return v___x_313_;
}
}
}
else
{
lean_object* v_a_316_; lean_object* v___x_318_; uint8_t v_isShared_319_; uint8_t v_isSharedCheck_323_; 
v_a_316_ = lean_ctor_get(v___y_307_, 0);
v_isSharedCheck_323_ = !lean_is_exclusive(v___y_307_);
if (v_isSharedCheck_323_ == 0)
{
v___x_318_ = v___y_307_;
v_isShared_319_ = v_isSharedCheck_323_;
goto v_resetjp_317_;
}
else
{
lean_inc(v_a_316_);
lean_dec(v___y_307_);
v___x_318_ = lean_box(0);
v_isShared_319_ = v_isSharedCheck_323_;
goto v_resetjp_317_;
}
v_resetjp_317_:
{
lean_object* v___x_321_; 
if (v_isShared_319_ == 0)
{
v___x_321_ = v___x_318_;
goto v_reusejp_320_;
}
else
{
lean_object* v_reuseFailAlloc_322_; 
v_reuseFailAlloc_322_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_322_, 0, v_a_316_);
v___x_321_ = v_reuseFailAlloc_322_;
goto v_reusejp_320_;
}
v_reusejp_320_:
{
return v___x_321_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_areTypesReduciblyDefEq___boxed(lean_object* v_decl_u2081_354_, lean_object* v_decl_u2082_355_, lean_object* v_a_356_, lean_object* v_a_357_, lean_object* v_a_358_, lean_object* v_a_359_, lean_object* v_a_360_){
_start:
{
lean_object* v_res_361_; 
v_res_361_ = l___private_Lean_Linter_Deprecated_0__Lean_Linter_areTypesReduciblyDefEq(v_decl_u2081_354_, v_decl_u2082_355_, v_a_356_, v_a_357_, v_a_358_, v_a_359_);
lean_dec(v_a_359_);
lean_dec_ref(v_a_358_);
lean_dec(v_a_357_);
lean_dec_ref(v_a_356_);
lean_dec_ref(v_decl_u2082_355_);
lean_dec_ref(v_decl_u2081_354_);
return v_res_361_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__0(void){
_start:
{
lean_object* v___x_362_; 
v___x_362_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_362_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__1(void){
_start:
{
lean_object* v___x_363_; lean_object* v___x_364_; 
v___x_363_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__0);
v___x_364_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_364_, 0, v___x_363_);
return v___x_364_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg(){
_start:
{
lean_object* v___x_366_; 
v___x_366_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__1);
return v___x_366_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___boxed(lean_object* v___dummy_367_){
_start:
{
lean_object* v_res_368_; 
v_res_368_ = l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg();
return v_res_368_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___closed__0(void){
_start:
{
lean_object* v___x_369_; 
v___x_369_ = l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg();
return v___x_369_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4(lean_object* v_00_u03b2_370_){
_start:
{
lean_object* v___x_371_; 
v___x_371_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___closed__0);
return v___x_371_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6(lean_object* v_opts_372_, lean_object* v_opt_373_){
_start:
{
lean_object* v_name_374_; lean_object* v_defValue_375_; lean_object* v_map_376_; lean_object* v___x_377_; 
v_name_374_ = lean_ctor_get(v_opt_373_, 0);
v_defValue_375_ = lean_ctor_get(v_opt_373_, 1);
v_map_376_ = lean_ctor_get(v_opts_372_, 0);
v___x_377_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_376_, v_name_374_);
if (!lean_is_scalar(v___x_377_))
{
lean_object* v_val_379_; 
v_val_379_ = lean_ctor_get(v___x_377_, 0);
lean_inc(v_val_379_);
lean_dec_ref_known(v___x_377_, 1);
if (lean_obj_tag(v_val_379_) == 1)
{
uint8_t v_v_380_; 
v_v_380_ = lean_ctor_get_uint8(v_val_379_, 0);
lean_dec_ref_known(v_val_379_, 0);
return v_v_380_;
}
else
{
uint8_t v___x_381_; 
lean_dec(v_val_379_);
v___x_381_ = lean_unbox(v_defValue_375_);
return v___x_381_;
}
}
else
{
uint8_t v___x_378_; 
v___x_378_ = lean_unbox(v_defValue_375_);
return v___x_378_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6___boxed(lean_object* v_opts_382_, lean_object* v_opt_383_){
_start:
{
uint8_t v_res_384_; lean_object* v_r_385_; 
v_res_384_ = l_Lean_Option_get___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6(v_opts_382_, v_opt_383_);
lean_dec_ref(v_opt_383_);
lean_dec_ref(v_opts_382_);
v_r_385_ = lean_box(v_res_384_);
return v_r_385_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__8(lean_object* v_x_386_, lean_object* v_x_387_){
_start:
{
if (!lean_is_scalar(v_x_386_))
{
if (!lean_is_scalar(v_x_387_))
{
lean_object* v_val_391_; lean_object* v_val_392_; uint8_t v___x_393_; 
v_val_391_ = lean_ctor_get(v_x_386_, 0);
v_val_392_ = lean_ctor_get(v_x_387_, 0);
v___x_393_ = lean_name_eq(v_val_391_, v_val_392_);
return v___x_393_;
}
else
{
uint8_t v___x_390_; 
v___x_390_ = 0;
return v___x_390_;
}
}
else
{
if (!lean_is_scalar(v_x_387_))
{
uint8_t v___x_389_; 
v___x_389_ = 0;
return v___x_389_;
}
else
{
uint8_t v___x_388_; 
v___x_388_ = 1;
return v___x_388_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__8___boxed(lean_object* v_x_394_, lean_object* v_x_395_){
_start:
{
uint8_t v_res_396_; lean_object* v_r_397_; 
v_res_396_ = l_instBEqOption_beq___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__8(v_x_394_, v_x_395_);
lean_dec(v_x_395_);
lean_dec(v_x_394_);
v_r_397_ = lean_box(v_res_396_);
return v_r_397_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(lean_object* v_env_398_, lean_object* v_n_399_, lean_object* v_x_400_){
_start:
{
uint8_t v___x_401_; uint8_t v___x_402_; 
v___x_401_ = 1;
v___x_402_ = l_Lean_Environment_contains(v_env_398_, v_n_399_, v___x_401_);
return v___x_402_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2____boxed(lean_object* v_env_403_, lean_object* v_n_404_, lean_object* v_x_405_){
_start:
{
uint8_t v_res_406_; lean_object* v_r_407_; 
v_res_406_ = l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(v_env_403_, v_n_404_, v_x_405_);
lean_dec_ref(v_x_405_);
lean_dec(v_n_404_);
lean_dec_ref(v_env_403_);
v_r_407_ = lean_box(v_res_406_);
return v_r_407_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__1_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(lean_object* v_x_409_){
_start:
{
lean_object* v___x_410_; 
v___x_410_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__1___closed__0_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
return v___x_410_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__1_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2____boxed(lean_object* v_x_411_){
_start:
{
lean_object* v_res_412_; 
v_res_412_ = l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__1_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(v_x_411_);
lean_dec_ref(v_x_411_);
return v_res_412_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__2_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(lean_object* v_x_413_, lean_object* v_x_414_, lean_object* v_x_415_, lean_object* v___y_416_){
_start:
{
lean_object* v___x_418_; lean_object* v___x_419_; 
v___x_418_ = lean_box(0);
v___x_419_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_419_, 0, v___x_418_);
return v___x_419_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__2_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2____boxed(lean_object* v_x_420_, lean_object* v_x_421_, lean_object* v_x_422_, lean_object* v___y_423_, lean_object* v___y_424_){
_start:
{
lean_object* v_res_425_; 
v_res_425_ = l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__2_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(v_x_420_, v_x_421_, v_x_422_, v___y_423_);
lean_dec(v___y_423_);
lean_dec_ref(v_x_422_);
lean_dec_ref(v_x_421_);
lean_dec(v_x_420_);
return v_res_425_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__0(void){
_start:
{
lean_object* v___x_426_; lean_object* v___x_427_; 
v___x_426_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__0);
v___x_427_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_427_, 0, v___x_426_);
return v___x_427_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__1(void){
_start:
{
lean_object* v___x_428_; lean_object* v___x_429_; lean_object* v___x_430_; 
v___x_428_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__0);
v___x_429_ = lean_unsigned_to_nat(0u);
v___x_430_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_430_, 0, v___x_429_);
lean_ctor_set(v___x_430_, 1, v___x_429_);
lean_ctor_set(v___x_430_, 2, v___x_429_);
lean_ctor_set(v___x_430_, 3, v___x_429_);
lean_ctor_set(v___x_430_, 4, v___x_428_);
lean_ctor_set(v___x_430_, 5, v___x_428_);
lean_ctor_set(v___x_430_, 6, v___x_428_);
lean_ctor_set(v___x_430_, 7, v___x_428_);
lean_ctor_set(v___x_430_, 8, v___x_428_);
lean_ctor_set(v___x_430_, 9, v___x_428_);
lean_ctor_set(v___x_430_, 10, v___x_428_);
return v___x_430_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__2(void){
_start:
{
lean_object* v___x_431_; lean_object* v___x_432_; lean_object* v___x_433_; 
v___x_431_ = lean_unsigned_to_nat(32u);
v___x_432_ = lean_mk_empty_array_with_capacity(v___x_431_);
v___x_433_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_433_, 0, v___x_432_);
return v___x_433_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3(void){
_start:
{
size_t v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; 
v___x_434_ = ((size_t)5ULL);
v___x_435_ = lean_unsigned_to_nat(0u);
v___x_436_ = lean_unsigned_to_nat(32u);
v___x_437_ = lean_mk_empty_array_with_capacity(v___x_436_);
v___x_438_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__2);
v___x_439_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_439_, 0, v___x_438_);
lean_ctor_set(v___x_439_, 1, v___x_437_);
lean_ctor_set(v___x_439_, 2, v___x_435_);
lean_ctor_set(v___x_439_, 3, v___x_435_);
lean_ctor_set_usize(v___x_439_, 4, v___x_434_);
return v___x_439_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__4(void){
_start:
{
lean_object* v___x_440_; lean_object* v___x_441_; lean_object* v___x_442_; lean_object* v___x_443_; 
v___x_440_ = lean_box(1);
v___x_441_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3);
v___x_442_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__0);
v___x_443_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_443_, 0, v___x_442_);
lean_ctor_set(v___x_443_, 1, v___x_441_);
lean_ctor_set(v___x_443_, 2, v___x_440_);
return v___x_443_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0(lean_object* v_msgData_444_, lean_object* v___y_445_, lean_object* v___y_446_){
_start:
{
lean_object* v___x_448_; lean_object* v_toCold_449_; lean_object* v_env_450_; lean_object* v_options_451_; uint8_t v___x_452_; lean_object* v_env_453_; lean_object* v___x_454_; lean_object* v___x_455_; lean_object* v___x_456_; lean_object* v___x_457_; lean_object* v___x_458_; 
v___x_448_ = lean_st_ref_get(v___y_446_);
v_toCold_449_ = lean_ctor_get(v___y_445_, 0);
v_env_450_ = lean_ctor_get(v___x_448_, 0);
lean_inc_ref(v_env_450_);
lean_dec(v___x_448_);
v_options_451_ = lean_ctor_get(v_toCold_449_, 2);
v___x_452_ = 0;
v_env_453_ = l_Lean_Environment_setRecordingDeps(v_env_450_, v___x_452_);
v___x_454_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__1);
v___x_455_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__4);
lean_inc_ref(v_options_451_);
v___x_456_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_456_, 0, v_env_453_);
lean_ctor_set(v___x_456_, 1, v___x_454_);
lean_ctor_set(v___x_456_, 2, v___x_455_);
lean_ctor_set(v___x_456_, 3, v_options_451_);
v___x_457_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_457_, 0, v___x_456_);
lean_ctor_set(v___x_457_, 1, v_msgData_444_);
v___x_458_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_458_, 0, v___x_457_);
return v___x_458_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object* v_msgData_459_, lean_object* v___y_460_, lean_object* v___y_461_, lean_object* v___y_462_){
_start:
{
lean_object* v_res_463_; 
v_res_463_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0(v_msgData_459_, v___y_460_, v___y_461_);
lean_dec(v___y_461_);
lean_dec_ref(v___y_460_);
return v_res_463_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0(uint8_t v_suppressElabErrors_472_, lean_object* v_x_473_){
_start:
{
if (lean_obj_tag(v_x_473_) == 1)
{
lean_object* v_pre_474_; 
v_pre_474_ = lean_ctor_get(v_x_473_, 0);
switch(lean_obj_tag(v_pre_474_))
{
case 1:
{
lean_object* v_pre_475_; 
v_pre_475_ = lean_ctor_get(v_pre_474_, 0);
switch(lean_obj_tag(v_pre_475_))
{
case 0:
{
lean_object* v_str_476_; lean_object* v_str_477_; lean_object* v___x_478_; uint8_t v___x_479_; 
v_str_476_ = lean_ctor_get(v_x_473_, 1);
v_str_477_ = lean_ctor_get(v_pre_474_, 1);
v___x_478_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0___closed__0));
v___x_479_ = lean_string_dec_eq(v_str_477_, v___x_478_);
if (v___x_479_ == 0)
{
lean_object* v___x_480_; uint8_t v___x_481_; 
v___x_480_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0___closed__1));
v___x_481_ = lean_string_dec_eq(v_str_477_, v___x_480_);
if (v___x_481_ == 0)
{
return v___x_481_;
}
else
{
lean_object* v___x_482_; uint8_t v___x_483_; 
v___x_482_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0___closed__2));
v___x_483_ = lean_string_dec_eq(v_str_476_, v___x_482_);
if (v___x_483_ == 0)
{
return v___x_483_;
}
else
{
return v_suppressElabErrors_472_;
}
}
}
else
{
lean_object* v___x_484_; uint8_t v___x_485_; 
v___x_484_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0___closed__3));
v___x_485_ = lean_string_dec_eq(v_str_476_, v___x_484_);
if (v___x_485_ == 0)
{
return v___x_485_;
}
else
{
return v_suppressElabErrors_472_;
}
}
}
case 1:
{
lean_object* v_pre_486_; 
v_pre_486_ = lean_ctor_get(v_pre_475_, 0);
if (lean_obj_tag(v_pre_486_) == 0)
{
lean_object* v_str_487_; lean_object* v_str_488_; lean_object* v_str_489_; lean_object* v___x_490_; uint8_t v___x_491_; 
v_str_487_ = lean_ctor_get(v_x_473_, 1);
v_str_488_ = lean_ctor_get(v_pre_474_, 1);
v_str_489_ = lean_ctor_get(v_pre_475_, 1);
v___x_490_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0___closed__4));
v___x_491_ = lean_string_dec_eq(v_str_489_, v___x_490_);
if (v___x_491_ == 0)
{
return v___x_491_;
}
else
{
lean_object* v___x_492_; uint8_t v___x_493_; 
v___x_492_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0___closed__5));
v___x_493_ = lean_string_dec_eq(v_str_488_, v___x_492_);
if (v___x_493_ == 0)
{
return v___x_493_;
}
else
{
lean_object* v___x_494_; uint8_t v___x_495_; 
v___x_494_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0___closed__6));
v___x_495_ = lean_string_dec_eq(v_str_487_, v___x_494_);
if (v___x_495_ == 0)
{
return v___x_495_;
}
else
{
return v_suppressElabErrors_472_;
}
}
}
}
else
{
uint8_t v___x_496_; 
v___x_496_ = 0;
return v___x_496_;
}
}
default: 
{
uint8_t v___x_497_; 
v___x_497_ = 0;
return v___x_497_;
}
}
}
case 0:
{
lean_object* v_str_498_; lean_object* v___x_499_; uint8_t v___x_500_; 
v_str_498_ = lean_ctor_get(v_x_473_, 1);
v___x_499_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0___closed__7));
v___x_500_ = lean_string_dec_eq(v_str_498_, v___x_499_);
if (v___x_500_ == 0)
{
return v___x_500_;
}
else
{
return v_suppressElabErrors_472_;
}
}
default: 
{
uint8_t v___x_501_; 
v___x_501_ = 0;
return v___x_501_;
}
}
}
else
{
uint8_t v___x_502_; 
v___x_502_ = 0;
return v___x_502_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0___boxed(lean_object* v_suppressElabErrors_503_, lean_object* v_x_504_){
_start:
{
uint8_t v_suppressElabErrors_boxed_505_; uint8_t v_res_506_; lean_object* v_r_507_; 
v_suppressElabErrors_boxed_505_ = lean_unbox(v_suppressElabErrors_503_);
v_res_506_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0(v_suppressElabErrors_boxed_505_, v_x_504_);
lean_dec(v_x_504_);
v_r_507_ = lean_box(v_res_506_);
return v_r_507_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6(lean_object* v_ref_509_, lean_object* v_msgData_510_, uint8_t v_severity_511_, uint8_t v_isSilent_512_, lean_object* v___y_513_, lean_object* v___y_514_){
_start:
{
lean_object* v___y_517_; lean_object* v___y_518_; lean_object* v___y_519_; uint8_t v___y_520_; lean_object* v___y_521_; lean_object* v___y_522_; uint8_t v___y_523_; lean_object* v_toCold_524_; lean_object* v___y_525_; lean_object* v___y_554_; lean_object* v___y_555_; uint8_t v___y_556_; uint8_t v___y_557_; lean_object* v___y_558_; uint8_t v___y_559_; lean_object* v___y_560_; lean_object* v___y_561_; lean_object* v___y_581_; uint8_t v___y_582_; lean_object* v___y_583_; lean_object* v___y_584_; uint8_t v___y_585_; uint8_t v___y_586_; lean_object* v___y_587_; uint8_t v___y_591_; uint8_t v___y_592_; uint8_t v___x_602_; uint8_t v___y_604_; uint8_t v___x_610_; 
v___x_602_ = 2;
v___x_610_ = l_Lean_instBEqMessageSeverity_beq(v_severity_511_, v___x_602_);
if (v___x_610_ == 0)
{
v___y_604_ = v___x_610_;
goto v___jp_603_;
}
else
{
uint8_t v___x_611_; 
lean_inc_ref(v_msgData_510_);
v___x_611_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_510_);
if (v___x_611_ == 0)
{
v___y_604_ = v___x_611_;
goto v___jp_603_;
}
else
{
lean_object* v___x_612_; lean_object* v___x_613_; 
lean_dec_ref(v_msgData_510_);
v___x_612_ = lean_box(0);
v___x_613_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_613_, 0, v___x_612_);
return v___x_613_;
}
}
v___jp_516_:
{
lean_object* v_currNamespace_526_; lean_object* v_openDecls_527_; lean_object* v___x_528_; lean_object* v___x_529_; lean_object* v___x_530_; lean_object* v___x_531_; lean_object* v_env_532_; lean_object* v_nextMacroScope_533_; lean_object* v_ngen_534_; lean_object* v_auxDeclNGen_535_; lean_object* v_traceState_536_; lean_object* v_cache_537_; lean_object* v_recordedDeps_538_; lean_object* v_messages_539_; lean_object* v_infoState_540_; lean_object* v_snapshotTasks_541_; lean_object* v___x_543_; uint8_t v_isShared_544_; uint8_t v_isSharedCheck_552_; 
v_currNamespace_526_ = lean_ctor_get(v_toCold_524_, 4);
v_openDecls_527_ = lean_ctor_get(v_toCold_524_, 5);
lean_inc(v_openDecls_527_);
lean_inc(v_currNamespace_526_);
v___x_528_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_528_, 0, v_currNamespace_526_);
lean_ctor_set(v___x_528_, 1, v_openDecls_527_);
v___x_529_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_529_, 0, v___x_528_);
lean_ctor_set(v___x_529_, 1, v___y_522_);
lean_inc_ref(v___y_517_);
lean_inc_ref(v___y_519_);
v___x_530_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_530_, 0, v___y_519_);
lean_ctor_set(v___x_530_, 1, v___y_521_);
lean_ctor_set(v___x_530_, 2, v___y_518_);
lean_ctor_set(v___x_530_, 3, v___y_517_);
lean_ctor_set(v___x_530_, 4, v___x_529_);
lean_ctor_set_uint8(v___x_530_, sizeof(void*)*5, v___y_520_);
lean_ctor_set_uint8(v___x_530_, sizeof(void*)*5 + 1, v___y_523_);
lean_ctor_set_uint8(v___x_530_, sizeof(void*)*5 + 2, v_isSilent_512_);
v___x_531_ = lean_st_ref_take(v___y_525_);
v_env_532_ = lean_ctor_get(v___x_531_, 0);
v_nextMacroScope_533_ = lean_ctor_get(v___x_531_, 1);
v_ngen_534_ = lean_ctor_get(v___x_531_, 2);
v_auxDeclNGen_535_ = lean_ctor_get(v___x_531_, 3);
v_traceState_536_ = lean_ctor_get(v___x_531_, 4);
v_cache_537_ = lean_ctor_get(v___x_531_, 5);
v_recordedDeps_538_ = lean_ctor_get(v___x_531_, 6);
v_messages_539_ = lean_ctor_get(v___x_531_, 7);
v_infoState_540_ = lean_ctor_get(v___x_531_, 8);
v_snapshotTasks_541_ = lean_ctor_get(v___x_531_, 9);
v_isSharedCheck_552_ = !lean_is_exclusive(v___x_531_);
if (v_isSharedCheck_552_ == 0)
{
v___x_543_ = v___x_531_;
v_isShared_544_ = v_isSharedCheck_552_;
goto v_resetjp_542_;
}
else
{
lean_inc(v_snapshotTasks_541_);
lean_inc(v_infoState_540_);
lean_inc(v_messages_539_);
lean_inc(v_recordedDeps_538_);
lean_inc(v_cache_537_);
lean_inc(v_traceState_536_);
lean_inc(v_auxDeclNGen_535_);
lean_inc(v_ngen_534_);
lean_inc(v_nextMacroScope_533_);
lean_inc(v_env_532_);
lean_dec(v___x_531_);
v___x_543_ = lean_box(0);
v_isShared_544_ = v_isSharedCheck_552_;
goto v_resetjp_542_;
}
v_resetjp_542_:
{
lean_object* v___x_545_; lean_object* v___x_546_; lean_object* v___x_548_; 
v___x_545_ = lean_box(0);
v___x_546_ = l_Lean_MessageLog_add(v___x_530_, v_messages_539_);
if (v_isShared_544_ == 0)
{
lean_ctor_set(v___x_543_, 7, v___x_546_);
v___x_548_ = v___x_543_;
goto v_reusejp_547_;
}
else
{
lean_object* v_reuseFailAlloc_551_; 
v_reuseFailAlloc_551_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_551_, 0, v_env_532_);
lean_ctor_set(v_reuseFailAlloc_551_, 1, v_nextMacroScope_533_);
lean_ctor_set(v_reuseFailAlloc_551_, 2, v_ngen_534_);
lean_ctor_set(v_reuseFailAlloc_551_, 3, v_auxDeclNGen_535_);
lean_ctor_set(v_reuseFailAlloc_551_, 4, v_traceState_536_);
lean_ctor_set(v_reuseFailAlloc_551_, 5, v_cache_537_);
lean_ctor_set(v_reuseFailAlloc_551_, 6, v_recordedDeps_538_);
lean_ctor_set(v_reuseFailAlloc_551_, 7, v___x_546_);
lean_ctor_set(v_reuseFailAlloc_551_, 8, v_infoState_540_);
lean_ctor_set(v_reuseFailAlloc_551_, 9, v_snapshotTasks_541_);
v___x_548_ = v_reuseFailAlloc_551_;
goto v_reusejp_547_;
}
v_reusejp_547_:
{
lean_object* v___x_549_; lean_object* v___x_550_; 
v___x_549_ = lean_st_ref_put(v___y_525_, v___x_548_);
v___x_550_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_550_, 0, v___x_545_);
return v___x_550_;
}
}
}
v___jp_553_:
{
lean_object* v_fileName_562_; lean_object* v_fileMap_563_; lean_object* v___x_564_; lean_object* v___x_565_; lean_object* v_a_566_; lean_object* v___x_568_; uint8_t v_isShared_569_; uint8_t v_isSharedCheck_579_; 
v_fileName_562_ = lean_ctor_get(v___y_560_, 0);
v_fileMap_563_ = lean_ctor_get(v___y_560_, 1);
v___x_564_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_510_);
v___x_565_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0(v___x_564_, v___y_513_, v___y_514_);
v_a_566_ = lean_ctor_get(v___x_565_, 0);
v_isSharedCheck_579_ = !lean_is_exclusive(v___x_565_);
if (v_isSharedCheck_579_ == 0)
{
v___x_568_ = v___x_565_;
v_isShared_569_ = v_isSharedCheck_579_;
goto v_resetjp_567_;
}
else
{
lean_inc(v_a_566_);
lean_dec(v___x_565_);
v___x_568_ = lean_box(0);
v_isShared_569_ = v_isSharedCheck_579_;
goto v_resetjp_567_;
}
v_resetjp_567_:
{
lean_object* v___x_570_; lean_object* v___x_571_; lean_object* v___x_572_; lean_object* v___x_573_; 
lean_inc_ref_n(v_fileMap_563_, 2);
v___x_570_ = l_Lean_FileMap_toPosition(v_fileMap_563_, v___y_558_);
lean_dec(v___y_558_);
v___x_571_ = l_Lean_FileMap_toPosition(v_fileMap_563_, v___y_561_);
lean_dec(v___y_561_);
v___x_572_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_572_, 0, v___x_571_);
v___x_573_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___closed__0));
if (v___y_557_ == 0)
{
lean_del_object(v___x_568_);
lean_dec_ref(v___y_554_);
v___y_517_ = v___x_573_;
v___y_518_ = v___x_572_;
v___y_519_ = v_fileName_562_;
v___y_520_ = v___y_556_;
v___y_521_ = v___x_570_;
v___y_522_ = v_a_566_;
v___y_523_ = v___y_559_;
v_toCold_524_ = v___y_555_;
v___y_525_ = v___y_514_;
goto v___jp_516_;
}
else
{
uint8_t v___x_574_; 
lean_inc(v_a_566_);
v___x_574_ = l_Lean_MessageData_hasTag(v___y_554_, v_a_566_);
if (v___x_574_ == 0)
{
lean_object* v___x_575_; lean_object* v___x_577_; 
lean_dec_ref_known(v___x_572_, 1);
lean_dec_ref(v___x_570_);
lean_dec(v_a_566_);
v___x_575_ = lean_box(0);
if (v_isShared_569_ == 0)
{
lean_ctor_set(v___x_568_, 0, v___x_575_);
v___x_577_ = v___x_568_;
goto v_reusejp_576_;
}
else
{
lean_object* v_reuseFailAlloc_578_; 
v_reuseFailAlloc_578_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_578_, 0, v___x_575_);
v___x_577_ = v_reuseFailAlloc_578_;
goto v_reusejp_576_;
}
v_reusejp_576_:
{
return v___x_577_;
}
}
else
{
lean_del_object(v___x_568_);
v___y_517_ = v___x_573_;
v___y_518_ = v___x_572_;
v___y_519_ = v_fileName_562_;
v___y_520_ = v___y_556_;
v___y_521_ = v___x_570_;
v___y_522_ = v_a_566_;
v___y_523_ = v___y_559_;
v_toCold_524_ = v___y_555_;
v___y_525_ = v___y_514_;
goto v___jp_516_;
}
}
}
}
v___jp_580_:
{
lean_object* v___x_588_; 
v___x_588_ = l_Lean_Syntax_getTailPos_x3f(v___y_584_, v___y_585_);
lean_dec(v___y_584_);
if (!lean_is_scalar(v___x_588_))
{
lean_object* v_val_589_; 
v_val_589_ = lean_ctor_get(v___x_588_, 0);
lean_inc(v_val_589_);
lean_dec_ref_known(v___x_588_, 1);
v___y_554_ = v___y_581_;
v___y_555_ = v___y_583_;
v___y_556_ = v___y_585_;
v___y_557_ = v___y_582_;
v___y_558_ = v___y_587_;
v___y_559_ = v___y_586_;
v___y_560_ = v___y_583_;
v___y_561_ = v_val_589_;
goto v___jp_553_;
}
else
{
lean_inc(v___y_587_);
v___y_554_ = v___y_581_;
v___y_555_ = v___y_583_;
v___y_556_ = v___y_585_;
v___y_557_ = v___y_582_;
v___y_558_ = v___y_587_;
v___y_559_ = v___y_586_;
v___y_560_ = v___y_583_;
v___y_561_ = v___y_587_;
goto v___jp_553_;
}
}
v___jp_590_:
{
lean_object* v_toCold_593_; lean_object* v_ref_594_; uint8_t v_suppressElabErrors_595_; lean_object* v___x_596_; lean_object* v___f_597_; lean_object* v_ref_598_; lean_object* v___x_599_; 
v_toCold_593_ = lean_ctor_get(v___y_513_, 0);
v_ref_594_ = lean_ctor_get(v___y_513_, 2);
v_suppressElabErrors_595_ = lean_ctor_get_uint8(v___y_513_, sizeof(void*)*3 + 2);
v___x_596_ = lean_box(v_suppressElabErrors_595_);
v___f_597_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0___boxed), 2, 1);
lean_closure_set(v___f_597_, 0, v___x_596_);
v_ref_598_ = l_Lean_replaceRef(v_ref_509_, v_ref_594_);
v___x_599_ = l_Lean_Syntax_getPos_x3f(v_ref_598_, v___y_591_);
if (!lean_is_scalar(v___x_599_))
{
lean_object* v_val_601_; 
v_val_601_ = lean_ctor_get(v___x_599_, 0);
lean_inc(v_val_601_);
lean_dec_ref_known(v___x_599_, 1);
v___y_581_ = v___f_597_;
v___y_582_ = v_suppressElabErrors_595_;
v___y_583_ = v_toCold_593_;
v___y_584_ = v_ref_598_;
v___y_585_ = v___y_591_;
v___y_586_ = v___y_592_;
v___y_587_ = v_val_601_;
goto v___jp_580_;
}
else
{
lean_object* v___x_600_; 
v___x_600_ = lean_unsigned_to_nat(0u);
v___y_581_ = v___f_597_;
v___y_582_ = v_suppressElabErrors_595_;
v___y_583_ = v_toCold_593_;
v___y_584_ = v_ref_598_;
v___y_585_ = v___y_591_;
v___y_586_ = v___y_592_;
v___y_587_ = v___x_600_;
goto v___jp_580_;
}
}
v___jp_603_:
{
uint8_t v___x_605_; uint8_t v___x_606_; 
v___x_605_ = 1;
v___x_606_ = l_Lean_instBEqMessageSeverity_beq(v_severity_511_, v___x_605_);
if (v___x_606_ == 0)
{
v___y_591_ = v___y_604_;
v___y_592_ = v_severity_511_;
goto v___jp_590_;
}
else
{
lean_object* v___x_607_; lean_object* v___x_608_; uint8_t v___x_609_; 
v___x_607_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_513_);
v___x_608_ = l_Lean_warningAsError;
v___x_609_ = l_Lean_Option_get___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6(v___x_607_, v___x_608_);
lean_dec_ref(v___x_607_);
if (v___x_609_ == 0)
{
v___y_591_ = v___y_604_;
v___y_592_ = v_severity_511_;
goto v___jp_590_;
}
else
{
v___y_591_ = v___y_604_;
v___y_592_ = v___x_602_;
goto v___jp_590_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___boxed(lean_object* v_ref_614_, lean_object* v_msgData_615_, lean_object* v_severity_616_, lean_object* v_isSilent_617_, lean_object* v___y_618_, lean_object* v___y_619_, lean_object* v___y_620_){
_start:
{
uint8_t v_severity_boxed_621_; uint8_t v_isSilent_boxed_622_; lean_object* v_res_623_; 
v_severity_boxed_621_ = lean_unbox(v_severity_616_);
v_isSilent_boxed_622_ = lean_unbox(v_isSilent_617_);
v_res_623_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6(v_ref_614_, v_msgData_615_, v_severity_boxed_621_, v_isSilent_boxed_622_, v___y_618_, v___y_619_);
lean_dec(v___y_619_);
lean_dec_ref(v___y_618_);
lean_dec(v_ref_614_);
return v_res_623_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2(lean_object* v_msgData_624_, uint8_t v_severity_625_, uint8_t v_isSilent_626_, lean_object* v___y_627_, lean_object* v___y_628_){
_start:
{
lean_object* v_ref_630_; lean_object* v___x_631_; 
v_ref_630_ = lean_ctor_get(v___y_627_, 2);
v___x_631_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6(v_ref_630_, v_msgData_624_, v_severity_625_, v_isSilent_626_, v___y_627_, v___y_628_);
return v___x_631_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2___boxed(lean_object* v_msgData_632_, lean_object* v_severity_633_, lean_object* v_isSilent_634_, lean_object* v___y_635_, lean_object* v___y_636_, lean_object* v___y_637_){
_start:
{
uint8_t v_severity_boxed_638_; uint8_t v_isSilent_boxed_639_; lean_object* v_res_640_; 
v_severity_boxed_638_ = lean_unbox(v_severity_633_);
v_isSilent_boxed_639_ = lean_unbox(v_isSilent_634_);
v_res_640_ = l_Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2(v_msgData_632_, v_severity_boxed_638_, v_isSilent_boxed_639_, v___y_635_, v___y_636_);
lean_dec(v___y_636_);
lean_dec_ref(v___y_635_);
return v_res_640_;
}
}
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1(lean_object* v_msgData_641_, lean_object* v___y_642_, lean_object* v___y_643_){
_start:
{
uint8_t v___x_645_; uint8_t v___x_646_; lean_object* v___x_647_; 
v___x_645_ = 1;
v___x_646_ = 0;
v___x_647_ = l_Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2(v_msgData_641_, v___x_645_, v___x_646_, v___y_642_, v___y_643_);
return v___x_647_;
}
}
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1___boxed(lean_object* v_msgData_648_, lean_object* v___y_649_, lean_object* v___y_650_, lean_object* v___y_651_){
_start:
{
lean_object* v_res_652_; 
v_res_652_ = l_Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1(v_msgData_648_, v___y_649_, v___y_650_);
lean_dec(v___y_650_);
lean_dec_ref(v___y_649_);
return v_res_652_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___lam__0(lean_object* v_addEntryFn_653_, lean_object* v_entry_654_, lean_object* v_s_655_){
_start:
{
lean_object* v_importedEntries_656_; lean_object* v_state_657_; lean_object* v___x_659_; uint8_t v_isShared_660_; uint8_t v_isSharedCheck_665_; 
v_importedEntries_656_ = lean_ctor_get(v_s_655_, 0);
v_state_657_ = lean_ctor_get(v_s_655_, 1);
v_isSharedCheck_665_ = !lean_is_exclusive(v_s_655_);
if (v_isSharedCheck_665_ == 0)
{
v___x_659_ = v_s_655_;
v_isShared_660_ = v_isSharedCheck_665_;
goto v_resetjp_658_;
}
else
{
lean_inc(v_state_657_);
lean_inc(v_importedEntries_656_);
lean_dec(v_s_655_);
v___x_659_ = lean_box(0);
v_isShared_660_ = v_isSharedCheck_665_;
goto v_resetjp_658_;
}
v_resetjp_658_:
{
lean_object* v_state_661_; lean_object* v___x_663_; 
v_state_661_ = lean_apply_2(v_addEntryFn_653_, v_state_657_, v_entry_654_);
if (v_isShared_660_ == 0)
{
lean_ctor_set(v___x_659_, 1, v_state_661_);
v___x_663_ = v___x_659_;
goto v_reusejp_662_;
}
else
{
lean_object* v_reuseFailAlloc_664_; 
v_reuseFailAlloc_664_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_664_, 0, v_importedEntries_656_);
lean_ctor_set(v_reuseFailAlloc_664_, 1, v_state_661_);
v___x_663_ = v_reuseFailAlloc_664_;
goto v_reusejp_662_;
}
v_reusejp_662_:
{
return v___x_663_;
}
}
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15_spec__20___redArg(lean_object* v_keys_666_, lean_object* v_i_667_, lean_object* v_k_668_){
_start:
{
lean_object* v___x_669_; uint8_t v___x_670_; 
v___x_669_ = lean_array_get_size(v_keys_666_);
v___x_670_ = lean_nat_dec_lt(v_i_667_, v___x_669_);
if (v___x_670_ == 0)
{
lean_dec(v_i_667_);
return v___x_670_;
}
else
{
lean_object* v_k_x27_671_; uint8_t v___x_672_; 
v_k_x27_671_ = lean_array_fget_borrowed(v_keys_666_, v_i_667_);
v___x_672_ = l_Lean_instBEqExtraModUse_beq(v_k_668_, v_k_x27_671_);
if (v___x_672_ == 0)
{
lean_object* v___x_673_; lean_object* v___x_674_; 
v___x_673_ = lean_unsigned_to_nat(1u);
v___x_674_ = lean_nat_add(v_i_667_, v___x_673_);
lean_dec(v_i_667_);
v_i_667_ = v___x_674_;
goto _start;
}
else
{
lean_dec(v_i_667_);
return v___x_670_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15_spec__20___redArg___boxed(lean_object* v_keys_676_, lean_object* v_i_677_, lean_object* v_k_678_){
_start:
{
uint8_t v_res_679_; lean_object* v_r_680_; 
v_res_679_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15_spec__20___redArg(v_keys_676_, v_i_677_, v_k_678_);
lean_dec_ref(v_k_678_);
lean_dec_ref(v_keys_676_);
v_r_680_ = lean_box(v_res_679_);
return v_r_680_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15___redArg(lean_object* v_x_681_, size_t v_x_682_, lean_object* v_x_683_){
_start:
{
if (lean_ptr_tag(v_x_681_) == 0)
{
lean_object* v_es_684_; lean_object* v___x_685_; size_t v___x_686_; size_t v___x_687_; lean_object* v_j_688_; lean_object* v___x_689_; 
v_es_684_ = lean_ctor_get(v_x_681_, 0);
v___x_685_ = lean_box(2);
v___x_686_ = ((size_t)31ULL);
v___x_687_ = lean_usize_land(v_x_682_, v___x_686_);
v_j_688_ = lean_usize_to_nat(v___x_687_);
v___x_689_ = lean_array_get_borrowed(v___x_685_, v_es_684_, v_j_688_);
lean_dec(v_j_688_);
switch(lean_obj_tag(v___x_689_))
{
case 0:
{
lean_object* v_key_690_; uint8_t v___x_691_; 
v_key_690_ = lean_ctor_get(v___x_689_, 0);
v___x_691_ = l_Lean_instBEqExtraModUse_beq(v_x_683_, v_key_690_);
return v___x_691_;
}
case 1:
{
lean_object* v_node_692_; size_t v___x_693_; size_t v___x_694_; 
v_node_692_ = lean_ctor_get(v___x_689_, 0);
v___x_693_ = ((size_t)5ULL);
v___x_694_ = lean_usize_shift_right(v_x_682_, v___x_693_);
v_x_681_ = v_node_692_;
v_x_682_ = v___x_694_;
goto _start;
}
default: 
{
uint8_t v___x_696_; 
v___x_696_ = 0;
return v___x_696_;
}
}
}
else
{
lean_object* v_ks_697_; lean_object* v___x_698_; uint8_t v___x_699_; 
v_ks_697_ = lean_ctor_get(v_x_681_, 0);
v___x_698_ = lean_unsigned_to_nat(0u);
v___x_699_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15_spec__20___redArg(v_ks_697_, v___x_698_, v_x_683_);
return v___x_699_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15___redArg___boxed(lean_object* v_x_700_, lean_object* v_x_701_, lean_object* v_x_702_){
_start:
{
size_t v_x_37876__boxed_703_; uint8_t v_res_704_; lean_object* v_r_705_; 
v_x_37876__boxed_703_ = lean_unbox_usize(v_x_701_);
lean_dec(v_x_701_);
v_res_704_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15___redArg(v_x_700_, v_x_37876__boxed_703_, v_x_702_);
lean_dec_ref(v_x_702_);
lean_dec_ref(v_x_700_);
v_r_705_ = lean_box(v_res_704_);
return v_r_705_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9___redArg(lean_object* v_x_706_, lean_object* v_x_707_){
_start:
{
uint64_t v___x_708_; size_t v___x_709_; uint8_t v___x_710_; 
v___x_708_ = l_Lean_instHashableExtraModUse_hash(v_x_707_);
v___x_709_ = lean_uint64_to_usize(v___x_708_);
v___x_710_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15___redArg(v_x_706_, v___x_709_, v_x_707_);
return v___x_710_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9___redArg___boxed(lean_object* v_x_711_, lean_object* v_x_712_){
_start:
{
uint8_t v_res_713_; lean_object* v_r_714_; 
v_res_713_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9___redArg(v_x_711_, v_x_712_);
lean_dec_ref(v_x_712_);
lean_dec_ref(v_x_711_);
v_r_714_ = lean_box(v_res_713_);
return v_r_714_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__10(lean_object* v_cls_717_, lean_object* v_msg_718_, lean_object* v___y_719_, lean_object* v___y_720_){
_start:
{
lean_object* v_ref_722_; lean_object* v___x_723_; lean_object* v_a_724_; lean_object* v___x_726_; uint8_t v_isShared_727_; uint8_t v_isSharedCheck_769_; 
v_ref_722_ = lean_ctor_get(v___y_719_, 2);
v___x_723_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0(v_msg_718_, v___y_719_, v___y_720_);
v_a_724_ = lean_ctor_get(v___x_723_, 0);
v_isSharedCheck_769_ = !lean_is_exclusive(v___x_723_);
if (v_isSharedCheck_769_ == 0)
{
v___x_726_ = v___x_723_;
v_isShared_727_ = v_isSharedCheck_769_;
goto v_resetjp_725_;
}
else
{
lean_inc(v_a_724_);
lean_dec(v___x_723_);
v___x_726_ = lean_box(0);
v_isShared_727_ = v_isSharedCheck_769_;
goto v_resetjp_725_;
}
v_resetjp_725_:
{
lean_object* v___x_728_; lean_object* v_traceState_729_; lean_object* v_env_730_; lean_object* v_nextMacroScope_731_; lean_object* v_ngen_732_; lean_object* v_auxDeclNGen_733_; lean_object* v_cache_734_; lean_object* v_recordedDeps_735_; lean_object* v_messages_736_; lean_object* v_infoState_737_; lean_object* v_snapshotTasks_738_; lean_object* v___x_740_; uint8_t v_isShared_741_; uint8_t v_isSharedCheck_768_; 
v___x_728_ = lean_st_ref_take(v___y_720_);
v_traceState_729_ = lean_ctor_get(v___x_728_, 4);
v_env_730_ = lean_ctor_get(v___x_728_, 0);
v_nextMacroScope_731_ = lean_ctor_get(v___x_728_, 1);
v_ngen_732_ = lean_ctor_get(v___x_728_, 2);
v_auxDeclNGen_733_ = lean_ctor_get(v___x_728_, 3);
v_cache_734_ = lean_ctor_get(v___x_728_, 5);
v_recordedDeps_735_ = lean_ctor_get(v___x_728_, 6);
v_messages_736_ = lean_ctor_get(v___x_728_, 7);
v_infoState_737_ = lean_ctor_get(v___x_728_, 8);
v_snapshotTasks_738_ = lean_ctor_get(v___x_728_, 9);
v_isSharedCheck_768_ = !lean_is_exclusive(v___x_728_);
if (v_isSharedCheck_768_ == 0)
{
v___x_740_ = v___x_728_;
v_isShared_741_ = v_isSharedCheck_768_;
goto v_resetjp_739_;
}
else
{
lean_inc(v_snapshotTasks_738_);
lean_inc(v_infoState_737_);
lean_inc(v_messages_736_);
lean_inc(v_recordedDeps_735_);
lean_inc(v_cache_734_);
lean_inc(v_traceState_729_);
lean_inc(v_auxDeclNGen_733_);
lean_inc(v_ngen_732_);
lean_inc(v_nextMacroScope_731_);
lean_inc(v_env_730_);
lean_dec(v___x_728_);
v___x_740_ = lean_box(0);
v_isShared_741_ = v_isSharedCheck_768_;
goto v_resetjp_739_;
}
v_resetjp_739_:
{
uint64_t v_tid_742_; lean_object* v_traces_743_; lean_object* v___x_745_; uint8_t v_isShared_746_; uint8_t v_isSharedCheck_767_; 
v_tid_742_ = lean_ctor_get_uint64(v_traceState_729_, sizeof(void*)*1);
v_traces_743_ = lean_ctor_get(v_traceState_729_, 0);
v_isSharedCheck_767_ = !lean_is_exclusive(v_traceState_729_);
if (v_isSharedCheck_767_ == 0)
{
v___x_745_ = v_traceState_729_;
v_isShared_746_ = v_isSharedCheck_767_;
goto v_resetjp_744_;
}
else
{
lean_inc(v_traces_743_);
lean_dec(v_traceState_729_);
v___x_745_ = lean_box(0);
v_isShared_746_ = v_isSharedCheck_767_;
goto v_resetjp_744_;
}
v_resetjp_744_:
{
lean_object* v___x_747_; lean_object* v___x_748_; double v___x_749_; uint8_t v___x_750_; lean_object* v___x_751_; lean_object* v___x_752_; lean_object* v___x_753_; lean_object* v___x_754_; lean_object* v___x_755_; lean_object* v___x_756_; lean_object* v___x_758_; 
v___x_747_ = lean_box(0);
v___x_748_ = lean_box(0);
v___x_749_ = lean_float_of_bits(0ULL);
v___x_750_ = 0;
v___x_751_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___closed__0));
v___x_752_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_752_, 0, v_cls_717_);
lean_ctor_set(v___x_752_, 1, v___x_748_);
lean_ctor_set(v___x_752_, 2, v___x_751_);
lean_ctor_set_float(v___x_752_, sizeof(void*)*3, v___x_749_);
lean_ctor_set_float(v___x_752_, sizeof(void*)*3 + 8, v___x_749_);
lean_ctor_set_uint8(v___x_752_, sizeof(void*)*3 + 16, v___x_750_);
v___x_753_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__10___closed__0));
v___x_754_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_754_, 0, v___x_752_);
lean_ctor_set(v___x_754_, 1, v_a_724_);
lean_ctor_set(v___x_754_, 2, v___x_753_);
lean_inc(v_ref_722_);
v___x_755_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_755_, 0, v_ref_722_);
lean_ctor_set(v___x_755_, 1, v___x_754_);
v___x_756_ = l_Lean_PersistentArray_push___redArg(v_traces_743_, v___x_755_);
if (v_isShared_746_ == 0)
{
lean_ctor_set(v___x_745_, 0, v___x_756_);
v___x_758_ = v___x_745_;
goto v_reusejp_757_;
}
else
{
lean_object* v_reuseFailAlloc_766_; 
v_reuseFailAlloc_766_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_766_, 0, v___x_756_);
lean_ctor_set_uint64(v_reuseFailAlloc_766_, sizeof(void*)*1, v_tid_742_);
v___x_758_ = v_reuseFailAlloc_766_;
goto v_reusejp_757_;
}
v_reusejp_757_:
{
lean_object* v___x_760_; 
if (v_isShared_741_ == 0)
{
lean_ctor_set(v___x_740_, 4, v___x_758_);
v___x_760_ = v___x_740_;
goto v_reusejp_759_;
}
else
{
lean_object* v_reuseFailAlloc_765_; 
v_reuseFailAlloc_765_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_765_, 0, v_env_730_);
lean_ctor_set(v_reuseFailAlloc_765_, 1, v_nextMacroScope_731_);
lean_ctor_set(v_reuseFailAlloc_765_, 2, v_ngen_732_);
lean_ctor_set(v_reuseFailAlloc_765_, 3, v_auxDeclNGen_733_);
lean_ctor_set(v_reuseFailAlloc_765_, 4, v___x_758_);
lean_ctor_set(v_reuseFailAlloc_765_, 5, v_cache_734_);
lean_ctor_set(v_reuseFailAlloc_765_, 6, v_recordedDeps_735_);
lean_ctor_set(v_reuseFailAlloc_765_, 7, v_messages_736_);
lean_ctor_set(v_reuseFailAlloc_765_, 8, v_infoState_737_);
lean_ctor_set(v_reuseFailAlloc_765_, 9, v_snapshotTasks_738_);
v___x_760_ = v_reuseFailAlloc_765_;
goto v_reusejp_759_;
}
v_reusejp_759_:
{
lean_object* v___x_761_; lean_object* v___x_763_; 
v___x_761_ = lean_st_ref_put(v___y_720_, v___x_760_);
if (v_isShared_727_ == 0)
{
lean_ctor_set(v___x_726_, 0, v___x_747_);
v___x_763_ = v___x_726_;
goto v_reusejp_762_;
}
else
{
lean_object* v_reuseFailAlloc_764_; 
v_reuseFailAlloc_764_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_764_, 0, v___x_747_);
v___x_763_ = v_reuseFailAlloc_764_;
goto v_reusejp_762_;
}
v_reusejp_762_:
{
return v___x_763_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__10___boxed(lean_object* v_cls_770_, lean_object* v_msg_771_, lean_object* v___y_772_, lean_object* v___y_773_, lean_object* v___y_774_){
_start:
{
lean_object* v_res_775_; 
v_res_775_ = l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__10(v_cls_770_, v_msg_771_, v___y_772_, v___y_773_);
lean_dec(v___y_773_);
lean_dec_ref(v___y_772_);
return v_res_775_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__0(void){
_start:
{
lean_object* v___x_776_; lean_object* v___x_777_; 
v___x_776_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__0);
v___x_777_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_777_, 0, v___x_776_);
return v___x_777_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__1(void){
_start:
{
lean_object* v___x_778_; lean_object* v___x_779_; 
v___x_778_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__0, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__0_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__0);
v___x_779_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_779_, 0, v___x_778_);
lean_ctor_set(v___x_779_, 1, v___x_778_);
return v___x_779_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__2(void){
_start:
{
lean_object* v___x_780_; 
v___x_780_ = l_Lean_PersistentHashMap_empty___redArg();
return v___x_780_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__3(void){
_start:
{
lean_object* v___x_781_; lean_object* v___x_782_; 
v___x_781_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__2, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__2_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__2);
v___x_782_ = lean_thunk_pure(v___x_781_);
return v___x_782_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__4(void){
_start:
{
lean_object* v___x_783_; lean_object* v___x_784_; lean_object* v___x_785_; 
v___x_783_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__3, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__3_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__3);
v___x_784_ = lean_box(0);
v___x_785_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_785_, 0, v___x_784_);
lean_ctor_set(v___x_785_, 1, v___x_783_);
return v___x_785_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__5(void){
_start:
{
lean_object* v___x_786_; lean_object* v___x_787_; 
v___x_786_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__4, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__4_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__4);
v___x_787_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_786_);
return v___x_787_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__9(void){
_start:
{
lean_object* v___x_792_; lean_object* v___x_793_; 
v___x_792_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__8));
v___x_793_ = l_Lean_stringToMessageData(v___x_792_);
return v___x_793_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__11(void){
_start:
{
lean_object* v___x_795_; lean_object* v___x_796_; 
v___x_795_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__10));
v___x_796_ = l_Lean_stringToMessageData(v___x_795_);
return v___x_796_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__12(void){
_start:
{
lean_object* v___x_797_; lean_object* v___x_798_; 
v___x_797_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___closed__0));
v___x_798_ = l_Lean_stringToMessageData(v___x_797_);
return v___x_798_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__14(void){
_start:
{
lean_object* v_cls_801_; lean_object* v___x_802_; lean_object* v___x_803_; 
v_cls_801_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__7));
v___x_802_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__13));
v___x_803_ = l_Lean_Name_append(v___x_802_, v_cls_801_);
return v___x_803_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__16(void){
_start:
{
lean_object* v___x_805_; lean_object* v___x_806_; 
v___x_805_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__15));
v___x_806_ = l_Lean_stringToMessageData(v___x_805_);
return v___x_806_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__17(void){
_start:
{
lean_object* v___x_807_; lean_object* v___x_808_; 
v___x_807_ = ((lean_object*)(l_Lean_Linter_mkSinceHint___closed__5));
v___x_808_ = l_Lean_stringToMessageData(v___x_807_);
return v___x_808_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4(lean_object* v_mod_813_, uint8_t v_isMeta_814_, lean_object* v_hint_815_, lean_object* v___y_816_, lean_object* v___y_817_){
_start:
{
lean_object* v___y_820_; lean_object* v___y_821_; lean_object* v___y_822_; lean_object* v___y_823_; lean_object* v___y_824_; lean_object* v___y_825_; lean_object* v___y_826_; lean_object* v___y_827_; lean_object* v___y_828_; lean_object* v___y_829_; lean_object* v___y_830_; lean_object* v___x_835_; lean_object* v_env_836_; uint8_t v_isExporting_837_; lean_object* v_entry_838_; lean_object* v___x_839_; lean_object* v_env_840_; lean_object* v___x_841_; lean_object* v_toEnvExtension_842_; lean_object* v_addEntryFn_843_; lean_object* v___x_844_; lean_object* v___x_845_; uint8_t v___x_846_; lean_object* v___x_847_; lean_object* v___x_848_; lean_object* v_state_849_; lean_object* v___x_851_; uint8_t v_isShared_852_; uint8_t v_isSharedCheck_924_; 
v___x_835_ = lean_st_ref_get(v___y_817_);
v_env_836_ = lean_ctor_get(v___x_835_, 0);
lean_inc_ref(v_env_836_);
lean_dec(v___x_835_);
v_isExporting_837_ = lean_ctor_get_uint8(v_env_836_, sizeof(void*)*13);
lean_dec_ref(v_env_836_);
lean_inc(v_mod_813_);
v_entry_838_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v_entry_838_, 0, v_mod_813_);
lean_ctor_set_uint8(v_entry_838_, sizeof(void*)*1, v_isExporting_837_);
lean_ctor_set_uint8(v_entry_838_, sizeof(void*)*1 + 1, v_isMeta_814_);
v___x_839_ = lean_st_ref_get(v___y_817_);
v_env_840_ = lean_ctor_get(v___x_839_, 0);
lean_inc_ref(v_env_840_);
lean_dec(v___x_839_);
v___x_841_ = l___private_Lean_ExtraModUses_0__Lean_extraModUses;
v_toEnvExtension_842_ = lean_ctor_get(v___x_841_, 0);
v_addEntryFn_843_ = lean_ctor_get(v___x_841_, 3);
v___x_844_ = lean_box(1);
v___x_845_ = lean_box(0);
v___x_846_ = 0;
v___x_847_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__5, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__5_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__5);
v___x_848_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_847_, v_toEnvExtension_842_, v_env_840_, v___x_844_, v___x_845_, v___x_846_);
lean_dec_ref(v_env_840_);
v_state_849_ = lean_ctor_get(v___x_848_, 1);
v_isSharedCheck_924_ = !lean_is_exclusive(v___x_848_);
if (v_isSharedCheck_924_ == 0)
{
lean_object* v_unused_925_; 
v_unused_925_ = lean_ctor_get(v___x_848_, 0);
lean_dec(v_unused_925_);
v___x_851_ = v___x_848_;
v_isShared_852_ = v_isSharedCheck_924_;
goto v_resetjp_850_;
}
else
{
lean_inc(v_state_849_);
lean_dec(v___x_848_);
v___x_851_ = lean_box(0);
v_isShared_852_ = v_isSharedCheck_924_;
goto v_resetjp_850_;
}
v___jp_819_:
{
lean_object* v___x_831_; lean_object* v___x_832_; lean_object* v___x_833_; lean_object* v___x_834_; 
v___x_831_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__1, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__1_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__1);
v___x_832_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_832_, 0, v___y_830_);
lean_ctor_set(v___x_832_, 1, v___y_829_);
lean_ctor_set(v___x_832_, 2, v___y_826_);
lean_ctor_set(v___x_832_, 3, v___y_825_);
lean_ctor_set(v___x_832_, 4, v___y_820_);
lean_ctor_set(v___x_832_, 5, v___x_831_);
lean_ctor_set(v___x_832_, 6, v___y_821_);
lean_ctor_set(v___x_832_, 7, v___y_822_);
lean_ctor_set(v___x_832_, 8, v___y_828_);
lean_ctor_set(v___x_832_, 9, v___y_827_);
v___x_833_ = lean_st_ref_put(v___y_823_, v___x_832_);
v___x_834_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_834_, 0, v___y_824_);
return v___x_834_;
}
v_resetjp_850_:
{
lean_object* v_snd_853_; lean_object* v___x_855_; uint8_t v_isShared_856_; uint8_t v_isSharedCheck_922_; 
v_snd_853_ = lean_ctor_get(v_state_849_, 1);
v_isSharedCheck_922_ = !lean_is_exclusive(v_state_849_);
if (v_isSharedCheck_922_ == 0)
{
lean_object* v_unused_923_; 
v_unused_923_ = lean_ctor_get(v_state_849_, 0);
lean_dec(v_unused_923_);
v___x_855_ = v_state_849_;
v_isShared_856_ = v_isSharedCheck_922_;
goto v_resetjp_854_;
}
else
{
lean_inc(v_snd_853_);
lean_dec(v_state_849_);
v___x_855_ = lean_box(0);
v_isShared_856_ = v_isSharedCheck_922_;
goto v_resetjp_854_;
}
v_resetjp_854_:
{
lean_object* v___x_857_; uint8_t v___x_858_; 
v___x_857_ = lean_thunk_get_own(v_snd_853_);
lean_dec(v_snd_853_);
v___x_858_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9___redArg(v___x_857_, v_entry_838_);
lean_dec(v___x_857_);
if (v___x_858_ == 0)
{
lean_object* v_toCold_859_; lean_object* v_options_860_; lean_object* v_inheritedTraceOptions_861_; uint8_t v_hasTrace_862_; lean_object* v___f_863_; uint8_t v___x_864_; lean_object* v___y_866_; 
v_toCold_859_ = lean_ctor_get(v___y_816_, 0);
v_options_860_ = lean_ctor_get(v_toCold_859_, 2);
v_inheritedTraceOptions_861_ = lean_ctor_get(v_toCold_859_, 11);
v_hasTrace_862_ = lean_ctor_get_uint8(v_options_860_, sizeof(void*)*1);
lean_inc(v_addEntryFn_843_);
v___f_863_ = lean_alloc_closure((void*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___lam__0), 3, 2);
lean_closure_set(v___f_863_, 0, v_addEntryFn_843_);
lean_closure_set(v___f_863_, 1, v_entry_838_);
v___x_864_ = 1;
if (v_hasTrace_862_ == 0)
{
lean_del_object(v___x_855_);
lean_del_object(v___x_851_);
lean_dec(v_hint_815_);
lean_dec(v_mod_813_);
v___y_866_ = v___y_817_;
goto v___jp_865_;
}
else
{
lean_object* v_cls_883_; lean_object* v___y_885_; lean_object* v___y_886_; lean_object* v___y_892_; lean_object* v___y_893_; lean_object* v___x_907_; uint8_t v___x_908_; 
v_cls_883_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__7));
v___x_907_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__14, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__14_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__14);
v___x_908_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_861_, v_options_860_, v___x_907_);
if (v___x_908_ == 0)
{
lean_del_object(v___x_855_);
lean_del_object(v___x_851_);
lean_dec(v_hint_815_);
lean_dec(v_mod_813_);
v___y_866_ = v___y_817_;
goto v___jp_865_;
}
else
{
lean_object* v___x_909_; lean_object* v___y_911_; 
v___x_909_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__16, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__16_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__16);
if (v_isExporting_837_ == 0)
{
lean_object* v___x_918_; 
v___x_918_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__20));
v___y_911_ = v___x_918_;
goto v___jp_910_;
}
else
{
lean_object* v___x_919_; 
v___x_919_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__21));
v___y_911_ = v___x_919_;
goto v___jp_910_;
}
v___jp_910_:
{
lean_object* v___x_912_; lean_object* v___x_913_; lean_object* v___x_914_; lean_object* v___x_915_; 
lean_inc_ref(v___y_911_);
v___x_912_ = l_Lean_stringToMessageData(v___y_911_);
v___x_913_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_913_, 0, v___x_909_);
lean_ctor_set(v___x_913_, 1, v___x_912_);
v___x_914_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__17, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__17_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__17);
v___x_915_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_915_, 0, v___x_913_);
lean_ctor_set(v___x_915_, 1, v___x_914_);
if (v_isMeta_814_ == 0)
{
lean_object* v___x_916_; 
v___x_916_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__18));
v___y_892_ = v___x_915_;
v___y_893_ = v___x_916_;
goto v___jp_891_;
}
else
{
lean_object* v___x_917_; 
v___x_917_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__19));
v___y_892_ = v___x_915_;
v___y_893_ = v___x_917_;
goto v___jp_891_;
}
}
}
v___jp_884_:
{
lean_object* v___x_888_; 
if (v_isShared_856_ == 0)
{
lean_ctor_set_tag(v___x_855_, 7);
lean_ctor_set(v___x_855_, 1, v___y_886_);
lean_ctor_set(v___x_855_, 0, v___y_885_);
v___x_888_ = v___x_855_;
goto v_reusejp_887_;
}
else
{
lean_object* v_reuseFailAlloc_890_; 
v_reuseFailAlloc_890_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_890_, 0, v___y_885_);
lean_ctor_set(v_reuseFailAlloc_890_, 1, v___y_886_);
v___x_888_ = v_reuseFailAlloc_890_;
goto v_reusejp_887_;
}
v_reusejp_887_:
{
lean_object* v___x_889_; 
v___x_889_ = l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__10(v_cls_883_, v___x_888_, v___y_816_, v___y_817_);
if (lean_ptr_tag(v___x_889_) == 0)
{
lean_dec_ref_known(v___x_889_, 1);
v___y_866_ = v___y_817_;
goto v___jp_865_;
}
else
{
lean_dec_ref(v___f_863_);
return v___x_889_;
}
}
}
v___jp_891_:
{
lean_object* v___x_894_; lean_object* v___x_896_; 
lean_inc_ref(v___y_893_);
v___x_894_ = l_Lean_stringToMessageData(v___y_893_);
if (v_isShared_852_ == 0)
{
lean_ctor_set_tag(v___x_851_, 7);
lean_ctor_set(v___x_851_, 1, v___x_894_);
lean_ctor_set(v___x_851_, 0, v___y_892_);
v___x_896_ = v___x_851_;
goto v_reusejp_895_;
}
else
{
lean_object* v_reuseFailAlloc_906_; 
v_reuseFailAlloc_906_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_906_, 0, v___y_892_);
lean_ctor_set(v_reuseFailAlloc_906_, 1, v___x_894_);
v___x_896_ = v_reuseFailAlloc_906_;
goto v_reusejp_895_;
}
v_reusejp_895_:
{
lean_object* v___x_897_; lean_object* v___x_898_; lean_object* v___x_899_; lean_object* v___x_900_; uint8_t v___x_901_; 
v___x_897_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__9, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__9_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__9);
v___x_898_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_898_, 0, v___x_896_);
lean_ctor_set(v___x_898_, 1, v___x_897_);
v___x_899_ = l_Lean_MessageData_ofName(v_mod_813_);
v___x_900_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_900_, 0, v___x_898_);
lean_ctor_set(v___x_900_, 1, v___x_899_);
v___x_901_ = l_Lean_Name_isAnonymous(v_hint_815_);
if (v___x_901_ == 0)
{
lean_object* v___x_902_; lean_object* v___x_903_; lean_object* v___x_904_; 
v___x_902_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__11, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__11_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__11);
v___x_903_ = l_Lean_MessageData_ofName(v_hint_815_);
v___x_904_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_904_, 0, v___x_902_);
lean_ctor_set(v___x_904_, 1, v___x_903_);
v___y_885_ = v___x_900_;
v___y_886_ = v___x_904_;
goto v___jp_884_;
}
else
{
lean_object* v___x_905_; 
lean_dec(v_hint_815_);
v___x_905_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__12, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__12_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__12);
v___y_885_ = v___x_900_;
v___y_886_ = v___x_905_;
goto v___jp_884_;
}
}
}
}
v___jp_865_:
{
lean_object* v___x_867_; lean_object* v_env_868_; lean_object* v_nextMacroScope_869_; lean_object* v_ngen_870_; lean_object* v_auxDeclNGen_871_; lean_object* v_traceState_872_; lean_object* v_recordedDeps_873_; lean_object* v_messages_874_; lean_object* v_infoState_875_; lean_object* v_snapshotTasks_876_; lean_object* v_asyncMode_877_; uint8_t v_logWrites_878_; lean_object* v___x_879_; 
v___x_867_ = lean_st_ref_take(v___y_866_);
v_env_868_ = lean_ctor_get(v___x_867_, 0);
lean_inc_ref(v_env_868_);
v_nextMacroScope_869_ = lean_ctor_get(v___x_867_, 1);
lean_inc(v_nextMacroScope_869_);
v_ngen_870_ = lean_ctor_get(v___x_867_, 2);
lean_inc_ref(v_ngen_870_);
v_auxDeclNGen_871_ = lean_ctor_get(v___x_867_, 3);
lean_inc_ref(v_auxDeclNGen_871_);
v_traceState_872_ = lean_ctor_get(v___x_867_, 4);
lean_inc_ref(v_traceState_872_);
v_recordedDeps_873_ = lean_ctor_get(v___x_867_, 6);
lean_inc_ref(v_recordedDeps_873_);
v_messages_874_ = lean_ctor_get(v___x_867_, 7);
lean_inc_ref(v_messages_874_);
v_infoState_875_ = lean_ctor_get(v___x_867_, 8);
lean_inc_ref(v_infoState_875_);
v_snapshotTasks_876_ = lean_ctor_get(v___x_867_, 9);
lean_inc_ref(v_snapshotTasks_876_);
lean_dec(v___x_867_);
v_asyncMode_877_ = lean_ctor_get(v_toEnvExtension_842_, 2);
v_logWrites_878_ = lean_ctor_get_uint8(v_toEnvExtension_842_, sizeof(void*)*6);
v___x_879_ = lean_box(0);
if (v_logWrites_878_ == 0)
{
lean_object* v___x_880_; 
lean_inc_ref(v_toEnvExtension_842_);
v___x_880_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_842_, v_env_868_, v___f_863_, v_asyncMode_877_, v___x_845_, v___x_864_);
v___y_820_ = v_traceState_872_;
v___y_821_ = v_recordedDeps_873_;
v___y_822_ = v_messages_874_;
v___y_823_ = v___y_866_;
v___y_824_ = v___x_879_;
v___y_825_ = v_auxDeclNGen_871_;
v___y_826_ = v_ngen_870_;
v___y_827_ = v_snapshotTasks_876_;
v___y_828_ = v_infoState_875_;
v___y_829_ = v_nextMacroScope_869_;
v___y_830_ = v___x_880_;
goto v___jp_819_;
}
else
{
lean_object* v___x_881_; lean_object* v___x_882_; 
lean_inc_ref_n(v_toEnvExtension_842_, 2);
v___x_881_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_842_, v_env_868_);
lean_dec_ref(v_env_868_);
v___x_882_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_842_, v___x_881_, v___f_863_, v_asyncMode_877_, v___x_845_, v___x_864_);
v___y_820_ = v_traceState_872_;
v___y_821_ = v_recordedDeps_873_;
v___y_822_ = v_messages_874_;
v___y_823_ = v___y_866_;
v___y_824_ = v___x_879_;
v___y_825_ = v_auxDeclNGen_871_;
v___y_826_ = v_ngen_870_;
v___y_827_ = v_snapshotTasks_876_;
v___y_828_ = v_infoState_875_;
v___y_829_ = v_nextMacroScope_869_;
v___y_830_ = v___x_882_;
goto v___jp_819_;
}
}
}
else
{
lean_object* v___x_920_; lean_object* v___x_921_; 
lean_del_object(v___x_855_);
lean_del_object(v___x_851_);
lean_dec_ref_known(v_entry_838_, 1);
lean_dec(v_hint_815_);
lean_dec(v_mod_813_);
v___x_920_ = lean_box(0);
v___x_921_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_921_, 0, v___x_920_);
return v___x_921_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___boxed(lean_object* v_mod_926_, lean_object* v_isMeta_927_, lean_object* v_hint_928_, lean_object* v___y_929_, lean_object* v___y_930_, lean_object* v___y_931_){
_start:
{
uint8_t v_isMeta_boxed_932_; lean_object* v_res_933_; 
v_isMeta_boxed_932_ = lean_unbox(v_isMeta_927_);
v_res_933_ = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4(v_mod_926_, v_isMeta_boxed_932_, v_hint_928_, v___y_929_, v___y_930_);
lean_dec(v___y_930_);
lean_dec_ref(v___y_929_);
return v_res_933_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__5(lean_object* v___x_934_, lean_object* v_declName_935_, lean_object* v_as_936_, size_t v_sz_937_, size_t v_i_938_, lean_object* v_b_939_, lean_object* v___y_940_, lean_object* v___y_941_){
_start:
{
uint8_t v___x_943_; 
v___x_943_ = lean_usize_dec_lt(v_i_938_, v_sz_937_);
if (v___x_943_ == 0)
{
lean_object* v___x_944_; 
lean_dec(v_declName_935_);
v___x_944_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_944_, 0, v_b_939_);
return v___x_944_;
}
else
{
lean_object* v___x_945_; lean_object* v_modules_946_; lean_object* v___x_947_; lean_object* v_a_948_; lean_object* v___x_949_; lean_object* v_toImport_950_; lean_object* v_module_951_; lean_object* v___x_952_; uint8_t v___x_953_; lean_object* v___x_954_; 
v___x_945_ = l_Lean_Environment_header(v___x_934_);
v_modules_946_ = lean_ctor_get(v___x_945_, 3);
lean_inc_ref(v_modules_946_);
lean_dec_ref(v___x_945_);
v___x_947_ = l_Lean_instInhabitedEffectiveImport_default;
v_a_948_ = lean_array_uget_borrowed(v_as_936_, v_i_938_);
v___x_949_ = lean_array_get(v___x_947_, v_modules_946_, v_a_948_);
lean_dec_ref(v_modules_946_);
v_toImport_950_ = lean_ctor_get(v___x_949_, 0);
lean_inc_ref(v_toImport_950_);
lean_dec(v___x_949_);
v_module_951_ = lean_ctor_get(v_toImport_950_, 0);
lean_inc(v_module_951_);
lean_dec_ref(v_toImport_950_);
v___x_952_ = lean_box(0);
v___x_953_ = 0;
lean_inc(v_declName_935_);
v___x_954_ = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4(v_module_951_, v___x_953_, v_declName_935_, v___y_940_, v___y_941_);
if (lean_ptr_tag(v___x_954_) == 0)
{
size_t v___x_955_; size_t v___x_956_; 
lean_dec_ref_known(v___x_954_, 1);
v___x_955_ = ((size_t)1ULL);
v___x_956_ = lean_usize_add(v_i_938_, v___x_955_);
v_i_938_ = v___x_956_;
v_b_939_ = v___x_952_;
goto _start;
}
else
{
lean_dec(v_declName_935_);
return v___x_954_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__5___boxed(lean_object* v___x_958_, lean_object* v_declName_959_, lean_object* v_as_960_, lean_object* v_sz_961_, lean_object* v_i_962_, lean_object* v_b_963_, lean_object* v___y_964_, lean_object* v___y_965_, lean_object* v___y_966_){
_start:
{
size_t v_sz_boxed_967_; size_t v_i_boxed_968_; lean_object* v_res_969_; 
v_sz_boxed_967_ = lean_unbox_usize(v_sz_961_);
lean_dec(v_sz_961_);
v_i_boxed_968_ = lean_unbox_usize(v_i_962_);
lean_dec(v_i_962_);
v_res_969_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__5(v___x_958_, v_declName_959_, v_as_960_, v_sz_boxed_967_, v_i_boxed_968_, v_b_963_, v___y_964_, v___y_965_);
lean_dec(v___y_965_);
lean_dec_ref(v___y_964_);
lean_dec_ref(v_as_960_);
lean_dec_ref(v___x_958_);
return v_res_969_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6_spec__13___redArg(lean_object* v_a_970_, lean_object* v_x_971_){
_start:
{
if (!lean_is_scalar(v_x_971_))
{
lean_object* v_key_973_; lean_object* v_value_974_; lean_object* v_tail_975_; uint8_t v___x_976_; 
v_key_973_ = lean_ctor_get(v_x_971_, 0);
v_value_974_ = lean_ctor_get(v_x_971_, 1);
v_tail_975_ = lean_ctor_get(v_x_971_, 2);
v___x_976_ = lean_name_eq(v_key_973_, v_a_970_);
if (v___x_976_ == 0)
{
v_x_971_ = v_tail_975_;
goto _start;
}
else
{
lean_object* v___x_978_; 
lean_inc(v_value_974_);
v___x_978_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_978_, 0, v_value_974_);
return v___x_978_;
}
}
else
{
lean_object* v___x_972_; 
v___x_972_ = lean_box(0);
return v___x_972_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6_spec__13___redArg___boxed(lean_object* v_a_979_, lean_object* v_x_980_){
_start:
{
lean_object* v_res_981_; 
v_res_981_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6_spec__13___redArg(v_a_979_, v_x_980_);
lean_dec(v_x_980_);
lean_dec(v_a_979_);
return v_res_981_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6___redArg(lean_object* v_m_982_, lean_object* v_a_983_){
_start:
{
lean_object* v_buckets_984_; lean_object* v___x_985_; uint64_t v___y_987_; 
v_buckets_984_ = lean_ctor_get(v_m_982_, 1);
v___x_985_ = lean_array_get_size(v_buckets_984_);
if (lean_obj_tag(v_a_983_) == 0)
{
uint64_t v___x_1001_; 
v___x_1001_ = 1723ULL;
v___y_987_ = v___x_1001_;
goto v___jp_986_;
}
else
{
uint64_t v_hash_1002_; 
v_hash_1002_ = lean_ctor_get_uint64(v_a_983_, sizeof(void*)*2);
v___y_987_ = v_hash_1002_;
goto v___jp_986_;
}
v___jp_986_:
{
uint64_t v___x_988_; uint64_t v___x_989_; uint64_t v_fold_990_; uint64_t v___x_991_; uint64_t v___x_992_; uint64_t v___x_993_; size_t v___x_994_; size_t v___x_995_; size_t v___x_996_; size_t v___x_997_; size_t v___x_998_; lean_object* v___x_999_; lean_object* v___x_1000_; 
v___x_988_ = 32ULL;
v___x_989_ = lean_uint64_shift_right(v___y_987_, v___x_988_);
v_fold_990_ = lean_uint64_xor(v___y_987_, v___x_989_);
v___x_991_ = 16ULL;
v___x_992_ = lean_uint64_shift_right(v_fold_990_, v___x_991_);
v___x_993_ = lean_uint64_xor(v_fold_990_, v___x_992_);
v___x_994_ = lean_uint64_to_usize(v___x_993_);
v___x_995_ = lean_usize_of_nat(v___x_985_);
v___x_996_ = ((size_t)1ULL);
v___x_997_ = lean_usize_sub(v___x_995_, v___x_996_);
v___x_998_ = lean_usize_land(v___x_994_, v___x_997_);
v___x_999_ = lean_array_uget_borrowed(v_buckets_984_, v___x_998_);
v___x_1000_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6_spec__13___redArg(v_a_983_, v___x_999_);
return v___x_1000_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6___redArg___boxed(lean_object* v_m_1003_, lean_object* v_a_1004_){
_start:
{
lean_object* v_res_1005_; 
v_res_1005_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6___redArg(v_m_1003_, v_a_1004_);
lean_dec(v_a_1004_);
lean_dec_ref(v_m_1003_);
return v_res_1005_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__0(void){
_start:
{
lean_object* v___x_1006_; 
v___x_1006_ = l_Std_HashMap_instInhabited___redArg();
return v___x_1006_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__1(void){
_start:
{
lean_object* v___x_1007_; lean_object* v___x_1008_; 
v___x_1007_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__0, &l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__0_once, _init_l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__0);
v___x_1008_ = lean_thunk_pure(v___x_1007_);
return v___x_1008_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__2(void){
_start:
{
lean_object* v___x_1009_; lean_object* v___x_1010_; lean_object* v___x_1011_; 
v___x_1009_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__1, &l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__1_once, _init_l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__1);
v___x_1010_ = lean_box(0);
v___x_1011_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1011_, 0, v___x_1010_);
lean_ctor_set(v___x_1011_, 1, v___x_1009_);
return v___x_1011_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__3(void){
_start:
{
lean_object* v___x_1012_; lean_object* v___x_1013_; 
v___x_1012_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__2, &l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__2_once, _init_l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__2);
v___x_1013_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_1012_);
return v___x_1013_;
}
}
LEAN_EXPORT lean_object* l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2(lean_object* v_declName_1016_, uint8_t v_isMeta_1017_, lean_object* v___y_1018_, lean_object* v___y_1019_){
_start:
{
lean_object* v___x_1021_; lean_object* v_env_1025_; lean_object* v___y_1027_; lean_object* v___x_1040_; 
v___x_1021_ = lean_st_ref_get(v___y_1019_);
v_env_1025_ = lean_ctor_get(v___x_1021_, 0);
lean_inc_ref(v_env_1025_);
lean_dec(v___x_1021_);
v___x_1040_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1025_, v_declName_1016_);
if (!lean_is_scalar(v___x_1040_))
{
lean_object* v_val_1041_; lean_object* v___x_1042_; lean_object* v_modules_1043_; lean_object* v___x_1044_; uint8_t v___x_1045_; 
v_val_1041_ = lean_ctor_get(v___x_1040_, 0);
lean_inc(v_val_1041_);
lean_dec_ref_known(v___x_1040_, 1);
v___x_1042_ = l_Lean_Environment_header(v_env_1025_);
v_modules_1043_ = lean_ctor_get(v___x_1042_, 3);
lean_inc_ref(v_modules_1043_);
lean_dec_ref(v___x_1042_);
v___x_1044_ = lean_array_get_size(v_modules_1043_);
v___x_1045_ = lean_nat_dec_lt(v_val_1041_, v___x_1044_);
if (v___x_1045_ == 0)
{
lean_dec_ref(v_modules_1043_);
lean_dec(v_val_1041_);
lean_dec_ref(v_env_1025_);
lean_dec(v_declName_1016_);
goto v___jp_1022_;
}
else
{
lean_object* v___x_1046_; lean_object* v___x_1047_; uint8_t v___y_1049_; 
v___x_1046_ = lean_array_fget(v_modules_1043_, v_val_1041_);
lean_dec(v_val_1041_);
lean_dec_ref(v_modules_1043_);
v___x_1047_ = lean_st_ref_get(v___y_1019_);
if (v_isMeta_1017_ == 0)
{
lean_dec(v___x_1047_);
v___y_1049_ = v_isMeta_1017_;
goto v___jp_1048_;
}
else
{
lean_object* v_env_1066_; lean_object* v___x_1067_; uint8_t v___x_1068_; 
v_env_1066_ = lean_ctor_get(v___x_1047_, 0);
lean_inc_ref(v_env_1066_);
lean_dec(v___x_1047_);
v___x_1067_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1066_, v_declName_1016_);
lean_inc(v_declName_1016_);
v___x_1068_ = l_Lean_isMarkedMeta(v_env_1066_, v_declName_1016_, v___x_1067_);
lean_dec(v___x_1067_);
lean_dec_ref(v_env_1066_);
if (v___x_1068_ == 0)
{
v___y_1049_ = v_isMeta_1017_;
goto v___jp_1048_;
}
else
{
uint8_t v___x_1069_; 
v___x_1069_ = 0;
v___y_1049_ = v___x_1069_;
goto v___jp_1048_;
}
}
v___jp_1048_:
{
lean_object* v_toImport_1050_; lean_object* v_module_1051_; lean_object* v___x_1052_; 
v_toImport_1050_ = lean_ctor_get(v___x_1046_, 0);
lean_inc_ref(v_toImport_1050_);
lean_dec(v___x_1046_);
v_module_1051_ = lean_ctor_get(v_toImport_1050_, 0);
lean_inc(v_module_1051_);
lean_dec_ref(v_toImport_1050_);
lean_inc(v_declName_1016_);
v___x_1052_ = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4(v_module_1051_, v___y_1049_, v_declName_1016_, v___y_1018_, v___y_1019_);
if (lean_ptr_tag(v___x_1052_) == 0)
{
lean_object* v___x_1053_; lean_object* v_toEnvExtension_1054_; lean_object* v___x_1055_; lean_object* v___x_1056_; uint8_t v___x_1057_; lean_object* v___x_1058_; lean_object* v___x_1059_; lean_object* v_state_1060_; lean_object* v_snd_1061_; lean_object* v___x_1062_; lean_object* v___x_1063_; 
lean_dec_ref_known(v___x_1052_, 1);
v___x_1053_ = l_Lean_indirectModUseExt;
v_toEnvExtension_1054_ = lean_ctor_get(v___x_1053_, 0);
v___x_1055_ = lean_box(1);
v___x_1056_ = lean_box(0);
v___x_1057_ = 0;
v___x_1058_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__3, &l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__3_once, _init_l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__3);
v___x_1059_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1058_, v_toEnvExtension_1054_, v_env_1025_, v___x_1055_, v___x_1056_, v___x_1057_);
v_state_1060_ = lean_ctor_get(v___x_1059_, 1);
lean_inc(v_state_1060_);
lean_dec(v___x_1059_);
v_snd_1061_ = lean_ctor_get(v_state_1060_, 1);
lean_inc(v_snd_1061_);
lean_dec(v_state_1060_);
v___x_1062_ = lean_thunk_get_own(v_snd_1061_);
lean_dec(v_snd_1061_);
v___x_1063_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6___redArg(v___x_1062_, v_declName_1016_);
lean_dec(v___x_1062_);
if (!lean_is_scalar(v___x_1063_))
{
lean_object* v_val_1065_; 
v_val_1065_ = lean_ctor_get(v___x_1063_, 0);
lean_inc(v_val_1065_);
lean_dec_ref_known(v___x_1063_, 1);
v___y_1027_ = v_val_1065_;
goto v___jp_1026_;
}
else
{
lean_object* v___x_1064_; 
v___x_1064_ = ((lean_object*)(l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___closed__4));
v___y_1027_ = v___x_1064_;
goto v___jp_1026_;
}
}
else
{
lean_dec_ref(v_env_1025_);
lean_dec(v_declName_1016_);
return v___x_1052_;
}
}
}
}
else
{
lean_dec_ref(v_env_1025_);
lean_dec(v_declName_1016_);
goto v___jp_1022_;
}
v___jp_1022_:
{
lean_object* v___x_1023_; lean_object* v___x_1024_; 
v___x_1023_ = lean_box(0);
v___x_1024_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1024_, 0, v___x_1023_);
return v___x_1024_;
}
v___jp_1026_:
{
lean_object* v___x_1028_; size_t v_sz_1029_; size_t v___x_1030_; lean_object* v___x_1031_; 
v___x_1028_ = lean_box(0);
v_sz_1029_ = lean_array_size(v___y_1027_);
v___x_1030_ = ((size_t)0ULL);
v___x_1031_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__5(v_env_1025_, v_declName_1016_, v___y_1027_, v_sz_1029_, v___x_1030_, v___x_1028_, v___y_1018_, v___y_1019_);
lean_dec_ref(v___y_1027_);
lean_dec_ref(v_env_1025_);
if (lean_ptr_tag(v___x_1031_) == 0)
{
lean_object* v___x_1033_; uint8_t v_isShared_1034_; uint8_t v_isSharedCheck_1038_; 
v_isSharedCheck_1038_ = !lean_is_exclusive(v___x_1031_);
if (v_isSharedCheck_1038_ == 0)
{
lean_object* v_unused_1039_; 
v_unused_1039_ = lean_ctor_get(v___x_1031_, 0);
lean_dec(v_unused_1039_);
v___x_1033_ = v___x_1031_;
v_isShared_1034_ = v_isSharedCheck_1038_;
goto v_resetjp_1032_;
}
else
{
lean_dec(v___x_1031_);
v___x_1033_ = lean_box(0);
v_isShared_1034_ = v_isSharedCheck_1038_;
goto v_resetjp_1032_;
}
v_resetjp_1032_:
{
lean_object* v___x_1036_; 
if (v_isShared_1034_ == 0)
{
lean_ctor_set(v___x_1033_, 0, v___x_1028_);
v___x_1036_ = v___x_1033_;
goto v_reusejp_1035_;
}
else
{
lean_object* v_reuseFailAlloc_1037_; 
v_reuseFailAlloc_1037_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1037_, 0, v___x_1028_);
v___x_1036_ = v_reuseFailAlloc_1037_;
goto v_reusejp_1035_;
}
v_reusejp_1035_:
{
return v___x_1036_;
}
}
}
else
{
return v___x_1031_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2___boxed(lean_object* v_declName_1070_, lean_object* v_isMeta_1071_, lean_object* v___y_1072_, lean_object* v___y_1073_, lean_object* v___y_1074_){
_start:
{
uint8_t v_isMeta_boxed_1075_; lean_object* v_res_1076_; 
v_isMeta_boxed_1075_ = lean_unbox(v_isMeta_1071_);
v_res_1076_ = l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2(v_declName_1070_, v_isMeta_boxed_1075_, v___y_1072_, v___y_1073_);
lean_dec(v___y_1073_);
lean_dec_ref(v___y_1072_);
return v_res_1076_;
}
}
static lean_object* _init_l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11___redArg___closed__0(void){
_start:
{
lean_object* v___x_1077_; lean_object* v___x_1078_; 
v___x_1077_ = l_Lean_Linter_instInhabitedLinterSetsState_default;
v___x_1078_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_1077_);
return v___x_1078_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11___redArg(lean_object* v_o_1079_, lean_object* v___y_1080_){
_start:
{
lean_object* v___x_1082_; lean_object* v_env_1083_; lean_object* v___x_1084_; lean_object* v_toEnvExtension_1085_; lean_object* v_asyncMode_1086_; lean_object* v___x_1087_; uint8_t v___x_1088_; lean_object* v___x_1089_; lean_object* v___x_1090_; lean_object* v_state_1091_; lean_object* v_merged_1092_; lean_object* v___x_1094_; uint8_t v_isShared_1095_; uint8_t v_isSharedCheck_1100_; 
v___x_1082_ = lean_st_ref_get(v___y_1080_);
v_env_1083_ = lean_ctor_get(v___x_1082_, 0);
lean_inc_ref(v_env_1083_);
lean_dec(v___x_1082_);
v___x_1084_ = l_Lean_Linter_linterSetsExt;
v_toEnvExtension_1085_ = lean_ctor_get(v___x_1084_, 0);
v_asyncMode_1086_ = lean_ctor_get(v_toEnvExtension_1085_, 2);
v___x_1087_ = lean_box(0);
v___x_1088_ = 0;
v___x_1089_ = lean_obj_once(&l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11___redArg___closed__0, &l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11___redArg___closed__0_once, _init_l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11___redArg___closed__0);
v___x_1090_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1089_, v_toEnvExtension_1085_, v_env_1083_, v_asyncMode_1086_, v___x_1087_, v___x_1088_);
lean_dec_ref(v_env_1083_);
v_state_1091_ = lean_ctor_get(v___x_1090_, 1);
lean_inc(v_state_1091_);
lean_dec(v___x_1090_);
v_merged_1092_ = lean_ctor_get(v_state_1091_, 0);
v_isSharedCheck_1100_ = !lean_is_exclusive(v_state_1091_);
if (v_isSharedCheck_1100_ == 0)
{
lean_object* v_unused_1101_; 
v_unused_1101_ = lean_ctor_get(v_state_1091_, 1);
lean_dec(v_unused_1101_);
v___x_1094_ = v_state_1091_;
v_isShared_1095_ = v_isSharedCheck_1100_;
goto v_resetjp_1093_;
}
else
{
lean_inc(v_merged_1092_);
lean_dec(v_state_1091_);
v___x_1094_ = lean_box(0);
v_isShared_1095_ = v_isSharedCheck_1100_;
goto v_resetjp_1093_;
}
v_resetjp_1093_:
{
lean_object* v___x_1097_; 
if (v_isShared_1095_ == 0)
{
lean_ctor_set(v___x_1094_, 1, v_merged_1092_);
lean_ctor_set(v___x_1094_, 0, v_o_1079_);
v___x_1097_ = v___x_1094_;
goto v_reusejp_1096_;
}
else
{
lean_object* v_reuseFailAlloc_1099_; 
v_reuseFailAlloc_1099_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1099_, 0, v_o_1079_);
lean_ctor_set(v_reuseFailAlloc_1099_, 1, v_merged_1092_);
v___x_1097_ = v_reuseFailAlloc_1099_;
goto v_reusejp_1096_;
}
v_reusejp_1096_:
{
lean_object* v___x_1098_; 
v___x_1098_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1098_, 0, v___x_1097_);
return v___x_1098_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11___redArg___boxed(lean_object* v_o_1102_, lean_object* v___y_1103_, lean_object* v___y_1104_){
_start:
{
lean_object* v_res_1105_; 
v_res_1105_ = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11___redArg(v_o_1102_, v___y_1103_);
lean_dec(v___y_1103_);
return v_res_1105_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5(lean_object* v___y_1106_, lean_object* v___y_1107_){
_start:
{
lean_object* v___x_1109_; lean_object* v___x_1110_; 
v___x_1109_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1106_);
v___x_1110_ = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11___redArg(v___x_1109_, v___y_1107_);
return v___x_1110_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5___boxed(lean_object* v___y_1111_, lean_object* v___y_1112_, lean_object* v___y_1113_){
_start:
{
lean_object* v_res_1114_; 
v_res_1114_ = l_Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5(v___y_1111_, v___y_1112_);
lean_dec(v___y_1112_);
lean_dec_ref(v___y_1111_);
return v_res_1114_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8___redArg___closed__0(void){
_start:
{
lean_object* v___x_1115_; lean_object* v___x_1116_; 
v___x_1115_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__0);
v___x_1116_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1116_, 0, v___x_1115_);
return v___x_1116_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8___redArg(){
_start:
{
lean_object* v___x_1118_; 
v___x_1118_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8___redArg___closed__0);
return v___x_1118_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8___redArg___boxed(lean_object* v___dummy_1119_){
_start:
{
lean_object* v_res_1120_; 
v_res_1120_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8___redArg();
return v_res_1120_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___redArg(lean_object* v_msg_1121_, lean_object* v___y_1122_, lean_object* v___y_1123_){
_start:
{
lean_object* v_ref_1125_; lean_object* v___x_1126_; lean_object* v_a_1127_; lean_object* v___x_1129_; uint8_t v_isShared_1130_; uint8_t v_isSharedCheck_1135_; 
v_ref_1125_ = lean_ctor_get(v___y_1122_, 2);
v___x_1126_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0(v_msg_1121_, v___y_1122_, v___y_1123_);
v_a_1127_ = lean_ctor_get(v___x_1126_, 0);
v_isSharedCheck_1135_ = !lean_is_exclusive(v___x_1126_);
if (v_isSharedCheck_1135_ == 0)
{
v___x_1129_ = v___x_1126_;
v_isShared_1130_ = v_isSharedCheck_1135_;
goto v_resetjp_1128_;
}
else
{
lean_inc(v_a_1127_);
lean_dec(v___x_1126_);
v___x_1129_ = lean_box(0);
v_isShared_1130_ = v_isSharedCheck_1135_;
goto v_resetjp_1128_;
}
v_resetjp_1128_:
{
lean_object* v___x_1131_; lean_object* v___x_1133_; 
lean_inc(v_ref_1125_);
v___x_1131_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1131_, 0, v_ref_1125_);
lean_ctor_set(v___x_1131_, 1, v_a_1127_);
if (v_isShared_1130_ == 0)
{
lean_ctor_set_tag(v___x_1129_, 1);
lean_ctor_set(v___x_1129_, 0, v___x_1131_);
v___x_1133_ = v___x_1129_;
goto v_reusejp_1132_;
}
else
{
lean_object* v_reuseFailAlloc_1134_; 
v_reuseFailAlloc_1134_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1134_, 0, v___x_1131_);
v___x_1133_ = v_reuseFailAlloc_1134_;
goto v_reusejp_1132_;
}
v_reusejp_1132_:
{
return v___x_1133_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___redArg___boxed(lean_object* v_msg_1136_, lean_object* v___y_1137_, lean_object* v___y_1138_, lean_object* v___y_1139_){
_start:
{
lean_object* v_res_1140_; 
v_res_1140_ = l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___redArg(v_msg_1136_, v___y_1137_, v___y_1138_);
lean_dec(v___y_1138_);
lean_dec_ref(v___y_1137_);
return v_res_1140_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__45___redArg(lean_object* v_opt_1141_, lean_object* v___y_1142_){
_start:
{
lean_object* v___x_1144_; uint8_t v___x_1145_; lean_object* v___x_1146_; lean_object* v___x_1147_; lean_object* v___x_1148_; 
v___x_1144_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1142_);
v___x_1145_ = l_Lean_Option_get___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6(v___x_1144_, v_opt_1141_);
lean_dec_ref(v___x_1144_);
v___x_1146_ = lean_box(v___x_1145_);
v___x_1147_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1147_, 0, v___x_1146_);
v___x_1148_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1148_, 0, v___x_1147_);
return v___x_1148_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__45___redArg___boxed(lean_object* v_opt_1149_, lean_object* v___y_1150_, lean_object* v___y_1151_){
_start:
{
lean_object* v_res_1152_; 
v_res_1152_ = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__45___redArg(v_opt_1149_, v___y_1150_);
lean_dec_ref(v___y_1150_);
lean_dec_ref(v_opt_1149_);
return v_res_1152_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49_spec__51_spec__53(lean_object* v_msgData_1153_, lean_object* v___y_1154_, lean_object* v___y_1155_, lean_object* v___y_1156_, lean_object* v___y_1157_){
_start:
{
lean_object* v___x_1159_; lean_object* v_env_1160_; uint8_t v___x_1161_; lean_object* v_env_1162_; lean_object* v___x_1163_; lean_object* v_toCold_1164_; lean_object* v_mctx_1165_; lean_object* v_lctx_1166_; lean_object* v_options_1167_; lean_object* v___x_1168_; lean_object* v___x_1169_; lean_object* v___x_1170_; 
v___x_1159_ = lean_st_ref_get(v___y_1157_);
v_env_1160_ = lean_ctor_get(v___x_1159_, 0);
lean_inc_ref(v_env_1160_);
lean_dec(v___x_1159_);
v___x_1161_ = 0;
v_env_1162_ = l_Lean_Environment_setRecordingDeps(v_env_1160_, v___x_1161_);
v___x_1163_ = lean_st_ref_get(v___y_1155_);
v_toCold_1164_ = lean_ctor_get(v___y_1156_, 0);
v_mctx_1165_ = lean_ctor_get(v___x_1163_, 0);
lean_inc_ref(v_mctx_1165_);
lean_dec(v___x_1163_);
v_lctx_1166_ = lean_ctor_get(v___y_1154_, 2);
v_options_1167_ = lean_ctor_get(v_toCold_1164_, 2);
lean_inc_ref(v_options_1167_);
lean_inc_ref(v_lctx_1166_);
v___x_1168_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1168_, 0, v_env_1162_);
lean_ctor_set(v___x_1168_, 1, v_mctx_1165_);
lean_ctor_set(v___x_1168_, 2, v_lctx_1166_);
lean_ctor_set(v___x_1168_, 3, v_options_1167_);
v___x_1169_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1169_, 0, v___x_1168_);
lean_ctor_set(v___x_1169_, 1, v_msgData_1153_);
v___x_1170_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1170_, 0, v___x_1169_);
return v___x_1170_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49_spec__51_spec__53___boxed(lean_object* v_msgData_1171_, lean_object* v___y_1172_, lean_object* v___y_1173_, lean_object* v___y_1174_, lean_object* v___y_1175_, lean_object* v___y_1176_){
_start:
{
lean_object* v_res_1177_; 
v_res_1177_ = l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49_spec__51_spec__53(v_msgData_1171_, v___y_1172_, v___y_1173_, v___y_1174_, v___y_1175_);
lean_dec(v___y_1175_);
lean_dec_ref(v___y_1174_);
lean_dec(v___y_1173_);
lean_dec_ref(v___y_1172_);
return v_res_1177_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49_spec__51(lean_object* v_ref_1180_, lean_object* v_msgData_1181_, uint8_t v_severity_1182_, uint8_t v_isSilent_1183_, lean_object* v___y_1184_, lean_object* v___y_1185_, lean_object* v___y_1186_, lean_object* v___y_1187_){
_start:
{
lean_object* v_a_1190_; lean_object* v___y_1194_; lean_object* v___y_1195_; lean_object* v___y_1196_; lean_object* v___y_1197_; lean_object* v___y_1198_; uint8_t v___y_1199_; uint8_t v___y_1200_; lean_object* v_toCold_1201_; lean_object* v___y_1202_; lean_object* v___y_1230_; lean_object* v___y_1231_; lean_object* v___y_1232_; uint8_t v___y_1233_; lean_object* v___y_1234_; uint8_t v___y_1235_; uint8_t v___y_1236_; lean_object* v___y_1237_; uint8_t v___y_1256_; lean_object* v___y_1257_; lean_object* v___y_1258_; lean_object* v___y_1259_; uint8_t v___y_1260_; uint8_t v___y_1261_; lean_object* v___y_1262_; uint8_t v___y_1266_; uint8_t v___y_1267_; uint8_t v___x_1277_; uint8_t v___y_1279_; uint8_t v___x_1285_; 
v___x_1277_ = 2;
v___x_1285_ = l_Lean_instBEqMessageSeverity_beq(v_severity_1182_, v___x_1277_);
if (v___x_1285_ == 0)
{
v___y_1279_ = v___x_1285_;
goto v___jp_1278_;
}
else
{
uint8_t v___x_1286_; 
lean_inc_ref(v_msgData_1181_);
v___x_1286_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_1181_);
if (v___x_1286_ == 0)
{
v___y_1279_ = v___x_1286_;
goto v___jp_1278_;
}
else
{
lean_object* v___x_1287_; lean_object* v___x_1288_; 
lean_dec_ref(v_msgData_1181_);
v___x_1287_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49_spec__51___closed__0));
v___x_1288_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1288_, 0, v___x_1287_);
return v___x_1288_;
}
}
v___jp_1189_:
{
lean_object* v___x_1191_; lean_object* v___x_1192_; 
v___x_1191_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1191_, 0, v_a_1190_);
v___x_1192_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1192_, 0, v___x_1191_);
return v___x_1192_;
}
v___jp_1193_:
{
lean_object* v_currNamespace_1203_; lean_object* v_openDecls_1204_; lean_object* v___x_1205_; lean_object* v___x_1206_; lean_object* v___x_1207_; lean_object* v___x_1208_; lean_object* v_env_1209_; lean_object* v_nextMacroScope_1210_; lean_object* v_ngen_1211_; lean_object* v_auxDeclNGen_1212_; lean_object* v_traceState_1213_; lean_object* v_cache_1214_; lean_object* v_recordedDeps_1215_; lean_object* v_messages_1216_; lean_object* v_infoState_1217_; lean_object* v_snapshotTasks_1218_; lean_object* v___x_1220_; uint8_t v_isShared_1221_; uint8_t v_isSharedCheck_1228_; 
v_currNamespace_1203_ = lean_ctor_get(v_toCold_1201_, 4);
v_openDecls_1204_ = lean_ctor_get(v_toCold_1201_, 5);
lean_inc(v_openDecls_1204_);
lean_inc(v_currNamespace_1203_);
v___x_1205_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1205_, 0, v_currNamespace_1203_);
lean_ctor_set(v___x_1205_, 1, v_openDecls_1204_);
v___x_1206_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1206_, 0, v___x_1205_);
lean_ctor_set(v___x_1206_, 1, v___y_1194_);
lean_inc_ref(v___y_1197_);
lean_inc_ref(v___y_1198_);
v___x_1207_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_1207_, 0, v___y_1198_);
lean_ctor_set(v___x_1207_, 1, v___y_1195_);
lean_ctor_set(v___x_1207_, 2, v___y_1196_);
lean_ctor_set(v___x_1207_, 3, v___y_1197_);
lean_ctor_set(v___x_1207_, 4, v___x_1206_);
lean_ctor_set_uint8(v___x_1207_, sizeof(void*)*5, v___y_1200_);
lean_ctor_set_uint8(v___x_1207_, sizeof(void*)*5 + 1, v___y_1199_);
lean_ctor_set_uint8(v___x_1207_, sizeof(void*)*5 + 2, v_isSilent_1183_);
v___x_1208_ = lean_st_ref_take(v___y_1202_);
v_env_1209_ = lean_ctor_get(v___x_1208_, 0);
v_nextMacroScope_1210_ = lean_ctor_get(v___x_1208_, 1);
v_ngen_1211_ = lean_ctor_get(v___x_1208_, 2);
v_auxDeclNGen_1212_ = lean_ctor_get(v___x_1208_, 3);
v_traceState_1213_ = lean_ctor_get(v___x_1208_, 4);
v_cache_1214_ = lean_ctor_get(v___x_1208_, 5);
v_recordedDeps_1215_ = lean_ctor_get(v___x_1208_, 6);
v_messages_1216_ = lean_ctor_get(v___x_1208_, 7);
v_infoState_1217_ = lean_ctor_get(v___x_1208_, 8);
v_snapshotTasks_1218_ = lean_ctor_get(v___x_1208_, 9);
v_isSharedCheck_1228_ = !lean_is_exclusive(v___x_1208_);
if (v_isSharedCheck_1228_ == 0)
{
v___x_1220_ = v___x_1208_;
v_isShared_1221_ = v_isSharedCheck_1228_;
goto v_resetjp_1219_;
}
else
{
lean_inc(v_snapshotTasks_1218_);
lean_inc(v_infoState_1217_);
lean_inc(v_messages_1216_);
lean_inc(v_recordedDeps_1215_);
lean_inc(v_cache_1214_);
lean_inc(v_traceState_1213_);
lean_inc(v_auxDeclNGen_1212_);
lean_inc(v_ngen_1211_);
lean_inc(v_nextMacroScope_1210_);
lean_inc(v_env_1209_);
lean_dec(v___x_1208_);
v___x_1220_ = lean_box(0);
v_isShared_1221_ = v_isSharedCheck_1228_;
goto v_resetjp_1219_;
}
v_resetjp_1219_:
{
lean_object* v___x_1222_; lean_object* v___x_1223_; lean_object* v___x_1225_; 
v___x_1222_ = lean_box(0);
v___x_1223_ = l_Lean_MessageLog_add(v___x_1207_, v_messages_1216_);
if (v_isShared_1221_ == 0)
{
lean_ctor_set(v___x_1220_, 7, v___x_1223_);
v___x_1225_ = v___x_1220_;
goto v_reusejp_1224_;
}
else
{
lean_object* v_reuseFailAlloc_1227_; 
v_reuseFailAlloc_1227_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1227_, 0, v_env_1209_);
lean_ctor_set(v_reuseFailAlloc_1227_, 1, v_nextMacroScope_1210_);
lean_ctor_set(v_reuseFailAlloc_1227_, 2, v_ngen_1211_);
lean_ctor_set(v_reuseFailAlloc_1227_, 3, v_auxDeclNGen_1212_);
lean_ctor_set(v_reuseFailAlloc_1227_, 4, v_traceState_1213_);
lean_ctor_set(v_reuseFailAlloc_1227_, 5, v_cache_1214_);
lean_ctor_set(v_reuseFailAlloc_1227_, 6, v_recordedDeps_1215_);
lean_ctor_set(v_reuseFailAlloc_1227_, 7, v___x_1223_);
lean_ctor_set(v_reuseFailAlloc_1227_, 8, v_infoState_1217_);
lean_ctor_set(v_reuseFailAlloc_1227_, 9, v_snapshotTasks_1218_);
v___x_1225_ = v_reuseFailAlloc_1227_;
goto v_reusejp_1224_;
}
v_reusejp_1224_:
{
lean_object* v___x_1226_; 
v___x_1226_ = lean_st_ref_put(v___y_1202_, v___x_1225_);
v_a_1190_ = v___x_1222_;
goto v___jp_1189_;
}
}
}
v___jp_1229_:
{
lean_object* v_fileName_1238_; lean_object* v_fileMap_1239_; lean_object* v___x_1240_; lean_object* v___x_1241_; lean_object* v_a_1242_; lean_object* v___x_1244_; uint8_t v_isShared_1245_; uint8_t v_isSharedCheck_1254_; 
v_fileName_1238_ = lean_ctor_get(v___y_1234_, 0);
v_fileMap_1239_ = lean_ctor_get(v___y_1234_, 1);
v___x_1240_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_1181_);
v___x_1241_ = l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49_spec__51_spec__53(v___x_1240_, v___y_1184_, v___y_1185_, v___y_1186_, v___y_1187_);
v_a_1242_ = lean_ctor_get(v___x_1241_, 0);
v_isSharedCheck_1254_ = !lean_is_exclusive(v___x_1241_);
if (v_isSharedCheck_1254_ == 0)
{
v___x_1244_ = v___x_1241_;
v_isShared_1245_ = v_isSharedCheck_1254_;
goto v_resetjp_1243_;
}
else
{
lean_inc(v_a_1242_);
lean_dec(v___x_1241_);
v___x_1244_ = lean_box(0);
v_isShared_1245_ = v_isSharedCheck_1254_;
goto v_resetjp_1243_;
}
v_resetjp_1243_:
{
lean_object* v___x_1246_; lean_object* v___x_1247_; lean_object* v___x_1249_; 
lean_inc_ref_n(v_fileMap_1239_, 2);
v___x_1246_ = l_Lean_FileMap_toPosition(v_fileMap_1239_, v___y_1232_);
lean_dec(v___y_1232_);
v___x_1247_ = l_Lean_FileMap_toPosition(v_fileMap_1239_, v___y_1237_);
lean_dec(v___y_1237_);
if (v_isShared_1245_ == 0)
{
lean_ctor_set_tag(v___x_1244_, 1);
lean_ctor_set(v___x_1244_, 0, v___x_1247_);
v___x_1249_ = v___x_1244_;
goto v_reusejp_1248_;
}
else
{
lean_object* v_reuseFailAlloc_1253_; 
v_reuseFailAlloc_1253_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1253_, 0, v___x_1247_);
v___x_1249_ = v_reuseFailAlloc_1253_;
goto v_reusejp_1248_;
}
v_reusejp_1248_:
{
lean_object* v___x_1250_; 
v___x_1250_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___closed__0));
if (v___y_1233_ == 0)
{
lean_dec_ref(v___y_1231_);
v___y_1194_ = v_a_1242_;
v___y_1195_ = v___x_1246_;
v___y_1196_ = v___x_1249_;
v___y_1197_ = v___x_1250_;
v___y_1198_ = v_fileName_1238_;
v___y_1199_ = v___y_1235_;
v___y_1200_ = v___y_1236_;
v_toCold_1201_ = v___y_1230_;
v___y_1202_ = v___y_1187_;
goto v___jp_1193_;
}
else
{
uint8_t v___x_1251_; 
lean_inc(v_a_1242_);
v___x_1251_ = l_Lean_MessageData_hasTag(v___y_1231_, v_a_1242_);
if (v___x_1251_ == 0)
{
lean_object* v___x_1252_; 
lean_dec_ref(v___x_1249_);
lean_dec_ref(v___x_1246_);
lean_dec(v_a_1242_);
v___x_1252_ = lean_box(0);
v_a_1190_ = v___x_1252_;
goto v___jp_1189_;
}
else
{
v___y_1194_ = v_a_1242_;
v___y_1195_ = v___x_1246_;
v___y_1196_ = v___x_1249_;
v___y_1197_ = v___x_1250_;
v___y_1198_ = v_fileName_1238_;
v___y_1199_ = v___y_1235_;
v___y_1200_ = v___y_1236_;
v_toCold_1201_ = v___y_1230_;
v___y_1202_ = v___y_1187_;
goto v___jp_1193_;
}
}
}
}
}
v___jp_1255_:
{
lean_object* v___x_1263_; 
v___x_1263_ = l_Lean_Syntax_getTailPos_x3f(v___y_1259_, v___y_1261_);
lean_dec(v___y_1259_);
if (!lean_is_scalar(v___x_1263_))
{
lean_object* v_val_1264_; 
v_val_1264_ = lean_ctor_get(v___x_1263_, 0);
lean_inc(v_val_1264_);
lean_dec_ref_known(v___x_1263_, 1);
v___y_1230_ = v___y_1257_;
v___y_1231_ = v___y_1258_;
v___y_1232_ = v___y_1262_;
v___y_1233_ = v___y_1256_;
v___y_1234_ = v___y_1257_;
v___y_1235_ = v___y_1260_;
v___y_1236_ = v___y_1261_;
v___y_1237_ = v_val_1264_;
goto v___jp_1229_;
}
else
{
lean_inc(v___y_1262_);
v___y_1230_ = v___y_1257_;
v___y_1231_ = v___y_1258_;
v___y_1232_ = v___y_1262_;
v___y_1233_ = v___y_1256_;
v___y_1234_ = v___y_1257_;
v___y_1235_ = v___y_1260_;
v___y_1236_ = v___y_1261_;
v___y_1237_ = v___y_1262_;
goto v___jp_1229_;
}
}
v___jp_1265_:
{
lean_object* v_toCold_1268_; lean_object* v_ref_1269_; uint8_t v_suppressElabErrors_1270_; lean_object* v___x_1271_; lean_object* v___f_1272_; lean_object* v_ref_1273_; lean_object* v___x_1274_; 
v_toCold_1268_ = lean_ctor_get(v___y_1186_, 0);
v_ref_1269_ = lean_ctor_get(v___y_1186_, 2);
v_suppressElabErrors_1270_ = lean_ctor_get_uint8(v___y_1186_, sizeof(void*)*3 + 2);
v___x_1271_ = lean_box(v_suppressElabErrors_1270_);
v___f_1272_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1272_, 0, v___x_1271_);
v_ref_1273_ = l_Lean_replaceRef(v_ref_1180_, v_ref_1269_);
v___x_1274_ = l_Lean_Syntax_getPos_x3f(v_ref_1273_, v___y_1266_);
if (!lean_is_scalar(v___x_1274_))
{
lean_object* v_val_1276_; 
v_val_1276_ = lean_ctor_get(v___x_1274_, 0);
lean_inc(v_val_1276_);
lean_dec_ref_known(v___x_1274_, 1);
v___y_1256_ = v_suppressElabErrors_1270_;
v___y_1257_ = v_toCold_1268_;
v___y_1258_ = v___f_1272_;
v___y_1259_ = v_ref_1273_;
v___y_1260_ = v___y_1267_;
v___y_1261_ = v___y_1266_;
v___y_1262_ = v_val_1276_;
goto v___jp_1255_;
}
else
{
lean_object* v___x_1275_; 
v___x_1275_ = lean_unsigned_to_nat(0u);
v___y_1256_ = v_suppressElabErrors_1270_;
v___y_1257_ = v_toCold_1268_;
v___y_1258_ = v___f_1272_;
v___y_1259_ = v_ref_1273_;
v___y_1260_ = v___y_1267_;
v___y_1261_ = v___y_1266_;
v___y_1262_ = v___x_1275_;
goto v___jp_1255_;
}
}
v___jp_1278_:
{
uint8_t v___x_1280_; uint8_t v___x_1281_; 
v___x_1280_ = 1;
v___x_1281_ = l_Lean_instBEqMessageSeverity_beq(v_severity_1182_, v___x_1280_);
if (v___x_1281_ == 0)
{
v___y_1266_ = v___y_1279_;
v___y_1267_ = v_severity_1182_;
goto v___jp_1265_;
}
else
{
lean_object* v___x_1282_; lean_object* v___x_1283_; uint8_t v___x_1284_; 
v___x_1282_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1186_);
v___x_1283_ = l_Lean_warningAsError;
v___x_1284_ = l_Lean_Option_get___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6(v___x_1282_, v___x_1283_);
lean_dec_ref(v___x_1282_);
if (v___x_1284_ == 0)
{
v___y_1266_ = v___y_1279_;
v___y_1267_ = v_severity_1182_;
goto v___jp_1265_;
}
else
{
v___y_1266_ = v___y_1279_;
v___y_1267_ = v___x_1277_;
goto v___jp_1265_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49_spec__51___boxed(lean_object* v_ref_1289_, lean_object* v_msgData_1290_, lean_object* v_severity_1291_, lean_object* v_isSilent_1292_, lean_object* v___y_1293_, lean_object* v___y_1294_, lean_object* v___y_1295_, lean_object* v___y_1296_, lean_object* v___y_1297_){
_start:
{
uint8_t v_severity_boxed_1298_; uint8_t v_isSilent_boxed_1299_; lean_object* v_res_1300_; 
v_severity_boxed_1298_ = lean_unbox(v_severity_1291_);
v_isSilent_boxed_1299_ = lean_unbox(v_isSilent_1292_);
v_res_1300_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49_spec__51(v_ref_1289_, v_msgData_1290_, v_severity_boxed_1298_, v_isSilent_boxed_1299_, v___y_1293_, v___y_1294_, v___y_1295_, v___y_1296_);
lean_dec(v___y_1296_);
lean_dec_ref(v___y_1295_);
lean_dec(v___y_1294_);
lean_dec_ref(v___y_1293_);
lean_dec(v_ref_1289_);
return v_res_1300_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49(lean_object* v_msgData_1301_, uint8_t v_severity_1302_, uint8_t v_isSilent_1303_, lean_object* v___y_1304_, lean_object* v___y_1305_, lean_object* v___y_1306_, lean_object* v___y_1307_){
_start:
{
lean_object* v_ref_1309_; lean_object* v___x_1310_; 
v_ref_1309_ = lean_ctor_get(v___y_1306_, 2);
v___x_1310_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49_spec__51(v_ref_1309_, v_msgData_1301_, v_severity_1302_, v_isSilent_1303_, v___y_1304_, v___y_1305_, v___y_1306_, v___y_1307_);
return v___x_1310_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49___boxed(lean_object* v_msgData_1311_, lean_object* v_severity_1312_, lean_object* v_isSilent_1313_, lean_object* v___y_1314_, lean_object* v___y_1315_, lean_object* v___y_1316_, lean_object* v___y_1317_, lean_object* v___y_1318_){
_start:
{
uint8_t v_severity_boxed_1319_; uint8_t v_isSilent_boxed_1320_; lean_object* v_res_1321_; 
v_severity_boxed_1319_ = lean_unbox(v_severity_1312_);
v_isSilent_boxed_1320_ = lean_unbox(v_isSilent_1313_);
v_res_1321_ = l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49(v_msgData_1311_, v_severity_boxed_1319_, v_isSilent_boxed_1320_, v___y_1314_, v___y_1315_, v___y_1316_, v___y_1317_);
lean_dec(v___y_1317_);
lean_dec_ref(v___y_1316_);
lean_dec(v___y_1315_);
lean_dec_ref(v___y_1314_);
return v_res_1321_;
}
}
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46(lean_object* v_msgData_1322_, lean_object* v___y_1323_, lean_object* v___y_1324_, lean_object* v___y_1325_, lean_object* v___y_1326_){
_start:
{
uint8_t v___x_1328_; uint8_t v___x_1329_; lean_object* v___x_1330_; 
v___x_1328_ = 1;
v___x_1329_ = 0;
v___x_1330_ = l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49(v_msgData_1322_, v___x_1328_, v___x_1329_, v___y_1323_, v___y_1324_, v___y_1325_, v___y_1326_);
return v___x_1330_;
}
}
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46___boxed(lean_object* v_msgData_1331_, lean_object* v___y_1332_, lean_object* v___y_1333_, lean_object* v___y_1334_, lean_object* v___y_1335_, lean_object* v___y_1336_){
_start:
{
lean_object* v_res_1337_; 
v_res_1337_ = l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46(v_msgData_1331_, v___y_1332_, v___y_1333_, v___y_1334_, v___y_1335_);
lean_dec(v___y_1335_);
lean_dec_ref(v___y_1334_);
lean_dec(v___y_1333_);
lean_dec_ref(v___y_1332_);
return v_res_1337_;
}
}
static lean_object* _init_l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__1(void){
_start:
{
lean_object* v___x_1339_; lean_object* v___x_1340_; 
v___x_1339_ = ((lean_object*)(l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__0));
v___x_1340_ = l_Lean_stringToMessageData(v___x_1339_);
return v___x_1340_;
}
}
static lean_object* _init_l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__3(void){
_start:
{
lean_object* v___x_1342_; lean_object* v___x_1343_; 
v___x_1342_ = ((lean_object*)(l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__2));
v___x_1343_ = l_Lean_stringToMessageData(v___x_1342_);
return v___x_1343_;
}
}
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41(lean_object* v_id_1344_, lean_object* v___y_1345_, lean_object* v___y_1346_, lean_object* v___y_1347_, lean_object* v___y_1348_){
_start:
{
lean_object* v___x_1350_; lean_object* v_env_1351_; lean_object* v___x_1352_; lean_object* v___x_1353_; lean_object* v_a_1354_; lean_object* v___x_1356_; uint8_t v_isShared_1357_; uint8_t v_isSharedCheck_1374_; 
v___x_1350_ = lean_st_ref_get(v___y_1348_);
v_env_1351_ = lean_ctor_get(v___x_1350_, 0);
lean_inc_ref(v_env_1351_);
lean_dec(v___x_1350_);
v___x_1352_ = l_Lean_ResolveName_backward_privateInPublic_warn;
v___x_1353_ = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__45___redArg(v___x_1352_, v___y_1347_);
v_a_1354_ = lean_ctor_get(v___x_1353_, 0);
v_isSharedCheck_1374_ = !lean_is_exclusive(v___x_1353_);
if (v_isSharedCheck_1374_ == 0)
{
v___x_1356_ = v___x_1353_;
v_isShared_1357_ = v_isSharedCheck_1374_;
goto v_resetjp_1355_;
}
else
{
lean_inc(v_a_1354_);
lean_dec(v___x_1353_);
v___x_1356_ = lean_box(0);
v_isShared_1357_ = v_isSharedCheck_1374_;
goto v_resetjp_1355_;
}
v_resetjp_1355_:
{
uint8_t v_isExporting_1363_; 
v_isExporting_1363_ = lean_ctor_get_uint8(v_env_1351_, sizeof(void*)*13);
lean_dec_ref(v_env_1351_);
if (v_isExporting_1363_ == 0)
{
lean_dec(v_a_1354_);
lean_dec(v_id_1344_);
goto v___jp_1358_;
}
else
{
lean_object* v_val_1364_; uint8_t v___x_1365_; 
v_val_1364_ = lean_ctor_get(v_a_1354_, 0);
lean_inc(v_val_1364_);
lean_dec(v_a_1354_);
v___x_1365_ = l_Lean_isPrivateName(v_id_1344_);
if (v___x_1365_ == 0)
{
lean_dec(v_val_1364_);
lean_dec(v_id_1344_);
goto v___jp_1358_;
}
else
{
uint8_t v___x_1366_; 
v___x_1366_ = lean_unbox(v_val_1364_);
lean_dec(v_val_1364_);
if (v___x_1366_ == 0)
{
lean_dec(v_id_1344_);
goto v___jp_1358_;
}
else
{
lean_object* v___x_1367_; uint8_t v___x_1368_; lean_object* v___x_1369_; lean_object* v___x_1370_; lean_object* v___x_1371_; lean_object* v___x_1372_; lean_object* v___x_1373_; 
lean_del_object(v___x_1356_);
v___x_1367_ = lean_obj_once(&l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__1, &l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__1_once, _init_l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__1);
v___x_1368_ = 0;
v___x_1369_ = l_Lean_MessageData_ofConstName(v_id_1344_, v___x_1368_);
v___x_1370_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1370_, 0, v___x_1367_);
lean_ctor_set(v___x_1370_, 1, v___x_1369_);
v___x_1371_ = lean_obj_once(&l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__3, &l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__3_once, _init_l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__3);
v___x_1372_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1372_, 0, v___x_1370_);
lean_ctor_set(v___x_1372_, 1, v___x_1371_);
v___x_1373_ = l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46(v___x_1372_, v___y_1345_, v___y_1346_, v___y_1347_, v___y_1348_);
return v___x_1373_;
}
}
}
v___jp_1358_:
{
lean_object* v___x_1359_; lean_object* v___x_1361_; 
v___x_1359_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49_spec__51___closed__0));
if (v_isShared_1357_ == 0)
{
lean_ctor_set(v___x_1356_, 0, v___x_1359_);
v___x_1361_ = v___x_1356_;
goto v_reusejp_1360_;
}
else
{
lean_object* v_reuseFailAlloc_1362_; 
v_reuseFailAlloc_1362_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1362_, 0, v___x_1359_);
v___x_1361_ = v_reuseFailAlloc_1362_;
goto v_reusejp_1360_;
}
v_reusejp_1360_:
{
return v___x_1361_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___boxed(lean_object* v_id_1375_, lean_object* v___y_1376_, lean_object* v___y_1377_, lean_object* v___y_1378_, lean_object* v___y_1379_, lean_object* v___y_1380_){
_start:
{
lean_object* v_res_1381_; 
v_res_1381_ = l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41(v_id_1375_, v___y_1376_, v___y_1377_, v___y_1378_, v___y_1379_);
lean_dec(v___y_1379_);
lean_dec_ref(v___y_1378_);
lean_dec(v___y_1377_);
lean_dec_ref(v___y_1376_);
return v_res_1381_;
}
}
LEAN_EXPORT lean_object* l_List_find_x3f___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__40(lean_object* v_x_1382_){
_start:
{
if (!lean_is_scalar(v_x_1382_))
{
lean_object* v_head_1384_; lean_object* v_tail_1385_; lean_object* v_fst_1386_; uint8_t v___x_1387_; 
v_head_1384_ = lean_ctor_get(v_x_1382_, 0);
v_tail_1385_ = lean_ctor_get(v_x_1382_, 1);
v_fst_1386_ = lean_ctor_get(v_head_1384_, 0);
v___x_1387_ = l_Lean_isPrivateName(v_fst_1386_);
if (v___x_1387_ == 0)
{
v_x_1382_ = v_tail_1385_;
goto _start;
}
else
{
lean_object* v___x_1389_; 
lean_inc(v_head_1384_);
v___x_1389_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1389_, 0, v_head_1384_);
return v___x_1389_;
}
}
else
{
lean_object* v___x_1383_; 
v___x_1383_ = lean_box(0);
return v___x_1383_;
}
}
}
LEAN_EXPORT lean_object* l_List_find_x3f___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__40___boxed(lean_object* v_x_1390_){
_start:
{
lean_object* v_res_1391_; 
v_res_1391_ = l_List_find_x3f___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__40(v_x_1390_);
lean_dec(v_x_1390_);
return v_res_1391_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32(lean_object* v_id_1392_, uint8_t v_enableLog_1393_, lean_object* v___y_1394_, lean_object* v___y_1395_, lean_object* v___y_1396_, lean_object* v___y_1397_){
_start:
{
lean_object* v___x_1399_; lean_object* v_toCold_1400_; lean_object* v_env_1401_; lean_object* v_currNamespace_1402_; lean_object* v_openDecls_1403_; lean_object* v___x_1404_; lean_object* v_res_1405_; lean_object* v___x_1409_; 
v___x_1399_ = lean_st_ref_get(v___y_1397_);
v_toCold_1400_ = lean_ctor_get(v___y_1396_, 0);
v_env_1401_ = lean_ctor_get(v___x_1399_, 0);
lean_inc_ref(v_env_1401_);
lean_dec(v___x_1399_);
v_currNamespace_1402_ = lean_ctor_get(v_toCold_1400_, 4);
v_openDecls_1403_ = lean_ctor_get(v_toCold_1400_, 5);
v___x_1404_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1396_);
lean_inc(v_openDecls_1403_);
lean_inc(v_currNamespace_1402_);
v_res_1405_ = l_Lean_ResolveName_resolveGlobalName(v_env_1401_, v___x_1404_, v_currNamespace_1402_, v_openDecls_1403_, v_id_1392_);
lean_dec_ref(v___x_1404_);
lean_dec_ref(v_env_1401_);
v___x_1409_ = lean_st_ref_get(v___y_1397_);
if (v_enableLog_1393_ == 0)
{
lean_dec(v___x_1409_);
goto v___jp_1406_;
}
else
{
lean_object* v_env_1410_; uint8_t v_isExporting_1411_; 
v_env_1410_ = lean_ctor_get(v___x_1409_, 0);
lean_inc_ref(v_env_1410_);
lean_dec(v___x_1409_);
v_isExporting_1411_ = lean_ctor_get_uint8(v_env_1410_, sizeof(void*)*13);
lean_dec_ref(v_env_1410_);
if (v_isExporting_1411_ == 0)
{
goto v___jp_1406_;
}
else
{
lean_object* v___x_1412_; 
v___x_1412_ = l_List_find_x3f___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__40(v_res_1405_);
if (lean_obj_tag(v___x_1412_) == 1)
{
lean_object* v_val_1413_; lean_object* v_fst_1414_; lean_object* v___x_1415_; 
v_val_1413_ = lean_ctor_get(v___x_1412_, 0);
lean_inc(v_val_1413_);
lean_dec_ref_known(v___x_1412_, 1);
v_fst_1414_ = lean_ctor_get(v_val_1413_, 0);
lean_inc(v_fst_1414_);
lean_dec(v_val_1413_);
v___x_1415_ = l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41(v_fst_1414_, v___y_1394_, v___y_1395_, v___y_1396_, v___y_1397_);
if (lean_ptr_tag(v___x_1415_) == 0)
{
lean_object* v_a_1416_; lean_object* v___x_1418_; uint8_t v_isShared_1419_; uint8_t v_isSharedCheck_1424_; 
v_a_1416_ = lean_ctor_get(v___x_1415_, 0);
v_isSharedCheck_1424_ = !lean_is_exclusive(v___x_1415_);
if (v_isSharedCheck_1424_ == 0)
{
v___x_1418_ = v___x_1415_;
v_isShared_1419_ = v_isSharedCheck_1424_;
goto v_resetjp_1417_;
}
else
{
lean_inc(v_a_1416_);
lean_dec(v___x_1415_);
v___x_1418_ = lean_box(0);
v_isShared_1419_ = v_isSharedCheck_1424_;
goto v_resetjp_1417_;
}
v_resetjp_1417_:
{
if (!lean_is_scalar(v_a_1416_))
{
lean_dec_ref_known(v_a_1416_, 1);
lean_del_object(v___x_1418_);
goto v___jp_1406_;
}
else
{
lean_object* v___x_1420_; lean_object* v___x_1422_; 
lean_dec(v_res_1405_);
v___x_1420_ = lean_box(0);
if (v_isShared_1419_ == 0)
{
lean_ctor_set(v___x_1418_, 0, v___x_1420_);
v___x_1422_ = v___x_1418_;
goto v_reusejp_1421_;
}
else
{
lean_object* v_reuseFailAlloc_1423_; 
v_reuseFailAlloc_1423_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1423_, 0, v___x_1420_);
v___x_1422_ = v_reuseFailAlloc_1423_;
goto v_reusejp_1421_;
}
v_reusejp_1421_:
{
return v___x_1422_;
}
}
}
}
else
{
lean_object* v_a_1425_; lean_object* v___x_1427_; uint8_t v_isShared_1428_; uint8_t v_isSharedCheck_1432_; 
lean_dec(v_res_1405_);
v_a_1425_ = lean_ctor_get(v___x_1415_, 0);
v_isSharedCheck_1432_ = !lean_is_exclusive(v___x_1415_);
if (v_isSharedCheck_1432_ == 0)
{
v___x_1427_ = v___x_1415_;
v_isShared_1428_ = v_isSharedCheck_1432_;
goto v_resetjp_1426_;
}
else
{
lean_inc(v_a_1425_);
lean_dec(v___x_1415_);
v___x_1427_ = lean_box(0);
v_isShared_1428_ = v_isSharedCheck_1432_;
goto v_resetjp_1426_;
}
v_resetjp_1426_:
{
lean_object* v___x_1430_; 
if (v_isShared_1428_ == 0)
{
v___x_1430_ = v___x_1427_;
goto v_reusejp_1429_;
}
else
{
lean_object* v_reuseFailAlloc_1431_; 
v_reuseFailAlloc_1431_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1431_, 0, v_a_1425_);
v___x_1430_ = v_reuseFailAlloc_1431_;
goto v_reusejp_1429_;
}
v_reusejp_1429_:
{
return v___x_1430_;
}
}
}
}
else
{
lean_dec(v___x_1412_);
goto v___jp_1406_;
}
}
}
v___jp_1406_:
{
lean_object* v___x_1407_; lean_object* v___x_1408_; 
v___x_1407_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1407_, 0, v_res_1405_);
v___x_1408_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1408_, 0, v___x_1407_);
return v___x_1408_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32___boxed(lean_object* v_id_1433_, lean_object* v_enableLog_1434_, lean_object* v___y_1435_, lean_object* v___y_1436_, lean_object* v___y_1437_, lean_object* v___y_1438_, lean_object* v___y_1439_){
_start:
{
uint8_t v_enableLog_boxed_1440_; lean_object* v_res_1441_; 
v_enableLog_boxed_1440_ = lean_unbox(v_enableLog_1434_);
v_res_1441_ = l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32(v_id_1433_, v_enableLog_boxed_1440_, v___y_1435_, v___y_1436_, v___y_1437_, v___y_1438_);
lean_dec(v___y_1438_);
lean_dec_ref(v___y_1437_);
lean_dec(v___y_1436_);
lean_dec_ref(v___y_1435_);
return v_res_1441_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22___lam__0(lean_object* v___x_1442_, lean_object* v___y_1443_, lean_object* v___y_1444_, lean_object* v___y_1445_, lean_object* v___y_1446_){
_start:
{
lean_object* v___x_1448_; 
v___x_1448_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1448_, 0, v___x_1442_);
return v___x_1448_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22___lam__0___boxed(lean_object* v___x_1449_, lean_object* v___y_1450_, lean_object* v___y_1451_, lean_object* v___y_1452_, lean_object* v___y_1453_, lean_object* v___y_1454_){
_start:
{
lean_object* v_res_1455_; 
v_res_1455_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22___lam__0(v___x_1449_, v___y_1450_, v___y_1451_, v___y_1452_, v___y_1453_);
lean_dec(v___y_1453_);
lean_dec_ref(v___y_1452_);
lean_dec(v___y_1451_);
lean_dec_ref(v___y_1450_);
return v_res_1455_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25(lean_object* v_n_u2080_1460_, lean_object* v_filter_1461_, lean_object* v_view_x3f_1462_, lean_object* v_n_1463_, lean_object* v___y_1464_, lean_object* v___y_1465_, lean_object* v___y_1466_, lean_object* v___y_1467_){
_start:
{
lean_object* v___y_1473_; lean_object* v___y_1474_; lean_object* v___y_1505_; lean_object* v___y_1506_; lean_object* v___y_1539_; 
if (lean_obj_tag(v_view_x3f_1462_) == 1)
{
lean_object* v_val_1566_; lean_object* v_imported_1567_; lean_object* v_ctx_1568_; lean_object* v_scopes_1569_; lean_object* v___x_1571_; uint8_t v_isShared_1572_; uint8_t v_isSharedCheck_1577_; 
v_val_1566_ = lean_ctor_get(v_view_x3f_1462_, 0);
lean_inc(v_val_1566_);
lean_dec_ref_known(v_view_x3f_1462_, 1);
v_imported_1567_ = lean_ctor_get(v_val_1566_, 1);
v_ctx_1568_ = lean_ctor_get(v_val_1566_, 2);
v_scopes_1569_ = lean_ctor_get(v_val_1566_, 3);
v_isSharedCheck_1577_ = !lean_is_exclusive(v_val_1566_);
if (v_isSharedCheck_1577_ == 0)
{
lean_object* v_unused_1578_; 
v_unused_1578_ = lean_ctor_get(v_val_1566_, 0);
lean_dec(v_unused_1578_);
v___x_1571_ = v_val_1566_;
v_isShared_1572_ = v_isSharedCheck_1577_;
goto v_resetjp_1570_;
}
else
{
lean_inc(v_scopes_1569_);
lean_inc(v_ctx_1568_);
lean_inc(v_imported_1567_);
lean_dec(v_val_1566_);
v___x_1571_ = lean_box(0);
v_isShared_1572_ = v_isSharedCheck_1577_;
goto v_resetjp_1570_;
}
v_resetjp_1570_:
{
lean_object* v___x_1574_; 
if (v_isShared_1572_ == 0)
{
lean_ctor_set(v___x_1571_, 0, v_n_1463_);
v___x_1574_ = v___x_1571_;
goto v_reusejp_1573_;
}
else
{
lean_object* v_reuseFailAlloc_1576_; 
v_reuseFailAlloc_1576_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1576_, 0, v_n_1463_);
lean_ctor_set(v_reuseFailAlloc_1576_, 1, v_imported_1567_);
lean_ctor_set(v_reuseFailAlloc_1576_, 2, v_ctx_1568_);
lean_ctor_set(v_reuseFailAlloc_1576_, 3, v_scopes_1569_);
v___x_1574_ = v_reuseFailAlloc_1576_;
goto v_reusejp_1573_;
}
v_reusejp_1573_:
{
lean_object* v___x_1575_; 
v___x_1575_ = l_Lean_MacroScopesView_review(v___x_1574_);
v___y_1539_ = v___x_1575_;
goto v___jp_1538_;
}
}
}
else
{
lean_dec(v_view_x3f_1462_);
v___y_1539_ = v_n_1463_;
goto v___jp_1538_;
}
v___jp_1469_:
{
lean_object* v___x_1470_; lean_object* v___x_1471_; 
v___x_1470_ = lean_box(0);
v___x_1471_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1471_, 0, v___x_1470_);
return v___x_1471_;
}
v___jp_1472_:
{
lean_object* v___x_1475_; 
lean_inc_ref(v___y_1474_);
lean_inc(v___y_1467_);
lean_inc_ref(v___y_1466_);
lean_inc(v___y_1465_);
lean_inc_ref(v___y_1464_);
v___x_1475_ = lean_apply_5(v___y_1474_, v___y_1464_, v___y_1465_, v___y_1466_, v___y_1467_, lean_box(0));
if (lean_ptr_tag(v___x_1475_) == 0)
{
lean_object* v_a_1476_; lean_object* v___x_1478_; uint8_t v_isShared_1479_; uint8_t v_isSharedCheck_1495_; 
v_a_1476_ = lean_ctor_get(v___x_1475_, 0);
v_isSharedCheck_1495_ = !lean_is_exclusive(v___x_1475_);
if (v_isSharedCheck_1495_ == 0)
{
v___x_1478_ = v___x_1475_;
v_isShared_1479_ = v_isSharedCheck_1495_;
goto v_resetjp_1477_;
}
else
{
lean_inc(v_a_1476_);
lean_dec(v___x_1475_);
v___x_1478_ = lean_box(0);
v_isShared_1479_ = v_isSharedCheck_1495_;
goto v_resetjp_1477_;
}
v_resetjp_1477_:
{
if (!lean_is_scalar(v_a_1476_))
{
lean_object* v___x_1485_; uint8_t v_isShared_1486_; uint8_t v_isSharedCheck_1493_; 
v_isSharedCheck_1493_ = !lean_is_exclusive(v_a_1476_);
if (v_isSharedCheck_1493_ == 0)
{
lean_object* v_unused_1494_; 
v_unused_1494_ = lean_ctor_get(v_a_1476_, 0);
lean_dec(v_unused_1494_);
v___x_1485_ = v_a_1476_;
v_isShared_1486_ = v_isSharedCheck_1493_;
goto v_resetjp_1484_;
}
else
{
lean_dec(v_a_1476_);
v___x_1485_ = lean_box(0);
v_isShared_1486_ = v_isSharedCheck_1493_;
goto v_resetjp_1484_;
}
v_resetjp_1484_:
{
lean_object* v___x_1488_; 
if (v_isShared_1486_ == 0)
{
lean_ctor_set(v___x_1485_, 0, v___y_1473_);
v___x_1488_ = v___x_1485_;
goto v_reusejp_1487_;
}
else
{
lean_object* v_reuseFailAlloc_1492_; 
v_reuseFailAlloc_1492_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1492_, 0, v___y_1473_);
v___x_1488_ = v_reuseFailAlloc_1492_;
goto v_reusejp_1487_;
}
v_reusejp_1487_:
{
lean_object* v___x_1490_; 
if (v_isShared_1479_ == 0)
{
lean_ctor_set(v___x_1478_, 0, v___x_1488_);
v___x_1490_ = v___x_1478_;
goto v_reusejp_1489_;
}
else
{
lean_object* v_reuseFailAlloc_1491_; 
v_reuseFailAlloc_1491_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1491_, 0, v___x_1488_);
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
else
{
lean_object* v___x_1480_; lean_object* v___x_1482_; 
lean_dec(v___y_1473_);
v___x_1480_ = lean_box(0);
if (v_isShared_1479_ == 0)
{
lean_ctor_set(v___x_1478_, 0, v___x_1480_);
v___x_1482_ = v___x_1478_;
goto v_reusejp_1481_;
}
else
{
lean_object* v_reuseFailAlloc_1483_; 
v_reuseFailAlloc_1483_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1483_, 0, v___x_1480_);
v___x_1482_ = v_reuseFailAlloc_1483_;
goto v_reusejp_1481_;
}
v_reusejp_1481_:
{
return v___x_1482_;
}
}
}
}
else
{
lean_object* v_a_1496_; lean_object* v___x_1498_; uint8_t v_isShared_1499_; uint8_t v_isSharedCheck_1503_; 
lean_dec(v___y_1473_);
v_a_1496_ = lean_ctor_get(v___x_1475_, 0);
v_isSharedCheck_1503_ = !lean_is_exclusive(v___x_1475_);
if (v_isSharedCheck_1503_ == 0)
{
v___x_1498_ = v___x_1475_;
v_isShared_1499_ = v_isSharedCheck_1503_;
goto v_resetjp_1497_;
}
else
{
lean_inc(v_a_1496_);
lean_dec(v___x_1475_);
v___x_1498_ = lean_box(0);
v_isShared_1499_ = v_isSharedCheck_1503_;
goto v_resetjp_1497_;
}
v_resetjp_1497_:
{
lean_object* v___x_1501_; 
if (v_isShared_1499_ == 0)
{
v___x_1501_ = v___x_1498_;
goto v_reusejp_1500_;
}
else
{
lean_object* v_reuseFailAlloc_1502_; 
v_reuseFailAlloc_1502_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1502_, 0, v_a_1496_);
v___x_1501_ = v_reuseFailAlloc_1502_;
goto v_reusejp_1500_;
}
v_reusejp_1500_:
{
return v___x_1501_;
}
}
}
}
v___jp_1504_:
{
lean_object* v___x_1507_; 
lean_inc_ref(v___y_1506_);
lean_inc(v___y_1467_);
lean_inc_ref(v___y_1466_);
lean_inc(v___y_1465_);
lean_inc_ref(v___y_1464_);
v___x_1507_ = lean_apply_5(v___y_1506_, v___y_1464_, v___y_1465_, v___y_1466_, v___y_1467_, lean_box(0));
if (lean_ptr_tag(v___x_1507_) == 0)
{
lean_object* v_a_1508_; lean_object* v___x_1510_; uint8_t v_isShared_1511_; uint8_t v_isSharedCheck_1529_; 
v_a_1508_ = lean_ctor_get(v___x_1507_, 0);
v_isSharedCheck_1529_ = !lean_is_exclusive(v___x_1507_);
if (v_isSharedCheck_1529_ == 0)
{
v___x_1510_ = v___x_1507_;
v_isShared_1511_ = v_isSharedCheck_1529_;
goto v_resetjp_1509_;
}
else
{
lean_inc(v_a_1508_);
lean_dec(v___x_1507_);
v___x_1510_ = lean_box(0);
v_isShared_1511_ = v_isSharedCheck_1529_;
goto v_resetjp_1509_;
}
v_resetjp_1509_:
{
if (!lean_is_scalar(v_a_1508_))
{
lean_object* v___x_1516_; 
lean_dec_ref_known(v_a_1508_, 1);
lean_del_object(v___x_1510_);
lean_inc(v___y_1467_);
lean_inc_ref(v___y_1466_);
lean_inc(v___y_1465_);
lean_inc_ref(v___y_1464_);
lean_inc(v___y_1505_);
v___x_1516_ = lean_apply_6(v_filter_1461_, v___y_1505_, v___y_1464_, v___y_1465_, v___y_1466_, v___y_1467_, lean_box(0));
if (lean_ptr_tag(v___x_1516_) == 0)
{
lean_object* v_a_1517_; uint8_t v___x_1518_; 
v_a_1517_ = lean_ctor_get(v___x_1516_, 0);
lean_inc(v_a_1517_);
lean_dec_ref_known(v___x_1516_, 1);
v___x_1518_ = lean_unbox(v_a_1517_);
lean_dec(v_a_1517_);
if (v___x_1518_ == 0)
{
lean_object* v___f_1519_; 
v___f_1519_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25___closed__0));
v___y_1473_ = v___y_1505_;
v___y_1474_ = v___f_1519_;
goto v___jp_1472_;
}
else
{
lean_object* v___f_1520_; 
v___f_1520_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25___closed__1));
v___y_1473_ = v___y_1505_;
v___y_1474_ = v___f_1520_;
goto v___jp_1472_;
}
}
else
{
lean_object* v_a_1521_; lean_object* v___x_1523_; uint8_t v_isShared_1524_; uint8_t v_isSharedCheck_1528_; 
lean_dec(v___y_1505_);
v_a_1521_ = lean_ctor_get(v___x_1516_, 0);
v_isSharedCheck_1528_ = !lean_is_exclusive(v___x_1516_);
if (v_isSharedCheck_1528_ == 0)
{
v___x_1523_ = v___x_1516_;
v_isShared_1524_ = v_isSharedCheck_1528_;
goto v_resetjp_1522_;
}
else
{
lean_inc(v_a_1521_);
lean_dec(v___x_1516_);
v___x_1523_ = lean_box(0);
v_isShared_1524_ = v_isSharedCheck_1528_;
goto v_resetjp_1522_;
}
v_resetjp_1522_:
{
lean_object* v___x_1526_; 
if (v_isShared_1524_ == 0)
{
v___x_1526_ = v___x_1523_;
goto v_reusejp_1525_;
}
else
{
lean_object* v_reuseFailAlloc_1527_; 
v_reuseFailAlloc_1527_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1527_, 0, v_a_1521_);
v___x_1526_ = v_reuseFailAlloc_1527_;
goto v_reusejp_1525_;
}
v_reusejp_1525_:
{
return v___x_1526_;
}
}
}
}
else
{
lean_object* v___x_1512_; lean_object* v___x_1514_; 
lean_dec(v___y_1505_);
lean_dec_ref(v_filter_1461_);
v___x_1512_ = lean_box(0);
if (v_isShared_1511_ == 0)
{
lean_ctor_set(v___x_1510_, 0, v___x_1512_);
v___x_1514_ = v___x_1510_;
goto v_reusejp_1513_;
}
else
{
lean_object* v_reuseFailAlloc_1515_; 
v_reuseFailAlloc_1515_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1515_, 0, v___x_1512_);
v___x_1514_ = v_reuseFailAlloc_1515_;
goto v_reusejp_1513_;
}
v_reusejp_1513_:
{
return v___x_1514_;
}
}
}
}
else
{
lean_object* v_a_1530_; lean_object* v___x_1532_; uint8_t v_isShared_1533_; uint8_t v_isSharedCheck_1537_; 
lean_dec(v___y_1505_);
lean_dec_ref(v_filter_1461_);
v_a_1530_ = lean_ctor_get(v___x_1507_, 0);
v_isSharedCheck_1537_ = !lean_is_exclusive(v___x_1507_);
if (v_isSharedCheck_1537_ == 0)
{
v___x_1532_ = v___x_1507_;
v_isShared_1533_ = v_isSharedCheck_1537_;
goto v_resetjp_1531_;
}
else
{
lean_inc(v_a_1530_);
lean_dec(v___x_1507_);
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
v___jp_1538_:
{
uint8_t v___x_1540_; lean_object* v___x_1541_; 
v___x_1540_ = 0;
lean_inc(v___y_1539_);
v___x_1541_ = l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32(v___y_1539_, v___x_1540_, v___y_1464_, v___y_1465_, v___y_1466_, v___y_1467_);
if (lean_ptr_tag(v___x_1541_) == 0)
{
lean_object* v_a_1542_; lean_object* v___x_1544_; uint8_t v_isShared_1545_; uint8_t v_isSharedCheck_1557_; 
v_a_1542_ = lean_ctor_get(v___x_1541_, 0);
v_isSharedCheck_1557_ = !lean_is_exclusive(v___x_1541_);
if (v_isSharedCheck_1557_ == 0)
{
v___x_1544_ = v___x_1541_;
v_isShared_1545_ = v_isSharedCheck_1557_;
goto v_resetjp_1543_;
}
else
{
lean_inc(v_a_1542_);
lean_dec(v___x_1541_);
v___x_1544_ = lean_box(0);
v_isShared_1545_ = v_isSharedCheck_1557_;
goto v_resetjp_1543_;
}
v_resetjp_1543_:
{
if (!lean_is_scalar(v_a_1542_))
{
lean_object* v_val_1550_; 
lean_del_object(v___x_1544_);
v_val_1550_ = lean_ctor_get(v_a_1542_, 0);
lean_inc(v_val_1550_);
lean_dec_ref_known(v_a_1542_, 1);
if (lean_obj_tag(v_val_1550_) == 1)
{
lean_object* v_head_1551_; lean_object* v_tail_1552_; 
v_head_1551_ = lean_ctor_get(v_val_1550_, 0);
lean_inc(v_head_1551_);
v_tail_1552_ = lean_ctor_get(v_val_1550_, 1);
lean_inc(v_tail_1552_);
lean_dec_ref_known(v_val_1550_, 2);
if (lean_obj_tag(v_tail_1552_) == 0)
{
lean_object* v_fst_1553_; uint8_t v___x_1554_; 
v_fst_1553_ = lean_ctor_get(v_head_1551_, 0);
lean_inc(v_fst_1553_);
lean_dec(v_head_1551_);
v___x_1554_ = lean_name_eq(v_fst_1553_, v_n_u2080_1460_);
lean_dec(v_fst_1553_);
if (v___x_1554_ == 0)
{
lean_object* v___f_1555_; 
v___f_1555_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25___closed__0));
v___y_1505_ = v___y_1539_;
v___y_1506_ = v___f_1555_;
goto v___jp_1504_;
}
else
{
lean_object* v___f_1556_; 
v___f_1556_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25___closed__1));
v___y_1505_ = v___y_1539_;
v___y_1506_ = v___f_1556_;
goto v___jp_1504_;
}
}
else
{
lean_dec(v_tail_1552_);
lean_dec(v_head_1551_);
lean_dec(v___y_1539_);
lean_dec_ref(v_filter_1461_);
goto v___jp_1469_;
}
}
else
{
lean_dec(v_val_1550_);
lean_dec(v___y_1539_);
lean_dec_ref(v_filter_1461_);
goto v___jp_1469_;
}
}
else
{
lean_object* v___x_1546_; lean_object* v___x_1548_; 
lean_dec(v___y_1539_);
lean_dec_ref(v_filter_1461_);
v___x_1546_ = lean_box(0);
if (v_isShared_1545_ == 0)
{
lean_ctor_set(v___x_1544_, 0, v___x_1546_);
v___x_1548_ = v___x_1544_;
goto v_reusejp_1547_;
}
else
{
lean_object* v_reuseFailAlloc_1549_; 
v_reuseFailAlloc_1549_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1549_, 0, v___x_1546_);
v___x_1548_ = v_reuseFailAlloc_1549_;
goto v_reusejp_1547_;
}
v_reusejp_1547_:
{
return v___x_1548_;
}
}
}
}
else
{
lean_object* v_a_1558_; lean_object* v___x_1560_; uint8_t v_isShared_1561_; uint8_t v_isSharedCheck_1565_; 
lean_dec(v___y_1539_);
lean_dec_ref(v_filter_1461_);
v_a_1558_ = lean_ctor_get(v___x_1541_, 0);
v_isSharedCheck_1565_ = !lean_is_exclusive(v___x_1541_);
if (v_isSharedCheck_1565_ == 0)
{
v___x_1560_ = v___x_1541_;
v_isShared_1561_ = v_isSharedCheck_1565_;
goto v_resetjp_1559_;
}
else
{
lean_inc(v_a_1558_);
lean_dec(v___x_1541_);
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
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25___boxed(lean_object* v_n_u2080_1579_, lean_object* v_filter_1580_, lean_object* v_view_x3f_1581_, lean_object* v_n_1582_, lean_object* v___y_1583_, lean_object* v___y_1584_, lean_object* v___y_1585_, lean_object* v___y_1586_, lean_object* v___y_1587_){
_start:
{
lean_object* v_res_1588_; 
v_res_1588_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25(v_n_u2080_1579_, v_filter_1580_, v_view_x3f_1581_, v_n_1582_, v___y_1583_, v___y_1584_, v___y_1585_, v___y_1586_);
lean_dec(v___y_1586_);
lean_dec_ref(v___y_1585_);
lean_dec(v___y_1584_);
lean_dec_ref(v___y_1583_);
lean_dec(v_n_u2080_1579_);
return v_res_1588_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22_spec__28___redArg(lean_object* v_n_u2080_1589_, lean_object* v_filter_1590_, lean_object* v_view_x3f_1591_, lean_object* v_a_1592_, lean_object* v_b_1593_, lean_object* v___y_1594_, lean_object* v___y_1595_, lean_object* v___y_1596_, lean_object* v___y_1597_){
_start:
{
lean_object* v___x_1599_; lean_object* v_it_1601_; lean_object* v_out_1602_; lean_object* v___x_1642_; 
v___x_1599_ = lean_box(0);
v___x_1642_ = lean_box(0);
switch(lean_obj_tag(v_a_1592_))
{
case 0:
{
lean_object* v___x_1643_; lean_object* v___x_1644_; 
lean_dec(v_view_x3f_1591_);
lean_dec_ref(v_filter_1590_);
v___x_1643_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1643_, 0, v_b_1593_);
v___x_1644_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1644_, 0, v___x_1643_);
return v___x_1644_;
}
case 1:
{
lean_object* v_pre_1645_; lean_object* v_str_1646_; lean_object* v___x_1647_; 
v_pre_1645_ = lean_ctor_get(v_a_1592_, 0);
lean_inc(v_pre_1645_);
v_str_1646_ = lean_ctor_get(v_a_1592_, 1);
lean_inc_ref(v_str_1646_);
lean_dec_ref_known(v_a_1592_, 2);
v___x_1647_ = l_Lean_Name_str___override(v___x_1642_, v_str_1646_);
v_it_1601_ = v_pre_1645_;
v_out_1602_ = v___x_1647_;
goto v___jp_1600_;
}
default: 
{
lean_object* v_pre_1648_; lean_object* v_i_1649_; lean_object* v___x_1650_; 
v_pre_1648_ = lean_ctor_get(v_a_1592_, 0);
lean_inc(v_pre_1648_);
v_i_1649_ = lean_ctor_get(v_a_1592_, 1);
lean_inc(v_i_1649_);
lean_dec_ref_known(v_a_1592_, 2);
v___x_1650_ = l_Lean_Name_num___override(v___x_1642_, v_i_1649_);
v_it_1601_ = v_pre_1648_;
v_out_1602_ = v___x_1650_;
goto v___jp_1600_;
}
}
v___jp_1600_:
{
lean_object* v_snd_1603_; lean_object* v___x_1605_; uint8_t v_isShared_1606_; uint8_t v_isSharedCheck_1640_; 
v_snd_1603_ = lean_ctor_get(v_b_1593_, 1);
v_isSharedCheck_1640_ = !lean_is_exclusive(v_b_1593_);
if (v_isSharedCheck_1640_ == 0)
{
lean_object* v_unused_1641_; 
v_unused_1641_ = lean_ctor_get(v_b_1593_, 0);
lean_dec(v_unused_1641_);
v___x_1605_ = v_b_1593_;
v_isShared_1606_ = v_isSharedCheck_1640_;
goto v_resetjp_1604_;
}
else
{
lean_inc(v_snd_1603_);
lean_dec(v_b_1593_);
v___x_1605_ = lean_box(0);
v_isShared_1606_ = v_isSharedCheck_1640_;
goto v_resetjp_1604_;
}
v_resetjp_1604_:
{
lean_object* v___x_1607_; lean_object* v___x_1608_; 
v___x_1607_ = l_Lean_Name_appendCore(v_out_1602_, v_snd_1603_);
lean_dec(v_out_1602_);
lean_inc(v___x_1607_);
lean_inc(v_view_x3f_1591_);
lean_inc_ref(v_filter_1590_);
v___x_1608_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25(v_n_u2080_1589_, v_filter_1590_, v_view_x3f_1591_, v___x_1607_, v___y_1594_, v___y_1595_, v___y_1596_, v___y_1597_);
if (lean_ptr_tag(v___x_1608_) == 0)
{
lean_object* v_a_1609_; lean_object* v___x_1611_; uint8_t v_isShared_1612_; uint8_t v_isSharedCheck_1631_; 
v_a_1609_ = lean_ctor_get(v___x_1608_, 0);
v_isSharedCheck_1631_ = !lean_is_exclusive(v___x_1608_);
if (v_isSharedCheck_1631_ == 0)
{
v___x_1611_ = v___x_1608_;
v_isShared_1612_ = v_isSharedCheck_1631_;
goto v_resetjp_1610_;
}
else
{
lean_inc(v_a_1609_);
lean_dec(v___x_1608_);
v___x_1611_ = lean_box(0);
v_isShared_1612_ = v_isSharedCheck_1631_;
goto v_resetjp_1610_;
}
v_resetjp_1610_:
{
if (!lean_is_scalar(v_a_1609_))
{
lean_object* v___x_1618_; 
lean_dec(v_it_1601_);
lean_dec(v_view_x3f_1591_);
lean_dec_ref(v_filter_1590_);
lean_inc_ref(v_a_1609_);
if (v_isShared_1606_ == 0)
{
lean_ctor_set(v___x_1605_, 1, v___x_1607_);
lean_ctor_set(v___x_1605_, 0, v_a_1609_);
v___x_1618_ = v___x_1605_;
goto v_reusejp_1617_;
}
else
{
lean_object* v_reuseFailAlloc_1630_; 
v_reuseFailAlloc_1630_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1630_, 0, v_a_1609_);
lean_ctor_set(v_reuseFailAlloc_1630_, 1, v___x_1607_);
v___x_1618_ = v_reuseFailAlloc_1630_;
goto v_reusejp_1617_;
}
v_reusejp_1617_:
{
lean_object* v___x_1620_; uint8_t v_isShared_1621_; uint8_t v_isSharedCheck_1628_; 
v_isSharedCheck_1628_ = !lean_is_exclusive(v_a_1609_);
if (v_isSharedCheck_1628_ == 0)
{
lean_object* v_unused_1629_; 
v_unused_1629_ = lean_ctor_get(v_a_1609_, 0);
lean_dec(v_unused_1629_);
v___x_1620_ = v_a_1609_;
v_isShared_1621_ = v_isSharedCheck_1628_;
goto v_resetjp_1619_;
}
else
{
lean_dec(v_a_1609_);
v___x_1620_ = lean_box(0);
v_isShared_1621_ = v_isSharedCheck_1628_;
goto v_resetjp_1619_;
}
v_resetjp_1619_:
{
lean_object* v___x_1623_; 
if (v_isShared_1621_ == 0)
{
lean_ctor_set(v___x_1620_, 0, v___x_1618_);
v___x_1623_ = v___x_1620_;
goto v_reusejp_1622_;
}
else
{
lean_object* v_reuseFailAlloc_1627_; 
v_reuseFailAlloc_1627_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1627_, 0, v___x_1618_);
v___x_1623_ = v_reuseFailAlloc_1627_;
goto v_reusejp_1622_;
}
v_reusejp_1622_:
{
lean_object* v___x_1625_; 
if (v_isShared_1612_ == 0)
{
lean_ctor_set(v___x_1611_, 0, v___x_1623_);
v___x_1625_ = v___x_1611_;
goto v_reusejp_1624_;
}
else
{
lean_object* v_reuseFailAlloc_1626_; 
v_reuseFailAlloc_1626_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1626_, 0, v___x_1623_);
v___x_1625_ = v_reuseFailAlloc_1626_;
goto v_reusejp_1624_;
}
v_reusejp_1624_:
{
return v___x_1625_;
}
}
}
}
}
else
{
lean_object* v___x_1614_; 
lean_del_object(v___x_1611_);
if (v_isShared_1606_ == 0)
{
lean_ctor_set(v___x_1605_, 1, v___x_1607_);
lean_ctor_set(v___x_1605_, 0, v___x_1599_);
v___x_1614_ = v___x_1605_;
goto v_reusejp_1613_;
}
else
{
lean_object* v_reuseFailAlloc_1616_; 
v_reuseFailAlloc_1616_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1616_, 0, v___x_1599_);
lean_ctor_set(v_reuseFailAlloc_1616_, 1, v___x_1607_);
v___x_1614_ = v_reuseFailAlloc_1616_;
goto v_reusejp_1613_;
}
v_reusejp_1613_:
{
v_a_1592_ = v_it_1601_;
v_b_1593_ = v___x_1614_;
goto _start;
}
}
}
}
else
{
lean_object* v_a_1632_; lean_object* v___x_1634_; uint8_t v_isShared_1635_; uint8_t v_isSharedCheck_1639_; 
lean_dec(v___x_1607_);
lean_del_object(v___x_1605_);
lean_dec(v_it_1601_);
lean_dec(v_view_x3f_1591_);
lean_dec_ref(v_filter_1590_);
v_a_1632_ = lean_ctor_get(v___x_1608_, 0);
v_isSharedCheck_1639_ = !lean_is_exclusive(v___x_1608_);
if (v_isSharedCheck_1639_ == 0)
{
v___x_1634_ = v___x_1608_;
v_isShared_1635_ = v_isSharedCheck_1639_;
goto v_resetjp_1633_;
}
else
{
lean_inc(v_a_1632_);
lean_dec(v___x_1608_);
v___x_1634_ = lean_box(0);
v_isShared_1635_ = v_isSharedCheck_1639_;
goto v_resetjp_1633_;
}
v_resetjp_1633_:
{
lean_object* v___x_1637_; 
if (v_isShared_1635_ == 0)
{
v___x_1637_ = v___x_1634_;
goto v_reusejp_1636_;
}
else
{
lean_object* v_reuseFailAlloc_1638_; 
v_reuseFailAlloc_1638_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1638_, 0, v_a_1632_);
v___x_1637_ = v_reuseFailAlloc_1638_;
goto v_reusejp_1636_;
}
v_reusejp_1636_:
{
return v___x_1637_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22_spec__28___redArg___boxed(lean_object* v_n_u2080_1651_, lean_object* v_filter_1652_, lean_object* v_view_x3f_1653_, lean_object* v_a_1654_, lean_object* v_b_1655_, lean_object* v___y_1656_, lean_object* v___y_1657_, lean_object* v___y_1658_, lean_object* v___y_1659_, lean_object* v___y_1660_){
_start:
{
lean_object* v_res_1661_; 
v_res_1661_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22_spec__28___redArg(v_n_u2080_1651_, v_filter_1652_, v_view_x3f_1653_, v_a_1654_, v_b_1655_, v___y_1656_, v___y_1657_, v___y_1658_, v___y_1659_);
lean_dec(v___y_1659_);
lean_dec_ref(v___y_1658_);
lean_dec(v___y_1657_);
lean_dec_ref(v___y_1656_);
lean_dec(v_n_u2080_1651_);
return v_res_1661_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22(lean_object* v_n_u2080_1665_, lean_object* v_filter_1666_, lean_object* v_view_x3f_1667_, lean_object* v_n_1668_, lean_object* v___y_1669_, lean_object* v___y_1670_, lean_object* v___y_1671_, lean_object* v___y_1672_){
_start:
{
lean_object* v___y_1675_; uint8_t v___x_1720_; 
v___x_1720_ = l_Lean_Name_hasMacroScopes(v_n_1668_);
if (v___x_1720_ == 0)
{
lean_object* v___f_1721_; 
v___f_1721_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25___closed__1));
v___y_1675_ = v___f_1721_;
goto v___jp_1674_;
}
else
{
lean_object* v___f_1722_; 
v___f_1722_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25___closed__0));
v___y_1675_ = v___f_1722_;
goto v___jp_1674_;
}
v___jp_1674_:
{
lean_object* v___x_1676_; 
lean_inc_ref(v___y_1675_);
lean_inc(v___y_1672_);
lean_inc_ref(v___y_1671_);
lean_inc(v___y_1670_);
lean_inc_ref(v___y_1669_);
v___x_1676_ = lean_apply_5(v___y_1675_, v___y_1669_, v___y_1670_, v___y_1671_, v___y_1672_, lean_box(0));
if (lean_ptr_tag(v___x_1676_) == 0)
{
lean_object* v_a_1677_; lean_object* v___x_1679_; uint8_t v_isShared_1680_; uint8_t v_isSharedCheck_1711_; 
v_a_1677_ = lean_ctor_get(v___x_1676_, 0);
v_isSharedCheck_1711_ = !lean_is_exclusive(v___x_1676_);
if (v_isSharedCheck_1711_ == 0)
{
v___x_1679_ = v___x_1676_;
v_isShared_1680_ = v_isSharedCheck_1711_;
goto v_resetjp_1678_;
}
else
{
lean_inc(v_a_1677_);
lean_dec(v___x_1676_);
v___x_1679_ = lean_box(0);
v_isShared_1680_ = v_isSharedCheck_1711_;
goto v_resetjp_1678_;
}
v_resetjp_1678_:
{
if (!lean_is_scalar(v_a_1677_))
{
lean_object* v___x_1685_; lean_object* v___x_1686_; lean_object* v___x_1687_; lean_object* v___x_1688_; lean_object* v___x_1689_; 
lean_dec_ref_known(v_a_1677_, 1);
lean_del_object(v___x_1679_);
v___x_1685_ = l_Lean_privateToUserName(v_n_1668_);
v___x_1686_ = l_Lean_Name_revIter(v___x_1685_);
lean_dec(v___x_1685_);
v___x_1687_ = lean_box(0);
v___x_1688_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22___closed__0));
v___x_1689_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22_spec__28___redArg(v_n_u2080_1665_, v_filter_1666_, v_view_x3f_1667_, v___x_1686_, v___x_1688_, v___y_1669_, v___y_1670_, v___y_1671_, v___y_1672_);
if (lean_ptr_tag(v___x_1689_) == 0)
{
lean_object* v_a_1690_; lean_object* v___x_1692_; uint8_t v_isShared_1693_; uint8_t v_isSharedCheck_1702_; 
v_a_1690_ = lean_ctor_get(v___x_1689_, 0);
v_isSharedCheck_1702_ = !lean_is_exclusive(v___x_1689_);
if (v_isSharedCheck_1702_ == 0)
{
v___x_1692_ = v___x_1689_;
v_isShared_1693_ = v_isSharedCheck_1702_;
goto v_resetjp_1691_;
}
else
{
lean_inc(v_a_1690_);
lean_dec(v___x_1689_);
v___x_1692_ = lean_box(0);
v_isShared_1693_ = v_isSharedCheck_1702_;
goto v_resetjp_1691_;
}
v_resetjp_1691_:
{
if (!lean_is_scalar(v_a_1690_))
{
lean_object* v_val_1697_; lean_object* v_fst_1698_; lean_object* v___x_1700_; 
v_val_1697_ = lean_ctor_get(v_a_1690_, 0);
lean_inc(v_val_1697_);
lean_dec_ref_known(v_a_1690_, 1);
v_fst_1698_ = lean_ctor_get(v_val_1697_, 0);
lean_inc(v_fst_1698_);
lean_dec(v_val_1697_);
if (v_isShared_1693_ == 0)
{
lean_ctor_set(v___x_1692_, 0, v_fst_1698_);
v___x_1700_ = v___x_1692_;
goto v_reusejp_1699_;
}
else
{
lean_object* v_reuseFailAlloc_1701_; 
v_reuseFailAlloc_1701_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1701_, 0, v_fst_1698_);
v___x_1700_ = v_reuseFailAlloc_1701_;
goto v_reusejp_1699_;
}
v_reusejp_1699_:
{
return v___x_1700_;
}
}
else
{
lean_object* v___x_1695_; 
if (v_isShared_1693_ == 0)
{
lean_ctor_set(v___x_1692_, 0, v___x_1687_);
v___x_1695_ = v___x_1692_;
goto v_reusejp_1694_;
}
else
{
lean_object* v_reuseFailAlloc_1696_; 
v_reuseFailAlloc_1696_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1696_, 0, v___x_1687_);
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
else
{
lean_object* v_a_1703_; lean_object* v___x_1705_; uint8_t v_isShared_1706_; uint8_t v_isSharedCheck_1710_; 
v_a_1703_ = lean_ctor_get(v___x_1689_, 0);
v_isSharedCheck_1710_ = !lean_is_exclusive(v___x_1689_);
if (v_isSharedCheck_1710_ == 0)
{
v___x_1705_ = v___x_1689_;
v_isShared_1706_ = v_isSharedCheck_1710_;
goto v_resetjp_1704_;
}
else
{
lean_inc(v_a_1703_);
lean_dec(v___x_1689_);
v___x_1705_ = lean_box(0);
v_isShared_1706_ = v_isSharedCheck_1710_;
goto v_resetjp_1704_;
}
v_resetjp_1704_:
{
lean_object* v___x_1708_; 
if (v_isShared_1706_ == 0)
{
v___x_1708_ = v___x_1705_;
goto v_reusejp_1707_;
}
else
{
lean_object* v_reuseFailAlloc_1709_; 
v_reuseFailAlloc_1709_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1709_, 0, v_a_1703_);
v___x_1708_ = v_reuseFailAlloc_1709_;
goto v_reusejp_1707_;
}
v_reusejp_1707_:
{
return v___x_1708_;
}
}
}
}
else
{
lean_object* v___x_1681_; lean_object* v___x_1683_; 
lean_dec(v_n_1668_);
lean_dec(v_view_x3f_1667_);
lean_dec_ref(v_filter_1666_);
v___x_1681_ = lean_box(0);
if (v_isShared_1680_ == 0)
{
lean_ctor_set(v___x_1679_, 0, v___x_1681_);
v___x_1683_ = v___x_1679_;
goto v_reusejp_1682_;
}
else
{
lean_object* v_reuseFailAlloc_1684_; 
v_reuseFailAlloc_1684_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1684_, 0, v___x_1681_);
v___x_1683_ = v_reuseFailAlloc_1684_;
goto v_reusejp_1682_;
}
v_reusejp_1682_:
{
return v___x_1683_;
}
}
}
}
else
{
lean_object* v_a_1712_; lean_object* v___x_1714_; uint8_t v_isShared_1715_; uint8_t v_isSharedCheck_1719_; 
lean_dec(v_n_1668_);
lean_dec(v_view_x3f_1667_);
lean_dec_ref(v_filter_1666_);
v_a_1712_ = lean_ctor_get(v___x_1676_, 0);
v_isSharedCheck_1719_ = !lean_is_exclusive(v___x_1676_);
if (v_isSharedCheck_1719_ == 0)
{
v___x_1714_ = v___x_1676_;
v_isShared_1715_ = v_isSharedCheck_1719_;
goto v_resetjp_1713_;
}
else
{
lean_inc(v_a_1712_);
lean_dec(v___x_1676_);
v___x_1714_ = lean_box(0);
v_isShared_1715_ = v_isSharedCheck_1719_;
goto v_resetjp_1713_;
}
v_resetjp_1713_:
{
lean_object* v___x_1717_; 
if (v_isShared_1715_ == 0)
{
v___x_1717_ = v___x_1714_;
goto v_reusejp_1716_;
}
else
{
lean_object* v_reuseFailAlloc_1718_; 
v_reuseFailAlloc_1718_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1718_, 0, v_a_1712_);
v___x_1717_ = v_reuseFailAlloc_1718_;
goto v_reusejp_1716_;
}
v_reusejp_1716_:
{
return v___x_1717_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22___boxed(lean_object* v_n_u2080_1723_, lean_object* v_filter_1724_, lean_object* v_view_x3f_1725_, lean_object* v_n_1726_, lean_object* v___y_1727_, lean_object* v___y_1728_, lean_object* v___y_1729_, lean_object* v___y_1730_, lean_object* v___y_1731_){
_start:
{
lean_object* v_res_1732_; 
v_res_1732_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22(v_n_u2080_1723_, v_filter_1724_, v_view_x3f_1725_, v_n_1726_, v___y_1727_, v___y_1728_, v___y_1729_, v___y_1730_);
lean_dec(v___y_1730_);
lean_dec_ref(v___y_1729_);
lean_dec(v___y_1728_);
lean_dec_ref(v___y_1727_);
lean_dec(v_n_u2080_1723_);
return v_res_1732_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_firstM_go___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__23(lean_object* v_n_u2080_1733_, lean_object* v_filter_1734_, lean_object* v_as_1735_, lean_object* v_i_1736_, lean_object* v___y_1737_, lean_object* v___y_1738_, lean_object* v___y_1739_, lean_object* v___y_1740_){
_start:
{
lean_object* v___x_1742_; uint8_t v___x_1743_; 
v___x_1742_ = lean_array_get_size(v_as_1735_);
v___x_1743_ = lean_nat_dec_lt(v_i_1736_, v___x_1742_);
if (v___x_1743_ == 0)
{
lean_object* v___x_1744_; lean_object* v___x_1745_; 
lean_dec(v_i_1736_);
lean_dec_ref(v_filter_1734_);
v___x_1744_ = lean_box(0);
v___x_1745_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1745_, 0, v___x_1744_);
return v___x_1745_;
}
else
{
lean_object* v___x_1746_; lean_object* v___x_1747_; lean_object* v___x_1748_; 
v___x_1746_ = lean_box(0);
v___x_1747_ = lean_array_fget_borrowed(v_as_1735_, v_i_1736_);
lean_inc(v___x_1747_);
lean_inc_ref(v_filter_1734_);
v___x_1748_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22(v_n_u2080_1733_, v_filter_1734_, v___x_1746_, v___x_1747_, v___y_1737_, v___y_1738_, v___y_1739_, v___y_1740_);
if (lean_ptr_tag(v___x_1748_) == 0)
{
lean_object* v_a_1749_; 
v_a_1749_ = lean_ctor_get(v___x_1748_, 0);
if (!lean_is_scalar(v_a_1749_))
{
lean_dec(v_i_1736_);
lean_dec_ref(v_filter_1734_);
return v___x_1748_;
}
else
{
lean_object* v___x_1750_; lean_object* v___x_1751_; 
lean_dec_ref_known(v___x_1748_, 1);
v___x_1750_ = lean_unsigned_to_nat(1u);
v___x_1751_ = lean_nat_add(v_i_1736_, v___x_1750_);
lean_dec(v_i_1736_);
v_i_1736_ = v___x_1751_;
goto _start;
}
}
else
{
lean_dec(v_i_1736_);
lean_dec_ref(v_filter_1734_);
return v___x_1748_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_firstM_go___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__23___boxed(lean_object* v_n_u2080_1753_, lean_object* v_filter_1754_, lean_object* v_as_1755_, lean_object* v_i_1756_, lean_object* v___y_1757_, lean_object* v___y_1758_, lean_object* v___y_1759_, lean_object* v___y_1760_, lean_object* v___y_1761_){
_start:
{
lean_object* v_res_1762_; 
v_res_1762_ = l___private_Init_Data_Array_Basic_0__Array_firstM_go___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__23(v_n_u2080_1753_, v_filter_1754_, v_as_1755_, v_i_1756_, v___y_1757_, v___y_1758_, v___y_1759_, v___y_1760_);
lean_dec(v___y_1760_);
lean_dec_ref(v___y_1759_);
lean_dec(v___y_1758_);
lean_dec_ref(v___y_1757_);
lean_dec_ref(v_as_1755_);
lean_dec(v_n_u2080_1753_);
return v_res_1762_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__24(lean_object* v_n_u2081_1763_, lean_object* v_as_1764_, size_t v_i_1765_, size_t v_stop_1766_, lean_object* v_b_1767_){
_start:
{
lean_object* v___y_1769_; uint8_t v___x_1773_; 
v___x_1773_ = lean_usize_dec_eq(v_i_1765_, v_stop_1766_);
if (v___x_1773_ == 0)
{
lean_object* v___x_1774_; lean_object* v___x_1775_; lean_object* v___x_1776_; uint8_t v___x_1777_; 
v___x_1774_ = lean_array_uget_borrowed(v_as_1764_, v_i_1765_);
v___x_1775_ = l_Lean_Name_getPrefix(v___x_1774_);
v___x_1776_ = l_Lean_Name_getPrefix(v_n_u2081_1763_);
v___x_1777_ = l_Lean_Name_isPrefixOf(v___x_1775_, v___x_1776_);
lean_dec(v___x_1776_);
lean_dec(v___x_1775_);
if (v___x_1777_ == 0)
{
v___y_1769_ = v_b_1767_;
goto v___jp_1768_;
}
else
{
lean_object* v___x_1778_; 
lean_inc(v___x_1774_);
v___x_1778_ = lean_array_push(v_b_1767_, v___x_1774_);
v___y_1769_ = v___x_1778_;
goto v___jp_1768_;
}
}
else
{
return v_b_1767_;
}
v___jp_1768_:
{
size_t v___x_1770_; size_t v___x_1771_; 
v___x_1770_ = ((size_t)1ULL);
v___x_1771_ = lean_usize_add(v_i_1765_, v___x_1770_);
v_i_1765_ = v___x_1771_;
v_b_1767_ = v___y_1769_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__24___boxed(lean_object* v_n_u2081_1779_, lean_object* v_as_1780_, lean_object* v_i_1781_, lean_object* v_stop_1782_, lean_object* v_b_1783_){
_start:
{
size_t v_i_boxed_1784_; size_t v_stop_boxed_1785_; lean_object* v_res_1786_; 
v_i_boxed_1784_ = lean_unbox_usize(v_i_1781_);
lean_dec(v_i_1781_);
v_stop_boxed_1785_ = lean_unbox_usize(v_stop_1782_);
lean_dec(v_stop_1782_);
v_res_1786_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__24(v_n_u2081_1779_, v_as_1780_, v_i_boxed_1784_, v_stop_boxed_1785_, v_b_1783_);
lean_dec_ref(v_as_1780_);
lean_dec(v_n_u2081_1779_);
return v_res_1786_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15(lean_object* v_n_u2080_1789_, uint8_t v_fullNames_1790_, uint8_t v_allowHorizAliases_1791_, lean_object* v_filter_1792_, lean_object* v___y_1793_, lean_object* v___y_1794_, lean_object* v___y_1795_, lean_object* v___y_1796_){
_start:
{
lean_object* v_view_1798_; lean_object* v_name_1799_; lean_object* v_n_u2081_1800_; 
lean_inc(v_n_u2080_1789_);
v_view_1798_ = l_Lean_extractMacroScopes(v_n_u2080_1789_);
v_name_1799_ = lean_ctor_get(v_view_1798_, 0);
lean_inc(v_name_1799_);
v_n_u2081_1800_ = l_Lean_privateToUserName(v_name_1799_);
if (v_fullNames_1790_ == 0)
{
lean_object* v___x_1801_; lean_object* v_aliases_1803_; lean_object* v_env_1818_; lean_object* v___x_1819_; lean_object* v___x_1820_; 
v___x_1801_ = lean_st_ref_get(v___y_1796_);
v_env_1818_ = lean_ctor_get(v___x_1801_, 0);
lean_inc_ref(v_env_1818_);
lean_dec(v___x_1801_);
lean_inc(v_n_u2080_1789_);
v___x_1819_ = l_Lean_getRevAliases(v_env_1818_, v_n_u2080_1789_);
lean_dec_ref(v_env_1818_);
v___x_1820_ = lean_array_mk(v___x_1819_);
if (v_allowHorizAliases_1791_ == 0)
{
lean_object* v___x_1821_; lean_object* v___x_1822_; lean_object* v___x_1823_; uint8_t v___x_1824_; 
v___x_1821_ = lean_unsigned_to_nat(0u);
v___x_1822_ = lean_array_get_size(v___x_1820_);
v___x_1823_ = ((lean_object*)(l_Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15___closed__0));
v___x_1824_ = lean_nat_dec_lt(v___x_1821_, v___x_1822_);
if (v___x_1824_ == 0)
{
lean_dec_ref(v___x_1820_);
v_aliases_1803_ = v___x_1823_;
goto v___jp_1802_;
}
else
{
size_t v___x_1825_; size_t v___x_1826_; lean_object* v___x_1827_; 
v___x_1825_ = ((size_t)0ULL);
v___x_1826_ = lean_usize_of_nat(v___x_1822_);
v___x_1827_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__24(v_n_u2081_1800_, v___x_1820_, v___x_1825_, v___x_1826_, v___x_1823_);
lean_dec_ref(v___x_1820_);
v_aliases_1803_ = v___x_1827_;
goto v___jp_1802_;
}
}
else
{
v_aliases_1803_ = v___x_1820_;
goto v___jp_1802_;
}
v___jp_1802_:
{
lean_object* v___x_1804_; lean_object* v___x_1805_; 
v___x_1804_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_filter_1792_);
v___x_1805_ = l___private_Init_Data_Array_Basic_0__Array_firstM_go___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__23(v_n_u2080_1789_, v_filter_1792_, v_aliases_1803_, v___x_1804_, v___y_1793_, v___y_1794_, v___y_1795_, v___y_1796_);
lean_dec_ref(v_aliases_1803_);
if (lean_ptr_tag(v___x_1805_) == 0)
{
lean_object* v_a_1806_; 
v_a_1806_ = lean_ctor_get(v___x_1805_, 0);
if (!lean_is_scalar(v_a_1806_))
{
lean_dec(v_n_u2081_1800_);
lean_dec_ref(v_view_1798_);
lean_dec_ref(v_filter_1792_);
lean_dec(v_n_u2080_1789_);
return v___x_1805_;
}
else
{
lean_object* v___x_1808_; uint8_t v_isShared_1809_; uint8_t v_isSharedCheck_1816_; 
v_isSharedCheck_1816_ = !lean_is_exclusive(v___x_1805_);
if (v_isSharedCheck_1816_ == 0)
{
lean_object* v_unused_1817_; 
v_unused_1817_ = lean_ctor_get(v___x_1805_, 0);
lean_dec(v_unused_1817_);
v___x_1808_ = v___x_1805_;
v_isShared_1809_ = v_isSharedCheck_1816_;
goto v_resetjp_1807_;
}
else
{
lean_dec(v___x_1805_);
v___x_1808_ = lean_box(0);
v_isShared_1809_ = v_isSharedCheck_1816_;
goto v_resetjp_1807_;
}
v_resetjp_1807_:
{
lean_object* v___x_1811_; 
if (v_isShared_1809_ == 0)
{
lean_ctor_set_tag(v___x_1808_, 1);
lean_ctor_set(v___x_1808_, 0, v_view_1798_);
v___x_1811_ = v___x_1808_;
goto v_reusejp_1810_;
}
else
{
lean_object* v_reuseFailAlloc_1815_; 
v_reuseFailAlloc_1815_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1815_, 0, v_view_1798_);
v___x_1811_ = v_reuseFailAlloc_1815_;
goto v_reusejp_1810_;
}
v_reusejp_1810_:
{
lean_object* v___x_1812_; lean_object* v___x_1813_; lean_object* v___x_1814_; 
v___x_1812_ = l_Lean_rootNamespace;
v___x_1813_ = l_Lean_Name_append(v___x_1812_, v_n_u2081_1800_);
v___x_1814_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22(v_n_u2080_1789_, v_filter_1792_, v___x_1811_, v___x_1813_, v___y_1793_, v___y_1794_, v___y_1795_, v___y_1796_);
lean_dec(v_n_u2080_1789_);
return v___x_1814_;
}
}
}
}
else
{
lean_dec(v_n_u2081_1800_);
lean_dec_ref(v_view_1798_);
lean_dec_ref(v_filter_1792_);
lean_dec(v_n_u2080_1789_);
return v___x_1805_;
}
}
}
else
{
lean_object* v___x_1828_; lean_object* v___x_1829_; 
v___x_1828_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1828_, 0, v_view_1798_);
lean_inc(v_n_u2081_1800_);
lean_inc_ref(v___x_1828_);
lean_inc_ref(v_filter_1792_);
v___x_1829_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25(v_n_u2080_1789_, v_filter_1792_, v___x_1828_, v_n_u2081_1800_, v___y_1793_, v___y_1794_, v___y_1795_, v___y_1796_);
if (lean_ptr_tag(v___x_1829_) == 0)
{
lean_object* v_a_1830_; 
v_a_1830_ = lean_ctor_get(v___x_1829_, 0);
if (!lean_is_scalar(v_a_1830_))
{
lean_dec_ref_known(v___x_1828_, 1);
lean_dec(v_n_u2081_1800_);
lean_dec_ref(v_filter_1792_);
lean_dec(v_n_u2080_1789_);
return v___x_1829_;
}
else
{
lean_object* v___x_1831_; lean_object* v___x_1832_; lean_object* v___x_1833_; 
lean_dec_ref_known(v___x_1829_, 1);
v___x_1831_ = l_Lean_rootNamespace;
v___x_1832_ = l_Lean_Name_append(v___x_1831_, v_n_u2081_1800_);
v___x_1833_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25(v_n_u2080_1789_, v_filter_1792_, v___x_1828_, v___x_1832_, v___y_1793_, v___y_1794_, v___y_1795_, v___y_1796_);
lean_dec(v_n_u2080_1789_);
return v___x_1833_;
}
}
else
{
lean_dec_ref_known(v___x_1828_, 1);
lean_dec(v_n_u2081_1800_);
lean_dec_ref(v_filter_1792_);
lean_dec(v_n_u2080_1789_);
return v___x_1829_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15___boxed(lean_object* v_n_u2080_1834_, lean_object* v_fullNames_1835_, lean_object* v_allowHorizAliases_1836_, lean_object* v_filter_1837_, lean_object* v___y_1838_, lean_object* v___y_1839_, lean_object* v___y_1840_, lean_object* v___y_1841_, lean_object* v___y_1842_){
_start:
{
uint8_t v_fullNames_boxed_1843_; uint8_t v_allowHorizAliases_boxed_1844_; lean_object* v_res_1845_; 
v_fullNames_boxed_1843_ = lean_unbox(v_fullNames_1835_);
v_allowHorizAliases_boxed_1844_ = lean_unbox(v_allowHorizAliases_1836_);
v_res_1845_ = l_Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15(v_n_u2080_1834_, v_fullNames_boxed_1843_, v_allowHorizAliases_boxed_1844_, v_filter_1837_, v___y_1838_, v___y_1839_, v___y_1840_, v___y_1841_);
lean_dec(v___y_1841_);
lean_dec_ref(v___y_1840_);
lean_dec(v___y_1839_);
lean_dec_ref(v___y_1838_);
return v_res_1845_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__26___redArg___lam__0(lean_object* v_localDecl_1846_, lean_object* v_givenName_1847_){
_start:
{
lean_object* v___x_1848_; uint8_t v___x_1849_; 
v___x_1848_ = l_Lean_LocalDecl_userName(v_localDecl_1846_);
v___x_1849_ = lean_name_eq(v___x_1848_, v_givenName_1847_);
lean_dec(v___x_1848_);
if (v___x_1849_ == 0)
{
lean_object* v___x_1850_; 
lean_dec_ref(v_localDecl_1846_);
v___x_1850_ = lean_box(0);
return v___x_1850_;
}
else
{
lean_object* v___x_1851_; 
v___x_1851_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1851_, 0, v_localDecl_1846_);
return v___x_1851_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__26___redArg___lam__0___boxed(lean_object* v_localDecl_1852_, lean_object* v_givenName_1853_){
_start:
{
lean_object* v_res_1854_; 
v_res_1854_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__26___redArg___lam__0(v_localDecl_1852_, v_givenName_1853_);
lean_dec(v_givenName_1853_);
return v_res_1854_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__22___redArg(lean_object* v_t_1855_, lean_object* v_k_1856_){
_start:
{
if (!lean_is_scalar(v_t_1855_))
{
lean_object* v_k_1857_; lean_object* v_v_1858_; lean_object* v_l_1859_; lean_object* v_r_1860_; uint8_t v___x_1861_; 
v_k_1857_ = lean_ctor_get(v_t_1855_, 1);
v_v_1858_ = lean_ctor_get(v_t_1855_, 2);
v_l_1859_ = lean_ctor_get(v_t_1855_, 3);
v_r_1860_ = lean_ctor_get(v_t_1855_, 4);
v___x_1861_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_1856_, v_k_1857_);
switch(v___x_1861_)
{
case 0:
{
v_t_1855_ = v_l_1859_;
goto _start;
}
case 1:
{
lean_object* v___x_1863_; 
lean_inc(v_v_1858_);
v___x_1863_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1863_, 0, v_v_1858_);
return v___x_1863_;
}
default: 
{
v_t_1855_ = v_r_1860_;
goto _start;
}
}
}
else
{
lean_object* v___x_1865_; 
v___x_1865_ = lean_box(0);
return v___x_1865_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__22___redArg___boxed(lean_object* v_t_1866_, lean_object* v_k_1867_){
_start:
{
lean_object* v_res_1868_; 
v_res_1868_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__22___redArg(v_t_1866_, v_k_1867_);
lean_dec(v_k_1867_);
lean_dec(v_t_1866_);
return v_res_1868_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__26___redArg(lean_object* v_givenName_1869_, lean_object* v_auxDeclToFullName_1870_, lean_object* v___x_1871_, lean_object* v_givenNameView_1872_, lean_object* v_as_1873_, lean_object* v_i_1874_){
_start:
{
lean_object* v_zero_1875_; uint8_t v_isZero_1876_; 
v_zero_1875_ = lean_unsigned_to_nat(0u);
v_isZero_1876_ = lean_nat_dec_eq(v_i_1874_, v_zero_1875_);
if (v_isZero_1876_ == 1)
{
lean_object* v___x_1877_; 
lean_dec(v_i_1874_);
lean_dec_ref(v_givenNameView_1872_);
lean_dec(v___x_1871_);
v___x_1877_ = lean_box(0);
return v___x_1877_;
}
else
{
lean_object* v_one_1878_; lean_object* v_n_1879_; lean_object* v___y_1881_; lean_object* v___x_1883_; 
v_one_1878_ = lean_unsigned_to_nat(1u);
v_n_1879_ = lean_nat_sub(v_i_1874_, v_one_1878_);
lean_dec(v_i_1874_);
v___x_1883_ = lean_array_fget_borrowed(v_as_1873_, v_n_1879_);
if (!lean_is_scalar(v___x_1883_))
{
lean_object* v_val_1885_; uint8_t v___x_1886_; 
v_val_1885_ = lean_ctor_get(v___x_1883_, 0);
v___x_1886_ = l_Lean_LocalDecl_isAuxDecl(v_val_1885_);
if (v___x_1886_ == 0)
{
lean_object* v___x_1887_; 
lean_inc(v_val_1885_);
v___x_1887_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__26___redArg___lam__0(v_val_1885_, v_givenName_1869_);
v___y_1881_ = v___x_1887_;
goto v___jp_1880_;
}
else
{
lean_object* v___x_1888_; lean_object* v___x_1889_; 
v___x_1888_ = l_Lean_LocalDecl_fvarId(v_val_1885_);
v___x_1889_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__22___redArg(v_auxDeclToFullName_1870_, v___x_1888_);
lean_dec(v___x_1888_);
if (lean_obj_tag(v___x_1889_) == 1)
{
lean_object* v_val_1890_; lean_object* v_fullDeclView_1891_; lean_object* v_name_1892_; lean_object* v_imported_1893_; lean_object* v_ctx_1894_; lean_object* v_scopes_1895_; lean_object* v___x_1897_; uint8_t v_isShared_1898_; uint8_t v_isSharedCheck_1915_; 
v_val_1890_ = lean_ctor_get(v___x_1889_, 0);
lean_inc(v_val_1890_);
lean_dec_ref_known(v___x_1889_, 1);
v_fullDeclView_1891_ = l_Lean_extractMacroScopes(v_val_1890_);
v_name_1892_ = lean_ctor_get(v_fullDeclView_1891_, 0);
v_imported_1893_ = lean_ctor_get(v_fullDeclView_1891_, 1);
v_ctx_1894_ = lean_ctor_get(v_fullDeclView_1891_, 2);
v_scopes_1895_ = lean_ctor_get(v_fullDeclView_1891_, 3);
v_isSharedCheck_1915_ = !lean_is_exclusive(v_fullDeclView_1891_);
if (v_isSharedCheck_1915_ == 0)
{
v___x_1897_ = v_fullDeclView_1891_;
v_isShared_1898_ = v_isSharedCheck_1915_;
goto v_resetjp_1896_;
}
else
{
lean_inc(v_scopes_1895_);
lean_inc(v_ctx_1894_);
lean_inc(v_imported_1893_);
lean_inc(v_name_1892_);
lean_dec(v_fullDeclView_1891_);
v___x_1897_ = lean_box(0);
v_isShared_1898_ = v_isSharedCheck_1915_;
goto v_resetjp_1896_;
}
v_resetjp_1896_:
{
lean_object* v___y_1900_; lean_object* v___x_1913_; 
lean_inc(v_name_1892_);
v___x_1913_ = l_Lean_privateToUserName_x3f(v_name_1892_);
if (!lean_is_scalar(v___x_1913_))
{
lean_object* v_val_1914_; 
lean_dec(v_name_1892_);
v_val_1914_ = lean_ctor_get(v___x_1913_, 0);
lean_inc(v_val_1914_);
lean_dec_ref_known(v___x_1913_, 1);
v___y_1900_ = v_val_1914_;
goto v___jp_1899_;
}
else
{
v___y_1900_ = v_name_1892_;
goto v___jp_1899_;
}
v___jp_1899_:
{
lean_object* v_fullDeclView_1902_; 
if (v_isShared_1898_ == 0)
{
lean_ctor_set(v___x_1897_, 0, v___y_1900_);
v_fullDeclView_1902_ = v___x_1897_;
goto v_reusejp_1901_;
}
else
{
lean_object* v_reuseFailAlloc_1912_; 
v_reuseFailAlloc_1912_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1912_, 0, v___y_1900_);
lean_ctor_set(v_reuseFailAlloc_1912_, 1, v_imported_1893_);
lean_ctor_set(v_reuseFailAlloc_1912_, 2, v_ctx_1894_);
lean_ctor_set(v_reuseFailAlloc_1912_, 3, v_scopes_1895_);
v_fullDeclView_1902_ = v_reuseFailAlloc_1912_;
goto v_reusejp_1901_;
}
v_reusejp_1901_:
{
lean_object* v_fullDeclName_1903_; uint8_t v___x_1904_; 
lean_inc_ref(v_fullDeclView_1902_);
v_fullDeclName_1903_ = l_Lean_MacroScopesView_review(v_fullDeclView_1902_);
v___x_1904_ = l_Lean_Name_isPrefixOf(v___x_1871_, v_fullDeclName_1903_);
if (v___x_1904_ == 0)
{
lean_object* v___x_1905_; 
lean_dec_ref(v_fullDeclView_1902_);
lean_inc(v___x_1871_);
lean_inc_ref(v_givenNameView_1872_);
lean_inc(v_val_1885_);
v___x_1905_ = l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_go(v_val_1885_, v_givenNameView_1872_, v_fullDeclName_1903_, v___x_1871_);
lean_dec(v_fullDeclName_1903_);
v___y_1881_ = v___x_1905_;
goto v___jp_1880_;
}
else
{
lean_object* v___x_1906_; lean_object* v_localDeclNameView_1907_; uint8_t v___x_1908_; 
lean_dec(v_fullDeclName_1903_);
v___x_1906_ = l_Lean_LocalDecl_userName(v_val_1885_);
v_localDeclNameView_1907_ = l_Lean_extractMacroScopes(v___x_1906_);
v___x_1908_ = l_Lean_MacroScopesView_isSuffixOf(v_localDeclNameView_1907_, v_givenNameView_1872_);
lean_dec_ref(v_localDeclNameView_1907_);
if (v___x_1908_ == 0)
{
lean_dec_ref(v_fullDeclView_1902_);
v_i_1874_ = v_n_1879_;
goto _start;
}
else
{
uint8_t v___x_1910_; 
v___x_1910_ = l_Lean_MacroScopesView_isSuffixOf(v_givenNameView_1872_, v_fullDeclView_1902_);
lean_dec_ref(v_fullDeclView_1902_);
if (v___x_1910_ == 0)
{
v_i_1874_ = v_n_1879_;
goto _start;
}
else
{
lean_dec(v_n_1879_);
lean_dec_ref(v_givenNameView_1872_);
lean_dec(v___x_1871_);
lean_inc_ref(v___x_1883_);
return v___x_1883_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_1916_; 
lean_dec(v___x_1889_);
lean_inc(v_val_1885_);
v___x_1916_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__26___redArg___lam__0(v_val_1885_, v_givenName_1869_);
v___y_1881_ = v___x_1916_;
goto v___jp_1880_;
}
}
}
else
{
v_i_1874_ = v_n_1879_;
goto _start;
}
v___jp_1880_:
{
if (!lean_is_scalar(v___y_1881_))
{
lean_dec(v_n_1879_);
lean_dec_ref(v_givenNameView_1872_);
lean_dec(v___x_1871_);
return v___y_1881_;
}
else
{
v_i_1874_ = v_n_1879_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__26___redArg___boxed(lean_object* v_givenName_1917_, lean_object* v_auxDeclToFullName_1918_, lean_object* v___x_1919_, lean_object* v_givenNameView_1920_, lean_object* v_as_1921_, lean_object* v_i_1922_){
_start:
{
lean_object* v_res_1923_; 
v_res_1923_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__26___redArg(v_givenName_1917_, v_auxDeclToFullName_1918_, v___x_1919_, v_givenNameView_1920_, v_as_1921_, v_i_1922_);
lean_dec_ref(v_as_1921_);
lean_dec(v_auxDeclToFullName_1918_);
lean_dec(v_givenName_1917_);
return v_res_1923_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__27_spec__32___redArg(lean_object* v_givenName_1924_, lean_object* v_auxDeclToFullName_1925_, lean_object* v___x_1926_, lean_object* v_givenNameView_1927_, lean_object* v_as_1928_, lean_object* v_i_1929_){
_start:
{
lean_object* v_zero_1930_; uint8_t v_isZero_1931_; 
v_zero_1930_ = lean_unsigned_to_nat(0u);
v_isZero_1931_ = lean_nat_dec_eq(v_i_1929_, v_zero_1930_);
if (v_isZero_1931_ == 1)
{
lean_object* v___x_1932_; 
lean_dec(v_i_1929_);
lean_dec_ref(v_givenNameView_1927_);
lean_dec(v___x_1926_);
v___x_1932_ = lean_box(0);
return v___x_1932_;
}
else
{
lean_object* v_one_1933_; lean_object* v_n_1934_; lean_object* v___x_1935_; lean_object* v___x_1936_; 
v_one_1933_ = lean_unsigned_to_nat(1u);
v_n_1934_ = lean_nat_sub(v_i_1929_, v_one_1933_);
lean_dec(v_i_1929_);
v___x_1935_ = lean_array_fget_borrowed(v_as_1928_, v_n_1934_);
lean_inc_ref(v_givenNameView_1927_);
lean_inc(v___x_1926_);
v___x_1936_ = l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__27(v_givenName_1924_, v_auxDeclToFullName_1925_, v___x_1926_, v_givenNameView_1927_, v___x_1935_);
if (!lean_is_scalar(v___x_1936_))
{
lean_dec(v_n_1934_);
lean_dec_ref(v_givenNameView_1927_);
lean_dec(v___x_1926_);
return v___x_1936_;
}
else
{
v_i_1929_ = v_n_1934_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__27(lean_object* v_givenName_1938_, lean_object* v_auxDeclToFullName_1939_, lean_object* v___x_1940_, lean_object* v_givenNameView_1941_, lean_object* v_x_1942_){
_start:
{
if (lean_ptr_tag(v_x_1942_) == 0)
{
lean_object* v_cs_1943_; lean_object* v___x_1944_; lean_object* v___x_1945_; 
v_cs_1943_ = lean_ctor_get(v_x_1942_, 0);
v___x_1944_ = lean_array_get_size(v_cs_1943_);
v___x_1945_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__27_spec__32___redArg(v_givenName_1938_, v_auxDeclToFullName_1939_, v___x_1940_, v_givenNameView_1941_, v_cs_1943_, v___x_1944_);
return v___x_1945_;
}
else
{
lean_object* v_vs_1946_; lean_object* v___x_1947_; lean_object* v___x_1948_; 
v_vs_1946_ = lean_ctor_get(v_x_1942_, 0);
v___x_1947_ = lean_array_get_size(v_vs_1946_);
v___x_1948_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__26___redArg(v_givenName_1938_, v_auxDeclToFullName_1939_, v___x_1940_, v_givenNameView_1941_, v_vs_1946_, v___x_1947_);
return v___x_1948_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__27___boxed(lean_object* v_givenName_1949_, lean_object* v_auxDeclToFullName_1950_, lean_object* v___x_1951_, lean_object* v_givenNameView_1952_, lean_object* v_x_1953_){
_start:
{
lean_object* v_res_1954_; 
v_res_1954_ = l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__27(v_givenName_1949_, v_auxDeclToFullName_1950_, v___x_1951_, v_givenNameView_1952_, v_x_1953_);
lean_dec_ref(v_x_1953_);
lean_dec(v_auxDeclToFullName_1950_);
lean_dec(v_givenName_1949_);
return v_res_1954_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__27_spec__32___redArg___boxed(lean_object* v_givenName_1955_, lean_object* v_auxDeclToFullName_1956_, lean_object* v___x_1957_, lean_object* v_givenNameView_1958_, lean_object* v_as_1959_, lean_object* v_i_1960_){
_start:
{
lean_object* v_res_1961_; 
v_res_1961_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__27_spec__32___redArg(v_givenName_1955_, v_auxDeclToFullName_1956_, v___x_1957_, v_givenNameView_1958_, v_as_1959_, v_i_1960_);
lean_dec_ref(v_as_1959_);
lean_dec(v_auxDeclToFullName_1956_);
lean_dec(v_givenName_1955_);
return v_res_1961_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23(lean_object* v_givenName_1962_, lean_object* v_auxDeclToFullName_1963_, lean_object* v___x_1964_, lean_object* v_givenNameView_1965_, lean_object* v_t_1966_){
_start:
{
lean_object* v_root_1967_; lean_object* v_tail_1968_; lean_object* v___x_1969_; lean_object* v___x_1970_; 
v_root_1967_ = lean_ctor_get(v_t_1966_, 0);
v_tail_1968_ = lean_ctor_get(v_t_1966_, 1);
v___x_1969_ = lean_array_get_size(v_tail_1968_);
lean_inc_ref(v_givenNameView_1965_);
lean_inc(v___x_1964_);
v___x_1970_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__26___redArg(v_givenName_1962_, v_auxDeclToFullName_1963_, v___x_1964_, v_givenNameView_1965_, v_tail_1968_, v___x_1969_);
if (!lean_is_scalar(v___x_1970_))
{
lean_dec_ref(v_givenNameView_1965_);
lean_dec(v___x_1964_);
return v___x_1970_;
}
else
{
lean_object* v___x_1971_; 
v___x_1971_ = l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__27(v_givenName_1962_, v_auxDeclToFullName_1963_, v___x_1964_, v_givenNameView_1965_, v_root_1967_);
return v___x_1971_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23___boxed(lean_object* v_givenName_1972_, lean_object* v_auxDeclToFullName_1973_, lean_object* v___x_1974_, lean_object* v_givenNameView_1975_, lean_object* v_t_1976_){
_start:
{
lean_object* v_res_1977_; 
v_res_1977_ = l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23(v_givenName_1972_, v_auxDeclToFullName_1973_, v___x_1974_, v_givenNameView_1975_, v_t_1976_);
lean_dec_ref(v_t_1976_);
lean_dec(v_auxDeclToFullName_1973_);
lean_dec(v_givenName_1972_);
return v_res_1977_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__29___redArg(lean_object* v_localDecl_x3f_1978_, lean_object* v_givenName_1979_, lean_object* v_as_1980_, lean_object* v_i_1981_){
_start:
{
lean_object* v_zero_1982_; uint8_t v_isZero_1983_; 
v_zero_1982_ = lean_unsigned_to_nat(0u);
v_isZero_1983_ = lean_nat_dec_eq(v_i_1981_, v_zero_1982_);
if (v_isZero_1983_ == 1)
{
lean_object* v___x_1984_; 
lean_dec(v_i_1981_);
v___x_1984_ = lean_box(0);
return v___x_1984_;
}
else
{
lean_object* v_one_1985_; lean_object* v_n_1986_; lean_object* v___x_1987_; 
v_one_1985_ = lean_unsigned_to_nat(1u);
v_n_1986_ = lean_nat_sub(v_i_1981_, v_one_1985_);
lean_dec(v_i_1981_);
v___x_1987_ = lean_array_fget_borrowed(v_as_1980_, v_n_1986_);
if (!lean_is_scalar(v___x_1987_))
{
lean_object* v_val_1989_; uint8_t v___x_1990_; 
v_val_1989_ = lean_ctor_get(v___x_1987_, 0);
v___x_1990_ = l_Lean_LocalDecl_isAuxDecl(v_val_1989_);
if (v___x_1990_ == 0)
{
if (!lean_is_scalar(v_localDecl_x3f_1978_))
{
lean_dec(v_n_1986_);
lean_inc_ref(v_localDecl_x3f_1978_);
return v_localDecl_x3f_1978_;
}
else
{
v_i_1981_ = v_n_1986_;
goto _start;
}
}
else
{
lean_object* v___x_1992_; uint8_t v___x_1993_; 
v___x_1992_ = l_Lean_LocalDecl_userName(v_val_1989_);
v___x_1993_ = lean_name_eq(v___x_1992_, v_givenName_1979_);
lean_dec(v___x_1992_);
if (v___x_1993_ == 0)
{
v_i_1981_ = v_n_1986_;
goto _start;
}
else
{
lean_dec(v_n_1986_);
lean_inc_ref(v___x_1987_);
return v___x_1987_;
}
}
}
else
{
v_i_1981_ = v_n_1986_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__29___redArg___boxed(lean_object* v_localDecl_x3f_1995_, lean_object* v_givenName_1996_, lean_object* v_as_1997_, lean_object* v_i_1998_){
_start:
{
lean_object* v_res_1999_; 
v_res_1999_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__29___redArg(v_localDecl_x3f_1995_, v_givenName_1996_, v_as_1997_, v_i_1998_);
lean_dec_ref(v_as_1997_);
lean_dec(v_givenName_1996_);
lean_dec(v_localDecl_x3f_1995_);
return v_res_1999_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__30_spec__36___redArg(lean_object* v_localDecl_x3f_2000_, lean_object* v_givenName_2001_, lean_object* v_as_2002_, lean_object* v_i_2003_){
_start:
{
lean_object* v_zero_2004_; uint8_t v_isZero_2005_; 
v_zero_2004_ = lean_unsigned_to_nat(0u);
v_isZero_2005_ = lean_nat_dec_eq(v_i_2003_, v_zero_2004_);
if (v_isZero_2005_ == 1)
{
lean_object* v___x_2006_; 
lean_dec(v_i_2003_);
v___x_2006_ = lean_box(0);
return v___x_2006_;
}
else
{
lean_object* v_one_2007_; lean_object* v_n_2008_; lean_object* v___x_2009_; lean_object* v___x_2010_; 
v_one_2007_ = lean_unsigned_to_nat(1u);
v_n_2008_ = lean_nat_sub(v_i_2003_, v_one_2007_);
lean_dec(v_i_2003_);
v___x_2009_ = lean_array_fget_borrowed(v_as_2002_, v_n_2008_);
v___x_2010_ = l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__30(v_localDecl_x3f_2000_, v_givenName_2001_, v___x_2009_);
if (!lean_is_scalar(v___x_2010_))
{
lean_dec(v_n_2008_);
return v___x_2010_;
}
else
{
v_i_2003_ = v_n_2008_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__30(lean_object* v_localDecl_x3f_2012_, lean_object* v_givenName_2013_, lean_object* v_x_2014_){
_start:
{
if (lean_ptr_tag(v_x_2014_) == 0)
{
lean_object* v_cs_2015_; lean_object* v___x_2016_; lean_object* v___x_2017_; 
v_cs_2015_ = lean_ctor_get(v_x_2014_, 0);
v___x_2016_ = lean_array_get_size(v_cs_2015_);
v___x_2017_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__30_spec__36___redArg(v_localDecl_x3f_2012_, v_givenName_2013_, v_cs_2015_, v___x_2016_);
return v___x_2017_;
}
else
{
lean_object* v_vs_2018_; lean_object* v___x_2019_; lean_object* v___x_2020_; 
v_vs_2018_ = lean_ctor_get(v_x_2014_, 0);
v___x_2019_ = lean_array_get_size(v_vs_2018_);
v___x_2020_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__29___redArg(v_localDecl_x3f_2012_, v_givenName_2013_, v_vs_2018_, v___x_2019_);
return v___x_2020_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__30___boxed(lean_object* v_localDecl_x3f_2021_, lean_object* v_givenName_2022_, lean_object* v_x_2023_){
_start:
{
lean_object* v_res_2024_; 
v_res_2024_ = l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__30(v_localDecl_x3f_2021_, v_givenName_2022_, v_x_2023_);
lean_dec_ref(v_x_2023_);
lean_dec(v_givenName_2022_);
lean_dec(v_localDecl_x3f_2021_);
return v_res_2024_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__30_spec__36___redArg___boxed(lean_object* v_localDecl_x3f_2025_, lean_object* v_givenName_2026_, lean_object* v_as_2027_, lean_object* v_i_2028_){
_start:
{
lean_object* v_res_2029_; 
v_res_2029_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__30_spec__36___redArg(v_localDecl_x3f_2025_, v_givenName_2026_, v_as_2027_, v_i_2028_);
lean_dec_ref(v_as_2027_);
lean_dec(v_givenName_2026_);
lean_dec(v_localDecl_x3f_2025_);
return v_res_2029_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24(lean_object* v_localDecl_x3f_2030_, lean_object* v_givenName_2031_, lean_object* v_t_2032_){
_start:
{
lean_object* v_root_2033_; lean_object* v_tail_2034_; lean_object* v___x_2035_; lean_object* v___x_2036_; 
v_root_2033_ = lean_ctor_get(v_t_2032_, 0);
v_tail_2034_ = lean_ctor_get(v_t_2032_, 1);
v___x_2035_ = lean_array_get_size(v_tail_2034_);
v___x_2036_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__29___redArg(v_localDecl_x3f_2030_, v_givenName_2031_, v_tail_2034_, v___x_2035_);
if (!lean_is_scalar(v___x_2036_))
{
return v___x_2036_;
}
else
{
lean_object* v___x_2037_; 
v___x_2037_ = l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__30(v_localDecl_x3f_2030_, v_givenName_2031_, v_root_2033_);
return v___x_2037_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24___boxed(lean_object* v_localDecl_x3f_2038_, lean_object* v_givenName_2039_, lean_object* v_t_2040_){
_start:
{
lean_object* v_res_2041_; 
v_res_2041_ = l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24(v_localDecl_x3f_2038_, v_givenName_2039_, v_t_2040_);
lean_dec_ref(v_t_2040_);
lean_dec(v_givenName_2039_);
lean_dec(v_localDecl_x3f_2038_);
return v_res_2041_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20___lam__0(lean_object* v_auxDeclToFullName_2042_, lean_object* v_currNamespace_2043_, lean_object* v_decls_2044_, lean_object* v_givenNameView_2045_){
_start:
{
lean_object* v_givenName_2046_; lean_object* v_localDecl_x3f_2047_; 
lean_inc_ref(v_givenNameView_2045_);
v_givenName_2046_ = l_Lean_MacroScopesView_review(v_givenNameView_2045_);
v_localDecl_x3f_2047_ = l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23(v_givenName_2046_, v_auxDeclToFullName_2042_, v_currNamespace_2043_, v_givenNameView_2045_, v_decls_2044_);
if (!lean_is_scalar(v_localDecl_x3f_2047_))
{
lean_dec(v_givenName_2046_);
return v_localDecl_x3f_2047_;
}
else
{
lean_object* v___x_2048_; 
v___x_2048_ = l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24(v_localDecl_x3f_2047_, v_givenName_2046_, v_decls_2044_);
lean_dec(v_givenName_2046_);
return v___x_2048_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20___lam__0___boxed(lean_object* v_auxDeclToFullName_2049_, lean_object* v_currNamespace_2050_, lean_object* v_decls_2051_, lean_object* v_givenNameView_2052_){
_start:
{
lean_object* v_res_2053_; 
v_res_2053_ = l_Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20___lam__0(v_auxDeclToFullName_2049_, v_currNamespace_2050_, v_decls_2051_, v_givenNameView_2052_);
lean_dec_ref(v_decls_2051_);
lean_dec(v_auxDeclToFullName_2049_);
return v_res_2053_;
}
}
LEAN_EXPORT uint8_t l_List_any___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__33(lean_object* v_snd_2054_, lean_object* v_x_2055_){
_start:
{
if (!lean_is_scalar(v_x_2055_))
{
lean_object* v_head_2057_; lean_object* v_tail_2058_; lean_object* v_snd_2059_; lean_object* v___x_2060_; lean_object* v___x_2061_; uint8_t v___x_2062_; 
v_head_2057_ = lean_ctor_get(v_x_2055_, 0);
v_tail_2058_ = lean_ctor_get(v_x_2055_, 1);
v_snd_2059_ = lean_ctor_get(v_head_2057_, 1);
v___x_2060_ = l_List_lengthTR___redArg(v_snd_2059_);
v___x_2061_ = l_List_lengthTR___redArg(v_snd_2054_);
v___x_2062_ = lean_nat_dec_lt(v___x_2060_, v___x_2061_);
lean_dec(v___x_2061_);
lean_dec(v___x_2060_);
if (v___x_2062_ == 0)
{
v_x_2055_ = v_tail_2058_;
goto _start;
}
else
{
return v___x_2062_;
}
}
else
{
uint8_t v___x_2056_; 
v___x_2056_ = 0;
return v___x_2056_;
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__33___boxed(lean_object* v_snd_2064_, lean_object* v_x_2065_){
_start:
{
uint8_t v_res_2066_; lean_object* v_r_2067_; 
v_res_2066_ = l_List_any___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__33(v_snd_2064_, v_x_2065_);
lean_dec(v_x_2065_);
lean_dec(v_snd_2064_);
v_r_2067_ = lean_box(v_res_2066_);
return v_r_2067_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__43_spec__47_spec__50(lean_object* v_ref_2068_, lean_object* v_msgData_2069_, uint8_t v_severity_2070_, uint8_t v_isSilent_2071_, lean_object* v___y_2072_, lean_object* v___y_2073_, lean_object* v___y_2074_, lean_object* v___y_2075_){
_start:
{
lean_object* v___y_2078_; lean_object* v___y_2079_; uint8_t v___y_2080_; lean_object* v___y_2081_; lean_object* v___y_2082_; uint8_t v___y_2083_; lean_object* v___y_2084_; lean_object* v_toCold_2085_; lean_object* v___y_2086_; lean_object* v___y_2115_; lean_object* v___y_2116_; lean_object* v___y_2117_; uint8_t v___y_2118_; lean_object* v___y_2119_; uint8_t v___y_2120_; uint8_t v___y_2121_; lean_object* v___y_2122_; lean_object* v___y_2142_; lean_object* v___y_2143_; uint8_t v___y_2144_; lean_object* v___y_2145_; uint8_t v___y_2146_; uint8_t v___y_2147_; lean_object* v___y_2148_; uint8_t v___y_2152_; uint8_t v___y_2153_; uint8_t v___x_2163_; uint8_t v___y_2165_; uint8_t v___x_2171_; 
v___x_2163_ = 2;
v___x_2171_ = l_Lean_instBEqMessageSeverity_beq(v_severity_2070_, v___x_2163_);
if (v___x_2171_ == 0)
{
v___y_2165_ = v___x_2171_;
goto v___jp_2164_;
}
else
{
uint8_t v___x_2172_; 
lean_inc_ref(v_msgData_2069_);
v___x_2172_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_2069_);
if (v___x_2172_ == 0)
{
v___y_2165_ = v___x_2172_;
goto v___jp_2164_;
}
else
{
lean_object* v___x_2173_; lean_object* v___x_2174_; 
lean_dec_ref(v_msgData_2069_);
v___x_2173_ = lean_box(0);
v___x_2174_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2174_, 0, v___x_2173_);
return v___x_2174_;
}
}
v___jp_2077_:
{
lean_object* v_currNamespace_2087_; lean_object* v_openDecls_2088_; lean_object* v___x_2089_; lean_object* v___x_2090_; lean_object* v___x_2091_; lean_object* v___x_2092_; lean_object* v_env_2093_; lean_object* v_nextMacroScope_2094_; lean_object* v_ngen_2095_; lean_object* v_auxDeclNGen_2096_; lean_object* v_traceState_2097_; lean_object* v_cache_2098_; lean_object* v_recordedDeps_2099_; lean_object* v_messages_2100_; lean_object* v_infoState_2101_; lean_object* v_snapshotTasks_2102_; lean_object* v___x_2104_; uint8_t v_isShared_2105_; uint8_t v_isSharedCheck_2113_; 
v_currNamespace_2087_ = lean_ctor_get(v_toCold_2085_, 4);
v_openDecls_2088_ = lean_ctor_get(v_toCold_2085_, 5);
lean_inc(v_openDecls_2088_);
lean_inc(v_currNamespace_2087_);
v___x_2089_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2089_, 0, v_currNamespace_2087_);
lean_ctor_set(v___x_2089_, 1, v_openDecls_2088_);
v___x_2090_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2090_, 0, v___x_2089_);
lean_ctor_set(v___x_2090_, 1, v___y_2078_);
lean_inc_ref(v___y_2079_);
lean_inc_ref(v___y_2081_);
v___x_2091_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_2091_, 0, v___y_2081_);
lean_ctor_set(v___x_2091_, 1, v___y_2082_);
lean_ctor_set(v___x_2091_, 2, v___y_2084_);
lean_ctor_set(v___x_2091_, 3, v___y_2079_);
lean_ctor_set(v___x_2091_, 4, v___x_2090_);
lean_ctor_set_uint8(v___x_2091_, sizeof(void*)*5, v___y_2083_);
lean_ctor_set_uint8(v___x_2091_, sizeof(void*)*5 + 1, v___y_2080_);
lean_ctor_set_uint8(v___x_2091_, sizeof(void*)*5 + 2, v_isSilent_2071_);
v___x_2092_ = lean_st_ref_take(v___y_2086_);
v_env_2093_ = lean_ctor_get(v___x_2092_, 0);
v_nextMacroScope_2094_ = lean_ctor_get(v___x_2092_, 1);
v_ngen_2095_ = lean_ctor_get(v___x_2092_, 2);
v_auxDeclNGen_2096_ = lean_ctor_get(v___x_2092_, 3);
v_traceState_2097_ = lean_ctor_get(v___x_2092_, 4);
v_cache_2098_ = lean_ctor_get(v___x_2092_, 5);
v_recordedDeps_2099_ = lean_ctor_get(v___x_2092_, 6);
v_messages_2100_ = lean_ctor_get(v___x_2092_, 7);
v_infoState_2101_ = lean_ctor_get(v___x_2092_, 8);
v_snapshotTasks_2102_ = lean_ctor_get(v___x_2092_, 9);
v_isSharedCheck_2113_ = !lean_is_exclusive(v___x_2092_);
if (v_isSharedCheck_2113_ == 0)
{
v___x_2104_ = v___x_2092_;
v_isShared_2105_ = v_isSharedCheck_2113_;
goto v_resetjp_2103_;
}
else
{
lean_inc(v_snapshotTasks_2102_);
lean_inc(v_infoState_2101_);
lean_inc(v_messages_2100_);
lean_inc(v_recordedDeps_2099_);
lean_inc(v_cache_2098_);
lean_inc(v_traceState_2097_);
lean_inc(v_auxDeclNGen_2096_);
lean_inc(v_ngen_2095_);
lean_inc(v_nextMacroScope_2094_);
lean_inc(v_env_2093_);
lean_dec(v___x_2092_);
v___x_2104_ = lean_box(0);
v_isShared_2105_ = v_isSharedCheck_2113_;
goto v_resetjp_2103_;
}
v_resetjp_2103_:
{
lean_object* v___x_2106_; lean_object* v___x_2107_; lean_object* v___x_2109_; 
v___x_2106_ = lean_box(0);
v___x_2107_ = l_Lean_MessageLog_add(v___x_2091_, v_messages_2100_);
if (v_isShared_2105_ == 0)
{
lean_ctor_set(v___x_2104_, 7, v___x_2107_);
v___x_2109_ = v___x_2104_;
goto v_reusejp_2108_;
}
else
{
lean_object* v_reuseFailAlloc_2112_; 
v_reuseFailAlloc_2112_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2112_, 0, v_env_2093_);
lean_ctor_set(v_reuseFailAlloc_2112_, 1, v_nextMacroScope_2094_);
lean_ctor_set(v_reuseFailAlloc_2112_, 2, v_ngen_2095_);
lean_ctor_set(v_reuseFailAlloc_2112_, 3, v_auxDeclNGen_2096_);
lean_ctor_set(v_reuseFailAlloc_2112_, 4, v_traceState_2097_);
lean_ctor_set(v_reuseFailAlloc_2112_, 5, v_cache_2098_);
lean_ctor_set(v_reuseFailAlloc_2112_, 6, v_recordedDeps_2099_);
lean_ctor_set(v_reuseFailAlloc_2112_, 7, v___x_2107_);
lean_ctor_set(v_reuseFailAlloc_2112_, 8, v_infoState_2101_);
lean_ctor_set(v_reuseFailAlloc_2112_, 9, v_snapshotTasks_2102_);
v___x_2109_ = v_reuseFailAlloc_2112_;
goto v_reusejp_2108_;
}
v_reusejp_2108_:
{
lean_object* v___x_2110_; lean_object* v___x_2111_; 
v___x_2110_ = lean_st_ref_put(v___y_2086_, v___x_2109_);
v___x_2111_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2111_, 0, v___x_2106_);
return v___x_2111_;
}
}
}
v___jp_2114_:
{
lean_object* v_fileName_2123_; lean_object* v_fileMap_2124_; lean_object* v___x_2125_; lean_object* v___x_2126_; lean_object* v_a_2127_; lean_object* v___x_2129_; uint8_t v_isShared_2130_; uint8_t v_isSharedCheck_2140_; 
v_fileName_2123_ = lean_ctor_get(v___y_2119_, 0);
v_fileMap_2124_ = lean_ctor_get(v___y_2119_, 1);
v___x_2125_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_2069_);
v___x_2126_ = l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__46_spec__49_spec__51_spec__53(v___x_2125_, v___y_2072_, v___y_2073_, v___y_2074_, v___y_2075_);
v_a_2127_ = lean_ctor_get(v___x_2126_, 0);
v_isSharedCheck_2140_ = !lean_is_exclusive(v___x_2126_);
if (v_isSharedCheck_2140_ == 0)
{
v___x_2129_ = v___x_2126_;
v_isShared_2130_ = v_isSharedCheck_2140_;
goto v_resetjp_2128_;
}
else
{
lean_inc(v_a_2127_);
lean_dec(v___x_2126_);
v___x_2129_ = lean_box(0);
v_isShared_2130_ = v_isSharedCheck_2140_;
goto v_resetjp_2128_;
}
v_resetjp_2128_:
{
lean_object* v___x_2131_; lean_object* v___x_2132_; lean_object* v___x_2133_; lean_object* v___x_2134_; 
lean_inc_ref_n(v_fileMap_2124_, 2);
v___x_2131_ = l_Lean_FileMap_toPosition(v_fileMap_2124_, v___y_2117_);
lean_dec(v___y_2117_);
v___x_2132_ = l_Lean_FileMap_toPosition(v_fileMap_2124_, v___y_2122_);
lean_dec(v___y_2122_);
v___x_2133_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2133_, 0, v___x_2132_);
v___x_2134_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___closed__0));
if (v___y_2121_ == 0)
{
lean_del_object(v___x_2129_);
lean_dec_ref(v___y_2115_);
v___y_2078_ = v_a_2127_;
v___y_2079_ = v___x_2134_;
v___y_2080_ = v___y_2118_;
v___y_2081_ = v_fileName_2123_;
v___y_2082_ = v___x_2131_;
v___y_2083_ = v___y_2120_;
v___y_2084_ = v___x_2133_;
v_toCold_2085_ = v___y_2116_;
v___y_2086_ = v___y_2075_;
goto v___jp_2077_;
}
else
{
uint8_t v___x_2135_; 
lean_inc(v_a_2127_);
v___x_2135_ = l_Lean_MessageData_hasTag(v___y_2115_, v_a_2127_);
if (v___x_2135_ == 0)
{
lean_object* v___x_2136_; lean_object* v___x_2138_; 
lean_dec_ref_known(v___x_2133_, 1);
lean_dec_ref(v___x_2131_);
lean_dec(v_a_2127_);
v___x_2136_ = lean_box(0);
if (v_isShared_2130_ == 0)
{
lean_ctor_set(v___x_2129_, 0, v___x_2136_);
v___x_2138_ = v___x_2129_;
goto v_reusejp_2137_;
}
else
{
lean_object* v_reuseFailAlloc_2139_; 
v_reuseFailAlloc_2139_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2139_, 0, v___x_2136_);
v___x_2138_ = v_reuseFailAlloc_2139_;
goto v_reusejp_2137_;
}
v_reusejp_2137_:
{
return v___x_2138_;
}
}
else
{
lean_del_object(v___x_2129_);
v___y_2078_ = v_a_2127_;
v___y_2079_ = v___x_2134_;
v___y_2080_ = v___y_2118_;
v___y_2081_ = v_fileName_2123_;
v___y_2082_ = v___x_2131_;
v___y_2083_ = v___y_2120_;
v___y_2084_ = v___x_2133_;
v_toCold_2085_ = v___y_2116_;
v___y_2086_ = v___y_2075_;
goto v___jp_2077_;
}
}
}
}
v___jp_2141_:
{
lean_object* v___x_2149_; 
v___x_2149_ = l_Lean_Syntax_getTailPos_x3f(v___y_2145_, v___y_2147_);
lean_dec(v___y_2145_);
if (!lean_is_scalar(v___x_2149_))
{
lean_object* v_val_2150_; 
v_val_2150_ = lean_ctor_get(v___x_2149_, 0);
lean_inc(v_val_2150_);
lean_dec_ref_known(v___x_2149_, 1);
v___y_2115_ = v___y_2142_;
v___y_2116_ = v___y_2143_;
v___y_2117_ = v___y_2148_;
v___y_2118_ = v___y_2146_;
v___y_2119_ = v___y_2143_;
v___y_2120_ = v___y_2147_;
v___y_2121_ = v___y_2144_;
v___y_2122_ = v_val_2150_;
goto v___jp_2114_;
}
else
{
lean_inc(v___y_2148_);
v___y_2115_ = v___y_2142_;
v___y_2116_ = v___y_2143_;
v___y_2117_ = v___y_2148_;
v___y_2118_ = v___y_2146_;
v___y_2119_ = v___y_2143_;
v___y_2120_ = v___y_2147_;
v___y_2121_ = v___y_2144_;
v___y_2122_ = v___y_2148_;
goto v___jp_2114_;
}
}
v___jp_2151_:
{
lean_object* v_toCold_2154_; lean_object* v_ref_2155_; uint8_t v_suppressElabErrors_2156_; lean_object* v___x_2157_; lean_object* v___f_2158_; lean_object* v_ref_2159_; lean_object* v___x_2160_; 
v_toCold_2154_ = lean_ctor_get(v___y_2074_, 0);
v_ref_2155_ = lean_ctor_get(v___y_2074_, 2);
v_suppressElabErrors_2156_ = lean_ctor_get_uint8(v___y_2074_, sizeof(void*)*3 + 2);
v___x_2157_ = lean_box(v_suppressElabErrors_2156_);
v___f_2158_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1_spec__2_spec__6___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2158_, 0, v___x_2157_);
v_ref_2159_ = l_Lean_replaceRef(v_ref_2068_, v_ref_2155_);
v___x_2160_ = l_Lean_Syntax_getPos_x3f(v_ref_2159_, v___y_2152_);
if (!lean_is_scalar(v___x_2160_))
{
lean_object* v_val_2162_; 
v_val_2162_ = lean_ctor_get(v___x_2160_, 0);
lean_inc(v_val_2162_);
lean_dec_ref_known(v___x_2160_, 1);
v___y_2142_ = v___f_2158_;
v___y_2143_ = v_toCold_2154_;
v___y_2144_ = v_suppressElabErrors_2156_;
v___y_2145_ = v_ref_2159_;
v___y_2146_ = v___y_2153_;
v___y_2147_ = v___y_2152_;
v___y_2148_ = v_val_2162_;
goto v___jp_2141_;
}
else
{
lean_object* v___x_2161_; 
v___x_2161_ = lean_unsigned_to_nat(0u);
v___y_2142_ = v___f_2158_;
v___y_2143_ = v_toCold_2154_;
v___y_2144_ = v_suppressElabErrors_2156_;
v___y_2145_ = v_ref_2159_;
v___y_2146_ = v___y_2153_;
v___y_2147_ = v___y_2152_;
v___y_2148_ = v___x_2161_;
goto v___jp_2141_;
}
}
v___jp_2164_:
{
uint8_t v___x_2166_; uint8_t v___x_2167_; 
v___x_2166_ = 1;
v___x_2167_ = l_Lean_instBEqMessageSeverity_beq(v_severity_2070_, v___x_2166_);
if (v___x_2167_ == 0)
{
v___y_2152_ = v___y_2165_;
v___y_2153_ = v_severity_2070_;
goto v___jp_2151_;
}
else
{
lean_object* v___x_2168_; lean_object* v___x_2169_; uint8_t v___x_2170_; 
v___x_2168_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_2074_);
v___x_2169_ = l_Lean_warningAsError;
v___x_2170_ = l_Lean_Option_get___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6(v___x_2168_, v___x_2169_);
lean_dec_ref(v___x_2168_);
if (v___x_2170_ == 0)
{
v___y_2152_ = v___y_2165_;
v___y_2153_ = v_severity_2070_;
goto v___jp_2151_;
}
else
{
v___y_2152_ = v___y_2165_;
v___y_2153_ = v___x_2163_;
goto v___jp_2151_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__43_spec__47_spec__50___boxed(lean_object* v_ref_2175_, lean_object* v_msgData_2176_, lean_object* v_severity_2177_, lean_object* v_isSilent_2178_, lean_object* v___y_2179_, lean_object* v___y_2180_, lean_object* v___y_2181_, lean_object* v___y_2182_, lean_object* v___y_2183_){
_start:
{
uint8_t v_severity_boxed_2184_; uint8_t v_isSilent_boxed_2185_; lean_object* v_res_2186_; 
v_severity_boxed_2184_ = lean_unbox(v_severity_2177_);
v_isSilent_boxed_2185_ = lean_unbox(v_isSilent_2178_);
v_res_2186_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__43_spec__47_spec__50(v_ref_2175_, v_msgData_2176_, v_severity_boxed_2184_, v_isSilent_boxed_2185_, v___y_2179_, v___y_2180_, v___y_2181_, v___y_2182_);
lean_dec(v___y_2182_);
lean_dec_ref(v___y_2181_);
lean_dec(v___y_2180_);
lean_dec_ref(v___y_2179_);
lean_dec(v_ref_2175_);
return v_res_2186_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__43_spec__47(lean_object* v_msgData_2187_, uint8_t v_severity_2188_, uint8_t v_isSilent_2189_, lean_object* v___y_2190_, lean_object* v___y_2191_, lean_object* v___y_2192_, lean_object* v___y_2193_){
_start:
{
lean_object* v_ref_2195_; lean_object* v___x_2196_; 
v_ref_2195_ = lean_ctor_get(v___y_2192_, 2);
v___x_2196_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__43_spec__47_spec__50(v_ref_2195_, v_msgData_2187_, v_severity_2188_, v_isSilent_2189_, v___y_2190_, v___y_2191_, v___y_2192_, v___y_2193_);
return v___x_2196_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__43_spec__47___boxed(lean_object* v_msgData_2197_, lean_object* v_severity_2198_, lean_object* v_isSilent_2199_, lean_object* v___y_2200_, lean_object* v___y_2201_, lean_object* v___y_2202_, lean_object* v___y_2203_, lean_object* v___y_2204_){
_start:
{
uint8_t v_severity_boxed_2205_; uint8_t v_isSilent_boxed_2206_; lean_object* v_res_2207_; 
v_severity_boxed_2205_ = lean_unbox(v_severity_2198_);
v_isSilent_boxed_2206_ = lean_unbox(v_isSilent_2199_);
v_res_2207_ = l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__43_spec__47(v_msgData_2197_, v_severity_boxed_2205_, v_isSilent_boxed_2206_, v___y_2200_, v___y_2201_, v___y_2202_, v___y_2203_);
lean_dec(v___y_2203_);
lean_dec_ref(v___y_2202_);
lean_dec(v___y_2201_);
lean_dec_ref(v___y_2200_);
return v_res_2207_;
}
}
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__43(lean_object* v_msgData_2208_, lean_object* v___y_2209_, lean_object* v___y_2210_, lean_object* v___y_2211_, lean_object* v___y_2212_){
_start:
{
uint8_t v___x_2214_; uint8_t v___x_2215_; lean_object* v___x_2216_; 
v___x_2214_ = 1;
v___x_2215_ = 0;
v___x_2216_ = l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__43_spec__47(v_msgData_2208_, v___x_2214_, v___x_2215_, v___y_2209_, v___y_2210_, v___y_2211_, v___y_2212_);
return v___x_2216_;
}
}
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__43___boxed(lean_object* v_msgData_2217_, lean_object* v___y_2218_, lean_object* v___y_2219_, lean_object* v___y_2220_, lean_object* v___y_2221_, lean_object* v___y_2222_){
_start:
{
lean_object* v_res_2223_; 
v_res_2223_ = l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__43(v_msgData_2217_, v___y_2218_, v___y_2219_, v___y_2220_, v___y_2221_);
lean_dec(v___y_2221_);
lean_dec_ref(v___y_2220_);
lean_dec(v___y_2219_);
lean_dec_ref(v___y_2218_);
return v_res_2223_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__42___redArg(lean_object* v_opt_2224_, lean_object* v___y_2225_){
_start:
{
lean_object* v___x_2227_; uint8_t v___x_2228_; lean_object* v___x_2229_; lean_object* v___x_2230_; 
v___x_2227_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_2225_);
v___x_2228_ = l_Lean_Option_get___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6(v___x_2227_, v_opt_2224_);
lean_dec_ref(v___x_2227_);
v___x_2229_ = lean_box(v___x_2228_);
v___x_2230_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2230_, 0, v___x_2229_);
return v___x_2230_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__42___redArg___boxed(lean_object* v_opt_2231_, lean_object* v___y_2232_, lean_object* v___y_2233_){
_start:
{
lean_object* v_res_2234_; 
v_res_2234_ = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__42___redArg(v_opt_2231_, v___y_2232_);
lean_dec_ref(v___y_2232_);
lean_dec_ref(v_opt_2231_);
return v_res_2234_;
}
}
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39(lean_object* v_id_2235_, lean_object* v___y_2236_, lean_object* v___y_2237_, lean_object* v___y_2238_, lean_object* v___y_2239_){
_start:
{
lean_object* v___x_2241_; lean_object* v_env_2242_; lean_object* v___x_2243_; lean_object* v___x_2244_; lean_object* v_a_2245_; lean_object* v___x_2247_; uint8_t v_isShared_2248_; uint8_t v_isSharedCheck_2264_; 
v___x_2241_ = lean_st_ref_get(v___y_2239_);
v_env_2242_ = lean_ctor_get(v___x_2241_, 0);
lean_inc_ref(v_env_2242_);
lean_dec(v___x_2241_);
v___x_2243_ = l_Lean_ResolveName_backward_privateInPublic_warn;
v___x_2244_ = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__42___redArg(v___x_2243_, v___y_2238_);
v_a_2245_ = lean_ctor_get(v___x_2244_, 0);
v_isSharedCheck_2264_ = !lean_is_exclusive(v___x_2244_);
if (v_isSharedCheck_2264_ == 0)
{
v___x_2247_ = v___x_2244_;
v_isShared_2248_ = v_isSharedCheck_2264_;
goto v_resetjp_2246_;
}
else
{
lean_inc(v_a_2245_);
lean_dec(v___x_2244_);
v___x_2247_ = lean_box(0);
v_isShared_2248_ = v_isSharedCheck_2264_;
goto v_resetjp_2246_;
}
v_resetjp_2246_:
{
uint8_t v_isExporting_2254_; 
v_isExporting_2254_ = lean_ctor_get_uint8(v_env_2242_, sizeof(void*)*13);
lean_dec_ref(v_env_2242_);
if (v_isExporting_2254_ == 0)
{
lean_dec(v_a_2245_);
lean_dec(v_id_2235_);
goto v___jp_2249_;
}
else
{
uint8_t v___x_2255_; 
v___x_2255_ = l_Lean_isPrivateName(v_id_2235_);
if (v___x_2255_ == 0)
{
lean_dec(v_a_2245_);
lean_dec(v_id_2235_);
goto v___jp_2249_;
}
else
{
uint8_t v___x_2256_; 
v___x_2256_ = lean_unbox(v_a_2245_);
lean_dec(v_a_2245_);
if (v___x_2256_ == 0)
{
lean_dec(v_id_2235_);
goto v___jp_2249_;
}
else
{
lean_object* v___x_2257_; uint8_t v___x_2258_; lean_object* v___x_2259_; lean_object* v___x_2260_; lean_object* v___x_2261_; lean_object* v___x_2262_; lean_object* v___x_2263_; 
lean_del_object(v___x_2247_);
v___x_2257_ = lean_obj_once(&l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__1, &l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__1_once, _init_l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__1);
v___x_2258_ = 0;
v___x_2259_ = l_Lean_MessageData_ofConstName(v_id_2235_, v___x_2258_);
v___x_2260_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2260_, 0, v___x_2257_);
lean_ctor_set(v___x_2260_, 1, v___x_2259_);
v___x_2261_ = lean_obj_once(&l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__3, &l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__3_once, _init_l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41___closed__3);
v___x_2262_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2262_, 0, v___x_2260_);
lean_ctor_set(v___x_2262_, 1, v___x_2261_);
v___x_2263_ = l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__43(v___x_2262_, v___y_2236_, v___y_2237_, v___y_2238_, v___y_2239_);
return v___x_2263_;
}
}
}
v___jp_2249_:
{
lean_object* v___x_2250_; lean_object* v___x_2252_; 
v___x_2250_ = lean_box(0);
if (v_isShared_2248_ == 0)
{
lean_ctor_set(v___x_2247_, 0, v___x_2250_);
v___x_2252_ = v___x_2247_;
goto v_reusejp_2251_;
}
else
{
lean_object* v_reuseFailAlloc_2253_; 
v_reuseFailAlloc_2253_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2253_, 0, v___x_2250_);
v___x_2252_ = v_reuseFailAlloc_2253_;
goto v_reusejp_2251_;
}
v_reusejp_2251_:
{
return v___x_2252_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39___boxed(lean_object* v_id_2265_, lean_object* v___y_2266_, lean_object* v___y_2267_, lean_object* v___y_2268_, lean_object* v___y_2269_, lean_object* v___y_2270_){
_start:
{
lean_object* v_res_2271_; 
v_res_2271_ = l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39(v_id_2265_, v___y_2266_, v___y_2267_, v___y_2268_, v___y_2269_);
lean_dec(v___y_2269_);
lean_dec_ref(v___y_2268_);
lean_dec(v___y_2267_);
lean_dec_ref(v___y_2266_);
return v_res_2271_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32(lean_object* v_id_2272_, uint8_t v_enableLog_2273_, lean_object* v___y_2274_, lean_object* v___y_2275_, lean_object* v___y_2276_, lean_object* v___y_2277_){
_start:
{
lean_object* v___x_2279_; lean_object* v_toCold_2280_; lean_object* v_env_2281_; lean_object* v_currNamespace_2282_; lean_object* v_openDecls_2283_; lean_object* v___x_2284_; lean_object* v_res_2285_; lean_object* v___x_2286_; 
v___x_2279_ = lean_st_ref_get(v___y_2277_);
v_toCold_2280_ = lean_ctor_get(v___y_2276_, 0);
v_env_2281_ = lean_ctor_get(v___x_2279_, 0);
lean_inc_ref(v_env_2281_);
lean_dec(v___x_2279_);
v_currNamespace_2282_ = lean_ctor_get(v_toCold_2280_, 4);
v_openDecls_2283_ = lean_ctor_get(v_toCold_2280_, 5);
v___x_2284_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_2276_);
lean_inc(v_openDecls_2283_);
lean_inc(v_currNamespace_2282_);
v_res_2285_ = l_Lean_ResolveName_resolveGlobalName(v_env_2281_, v___x_2284_, v_currNamespace_2282_, v_openDecls_2283_, v_id_2272_);
lean_dec_ref(v___x_2284_);
lean_dec_ref(v_env_2281_);
v___x_2286_ = lean_st_ref_get(v___y_2277_);
if (v_enableLog_2273_ == 0)
{
lean_object* v___x_2287_; 
lean_dec(v___x_2286_);
v___x_2287_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2287_, 0, v_res_2285_);
return v___x_2287_;
}
else
{
lean_object* v_env_2288_; uint8_t v_isExporting_2289_; 
v_env_2288_ = lean_ctor_get(v___x_2286_, 0);
lean_inc_ref(v_env_2288_);
lean_dec(v___x_2286_);
v_isExporting_2289_ = lean_ctor_get_uint8(v_env_2288_, sizeof(void*)*13);
lean_dec_ref(v_env_2288_);
if (v_isExporting_2289_ == 0)
{
lean_object* v___x_2290_; 
v___x_2290_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2290_, 0, v_res_2285_);
return v___x_2290_;
}
else
{
lean_object* v___x_2291_; 
v___x_2291_ = l_List_find_x3f___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__40(v_res_2285_);
if (lean_obj_tag(v___x_2291_) == 1)
{
lean_object* v_val_2292_; lean_object* v_fst_2293_; lean_object* v___x_2294_; 
v_val_2292_ = lean_ctor_get(v___x_2291_, 0);
lean_inc(v_val_2292_);
lean_dec_ref_known(v___x_2291_, 1);
v_fst_2293_ = lean_ctor_get(v_val_2292_, 0);
lean_inc(v_fst_2293_);
lean_dec(v_val_2292_);
v___x_2294_ = l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39(v_fst_2293_, v___y_2274_, v___y_2275_, v___y_2276_, v___y_2277_);
if (lean_ptr_tag(v___x_2294_) == 0)
{
lean_object* v___x_2296_; uint8_t v_isShared_2297_; uint8_t v_isSharedCheck_2301_; 
v_isSharedCheck_2301_ = !lean_is_exclusive(v___x_2294_);
if (v_isSharedCheck_2301_ == 0)
{
lean_object* v_unused_2302_; 
v_unused_2302_ = lean_ctor_get(v___x_2294_, 0);
lean_dec(v_unused_2302_);
v___x_2296_ = v___x_2294_;
v_isShared_2297_ = v_isSharedCheck_2301_;
goto v_resetjp_2295_;
}
else
{
lean_dec(v___x_2294_);
v___x_2296_ = lean_box(0);
v_isShared_2297_ = v_isSharedCheck_2301_;
goto v_resetjp_2295_;
}
v_resetjp_2295_:
{
lean_object* v___x_2299_; 
if (v_isShared_2297_ == 0)
{
lean_ctor_set(v___x_2296_, 0, v_res_2285_);
v___x_2299_ = v___x_2296_;
goto v_reusejp_2298_;
}
else
{
lean_object* v_reuseFailAlloc_2300_; 
v_reuseFailAlloc_2300_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2300_, 0, v_res_2285_);
v___x_2299_ = v_reuseFailAlloc_2300_;
goto v_reusejp_2298_;
}
v_reusejp_2298_:
{
return v___x_2299_;
}
}
}
else
{
lean_object* v_a_2303_; lean_object* v___x_2305_; uint8_t v_isShared_2306_; uint8_t v_isSharedCheck_2310_; 
lean_dec(v_res_2285_);
v_a_2303_ = lean_ctor_get(v___x_2294_, 0);
v_isSharedCheck_2310_ = !lean_is_exclusive(v___x_2294_);
if (v_isSharedCheck_2310_ == 0)
{
v___x_2305_ = v___x_2294_;
v_isShared_2306_ = v_isSharedCheck_2310_;
goto v_resetjp_2304_;
}
else
{
lean_inc(v_a_2303_);
lean_dec(v___x_2294_);
v___x_2305_ = lean_box(0);
v_isShared_2306_ = v_isSharedCheck_2310_;
goto v_resetjp_2304_;
}
v_resetjp_2304_:
{
lean_object* v___x_2308_; 
if (v_isShared_2306_ == 0)
{
v___x_2308_ = v___x_2305_;
goto v_reusejp_2307_;
}
else
{
lean_object* v_reuseFailAlloc_2309_; 
v_reuseFailAlloc_2309_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2309_, 0, v_a_2303_);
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
else
{
lean_object* v___x_2311_; 
lean_dec(v___x_2291_);
v___x_2311_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2311_, 0, v_res_2285_);
return v___x_2311_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32___boxed(lean_object* v_id_2312_, lean_object* v_enableLog_2313_, lean_object* v___y_2314_, lean_object* v___y_2315_, lean_object* v___y_2316_, lean_object* v___y_2317_, lean_object* v___y_2318_){
_start:
{
uint8_t v_enableLog_boxed_2319_; lean_object* v_res_2320_; 
v_enableLog_boxed_2319_ = lean_unbox(v_enableLog_2313_);
v_res_2320_ = l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32(v_id_2312_, v_enableLog_boxed_2319_, v___y_2314_, v___y_2315_, v___y_2316_, v___y_2317_);
lean_dec(v___y_2317_);
lean_dec_ref(v___y_2316_);
lean_dec(v___y_2315_);
lean_dec_ref(v___y_2314_);
return v_res_2320_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25(lean_object* v_view_2321_, lean_object* v_findLocalDecl_x3f_2322_, lean_object* v_n_2323_, lean_object* v_projs_2324_, lean_object* v_auxDecl_x3f_2325_, lean_object* v___y_2326_, lean_object* v___y_2327_, lean_object* v___y_2328_, lean_object* v___y_2329_){
_start:
{
lean_object* v___y_2332_; lean_object* v___y_2333_; lean_object* v_auxDecl_x3f_2339_; lean_object* v_imported_2370_; lean_object* v_ctx_2371_; lean_object* v_scopes_2372_; lean_object* v___x_2373_; lean_object* v___x_2374_; 
v_imported_2370_ = lean_ctor_get(v_view_2321_, 1);
v_ctx_2371_ = lean_ctor_get(v_view_2321_, 2);
v_scopes_2372_ = lean_ctor_get(v_view_2321_, 3);
lean_inc(v_scopes_2372_);
lean_inc(v_ctx_2371_);
lean_inc(v_imported_2370_);
lean_inc(v_n_2323_);
v___x_2373_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2373_, 0, v_n_2323_);
lean_ctor_set(v___x_2373_, 1, v_imported_2370_);
lean_ctor_set(v___x_2373_, 2, v_ctx_2371_);
lean_ctor_set(v___x_2373_, 3, v_scopes_2372_);
lean_inc_ref(v_findLocalDecl_x3f_2322_);
v___x_2374_ = lean_apply_1(v_findLocalDecl_x3f_2322_, v___x_2373_);
if (lean_obj_tag(v___x_2374_) == 1)
{
lean_object* v_val_2375_; lean_object* v___x_2377_; uint8_t v_isShared_2378_; uint8_t v_isSharedCheck_2390_; 
v_val_2375_ = lean_ctor_get(v___x_2374_, 0);
v_isSharedCheck_2390_ = !lean_is_exclusive(v___x_2374_);
if (v_isSharedCheck_2390_ == 0)
{
v___x_2377_ = v___x_2374_;
v_isShared_2378_ = v_isSharedCheck_2390_;
goto v_resetjp_2376_;
}
else
{
lean_inc(v_val_2375_);
lean_dec(v___x_2374_);
v___x_2377_ = lean_box(0);
v_isShared_2378_ = v_isSharedCheck_2390_;
goto v_resetjp_2376_;
}
v_resetjp_2376_:
{
uint8_t v___x_2379_; 
v___x_2379_ = l_Lean_LocalDecl_isAuxDecl(v_val_2375_);
if (v___x_2379_ == 0)
{
lean_object* v___x_2380_; lean_object* v___x_2381_; lean_object* v___x_2383_; 
lean_dec(v_auxDecl_x3f_2325_);
lean_dec(v_n_2323_);
lean_dec_ref(v_findLocalDecl_x3f_2322_);
lean_dec_ref(v_view_2321_);
v___x_2380_ = l_Lean_LocalDecl_toExpr(v_val_2375_);
v___x_2381_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2381_, 0, v___x_2380_);
lean_ctor_set(v___x_2381_, 1, v_projs_2324_);
if (v_isShared_2378_ == 0)
{
lean_ctor_set(v___x_2377_, 0, v___x_2381_);
v___x_2383_ = v___x_2377_;
goto v_reusejp_2382_;
}
else
{
lean_object* v_reuseFailAlloc_2385_; 
v_reuseFailAlloc_2385_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2385_, 0, v___x_2381_);
v___x_2383_ = v_reuseFailAlloc_2385_;
goto v_reusejp_2382_;
}
v_reusejp_2382_:
{
lean_object* v___x_2384_; 
v___x_2384_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2384_, 0, v___x_2383_);
return v___x_2384_;
}
}
else
{
if (!lean_is_scalar(v_auxDecl_x3f_2325_))
{
lean_del_object(v___x_2377_);
lean_dec(v_val_2375_);
v_auxDecl_x3f_2339_ = v_auxDecl_x3f_2325_;
goto v___jp_2338_;
}
else
{
lean_object* v___x_2386_; lean_object* v___x_2388_; 
lean_inc(v_projs_2324_);
v___x_2386_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2386_, 0, v_val_2375_);
lean_ctor_set(v___x_2386_, 1, v_projs_2324_);
if (v_isShared_2378_ == 0)
{
lean_ctor_set(v___x_2377_, 0, v___x_2386_);
v___x_2388_ = v___x_2377_;
goto v_reusejp_2387_;
}
else
{
lean_object* v_reuseFailAlloc_2389_; 
v_reuseFailAlloc_2389_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2389_, 0, v___x_2386_);
v___x_2388_ = v_reuseFailAlloc_2389_;
goto v_reusejp_2387_;
}
v_reusejp_2387_:
{
v_auxDecl_x3f_2339_ = v___x_2388_;
goto v___jp_2338_;
}
}
}
}
}
else
{
lean_dec(v___x_2374_);
v_auxDecl_x3f_2339_ = v_auxDecl_x3f_2325_;
goto v___jp_2338_;
}
v___jp_2331_:
{
lean_object* v___x_2334_; lean_object* v___x_2335_; lean_object* v___x_2336_; lean_object* v___x_2337_; 
v___x_2334_ = l_Lean_LocalDecl_toExpr(v___y_2333_);
v___x_2335_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2335_, 0, v___x_2334_);
lean_ctor_set(v___x_2335_, 1, v___y_2332_);
v___x_2336_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2336_, 0, v___x_2335_);
v___x_2337_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2337_, 0, v___x_2336_);
return v___x_2337_;
}
v___jp_2338_:
{
if (lean_obj_tag(v_n_2323_) == 1)
{
lean_object* v_pre_2340_; lean_object* v_str_2341_; lean_object* v___x_2342_; 
v_pre_2340_ = lean_ctor_get(v_n_2323_, 0);
lean_inc(v_pre_2340_);
v_str_2341_ = lean_ctor_get(v_n_2323_, 1);
lean_inc_ref(v_str_2341_);
lean_dec_ref_known(v_n_2323_, 2);
v___x_2342_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2342_, 0, v_str_2341_);
lean_ctor_set(v___x_2342_, 1, v_projs_2324_);
v_n_2323_ = v_pre_2340_;
v_projs_2324_ = v___x_2342_;
v_auxDecl_x3f_2325_ = v_auxDecl_x3f_2339_;
goto _start;
}
else
{
lean_dec(v_projs_2324_);
lean_dec(v_n_2323_);
lean_dec_ref(v_findLocalDecl_x3f_2322_);
if (lean_obj_tag(v_auxDecl_x3f_2339_) == 1)
{
lean_object* v_val_2344_; lean_object* v_fst_2345_; lean_object* v_snd_2346_; uint8_t v___x_2347_; 
v_val_2344_ = lean_ctor_get(v_auxDecl_x3f_2339_, 0);
lean_inc(v_val_2344_);
lean_dec_ref_known(v_auxDecl_x3f_2339_, 1);
v_fst_2345_ = lean_ctor_get(v_val_2344_, 0);
lean_inc(v_fst_2345_);
v_snd_2346_ = lean_ctor_get(v_val_2344_, 1);
lean_inc(v_snd_2346_);
lean_dec(v_val_2344_);
v___x_2347_ = l_List_isEmpty___redArg(v_snd_2346_);
if (v___x_2347_ == 0)
{
lean_object* v___x_2348_; lean_object* v___x_2349_; 
v___x_2348_ = l_Lean_MacroScopesView_review(v_view_2321_);
v___x_2349_ = l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32(v___x_2348_, v___x_2347_, v___y_2326_, v___y_2327_, v___y_2328_, v___y_2329_);
if (lean_ptr_tag(v___x_2349_) == 0)
{
lean_object* v_a_2350_; lean_object* v___x_2352_; uint8_t v_isShared_2353_; uint8_t v_isSharedCheck_2359_; 
v_a_2350_ = lean_ctor_get(v___x_2349_, 0);
v_isSharedCheck_2359_ = !lean_is_exclusive(v___x_2349_);
if (v_isSharedCheck_2359_ == 0)
{
v___x_2352_ = v___x_2349_;
v_isShared_2353_ = v_isSharedCheck_2359_;
goto v_resetjp_2351_;
}
else
{
lean_inc(v_a_2350_);
lean_dec(v___x_2349_);
v___x_2352_ = lean_box(0);
v_isShared_2353_ = v_isSharedCheck_2359_;
goto v_resetjp_2351_;
}
v_resetjp_2351_:
{
uint8_t v___x_2354_; 
v___x_2354_ = l_List_any___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__33(v_snd_2346_, v_a_2350_);
lean_dec(v_a_2350_);
if (v___x_2354_ == 0)
{
lean_del_object(v___x_2352_);
v___y_2332_ = v_snd_2346_;
v___y_2333_ = v_fst_2345_;
goto v___jp_2331_;
}
else
{
lean_object* v___x_2355_; lean_object* v___x_2357_; 
lean_dec(v_snd_2346_);
lean_dec(v_fst_2345_);
v___x_2355_ = lean_box(0);
if (v_isShared_2353_ == 0)
{
lean_ctor_set(v___x_2352_, 0, v___x_2355_);
v___x_2357_ = v___x_2352_;
goto v_reusejp_2356_;
}
else
{
lean_object* v_reuseFailAlloc_2358_; 
v_reuseFailAlloc_2358_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2358_, 0, v___x_2355_);
v___x_2357_ = v_reuseFailAlloc_2358_;
goto v_reusejp_2356_;
}
v_reusejp_2356_:
{
return v___x_2357_;
}
}
}
}
else
{
lean_object* v_a_2360_; lean_object* v___x_2362_; uint8_t v_isShared_2363_; uint8_t v_isSharedCheck_2367_; 
lean_dec(v_snd_2346_);
lean_dec(v_fst_2345_);
v_a_2360_ = lean_ctor_get(v___x_2349_, 0);
v_isSharedCheck_2367_ = !lean_is_exclusive(v___x_2349_);
if (v_isSharedCheck_2367_ == 0)
{
v___x_2362_ = v___x_2349_;
v_isShared_2363_ = v_isSharedCheck_2367_;
goto v_resetjp_2361_;
}
else
{
lean_inc(v_a_2360_);
lean_dec(v___x_2349_);
v___x_2362_ = lean_box(0);
v_isShared_2363_ = v_isSharedCheck_2367_;
goto v_resetjp_2361_;
}
v_resetjp_2361_:
{
lean_object* v___x_2365_; 
if (v_isShared_2363_ == 0)
{
v___x_2365_ = v___x_2362_;
goto v_reusejp_2364_;
}
else
{
lean_object* v_reuseFailAlloc_2366_; 
v_reuseFailAlloc_2366_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2366_, 0, v_a_2360_);
v___x_2365_ = v_reuseFailAlloc_2366_;
goto v_reusejp_2364_;
}
v_reusejp_2364_:
{
return v___x_2365_;
}
}
}
}
else
{
lean_dec_ref(v_view_2321_);
v___y_2332_ = v_snd_2346_;
v___y_2333_ = v_fst_2345_;
goto v___jp_2331_;
}
}
else
{
lean_object* v___x_2368_; lean_object* v___x_2369_; 
lean_dec(v_auxDecl_x3f_2339_);
lean_dec_ref(v_view_2321_);
v___x_2368_ = lean_box(0);
v___x_2369_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2369_, 0, v___x_2368_);
return v___x_2369_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25___boxed(lean_object* v_view_2391_, lean_object* v_findLocalDecl_x3f_2392_, lean_object* v_n_2393_, lean_object* v_projs_2394_, lean_object* v_auxDecl_x3f_2395_, lean_object* v___y_2396_, lean_object* v___y_2397_, lean_object* v___y_2398_, lean_object* v___y_2399_, lean_object* v___y_2400_){
_start:
{
lean_object* v_res_2401_; 
v_res_2401_ = l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25(v_view_2391_, v_findLocalDecl_x3f_2392_, v_n_2393_, v_projs_2394_, v_auxDecl_x3f_2395_, v___y_2396_, v___y_2397_, v___y_2398_, v___y_2399_);
lean_dec(v___y_2399_);
lean_dec_ref(v___y_2398_);
lean_dec(v___y_2397_);
lean_dec_ref(v___y_2396_);
return v_res_2401_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20(lean_object* v_view_2402_, lean_object* v_decls_2403_, lean_object* v_auxDeclToFullName_2404_, lean_object* v___y_2405_, lean_object* v___y_2406_, lean_object* v___y_2407_, lean_object* v___y_2408_){
_start:
{
lean_object* v_toCold_2410_; lean_object* v_currNamespace_2411_; lean_object* v_name_2412_; lean_object* v_findLocalDecl_x3f_2413_; lean_object* v___x_2414_; lean_object* v___x_2415_; lean_object* v___x_2416_; 
v_toCold_2410_ = lean_ctor_get(v___y_2407_, 0);
v_currNamespace_2411_ = lean_ctor_get(v_toCold_2410_, 4);
v_name_2412_ = lean_ctor_get(v_view_2402_, 0);
lean_inc(v_name_2412_);
lean_inc(v_currNamespace_2411_);
v_findLocalDecl_x3f_2413_ = lean_alloc_closure((void*)(l_Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20___lam__0___boxed), 4, 3);
lean_closure_set(v_findLocalDecl_x3f_2413_, 0, v_auxDeclToFullName_2404_);
lean_closure_set(v_findLocalDecl_x3f_2413_, 1, v_currNamespace_2411_);
lean_closure_set(v_findLocalDecl_x3f_2413_, 2, v_decls_2403_);
v___x_2414_ = lean_box(0);
v___x_2415_ = lean_box(0);
v___x_2416_ = l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25(v_view_2402_, v_findLocalDecl_x3f_2413_, v_name_2412_, v___x_2414_, v___x_2415_, v___y_2405_, v___y_2406_, v___y_2407_, v___y_2408_);
return v___x_2416_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20___boxed(lean_object* v_view_2417_, lean_object* v_decls_2418_, lean_object* v_auxDeclToFullName_2419_, lean_object* v___y_2420_, lean_object* v___y_2421_, lean_object* v___y_2422_, lean_object* v___y_2423_, lean_object* v___y_2424_){
_start:
{
lean_object* v_res_2425_; 
v_res_2425_ = l_Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20(v_view_2417_, v_decls_2418_, v_auxDeclToFullName_2419_, v___y_2420_, v___y_2421_, v___y_2422_, v___y_2423_);
lean_dec(v___y_2423_);
lean_dec_ref(v___y_2422_);
lean_dec(v___y_2421_);
lean_dec_ref(v___y_2420_);
return v_res_2425_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14(lean_object* v_n_2426_, lean_object* v___y_2427_, lean_object* v___y_2428_, lean_object* v___y_2429_, lean_object* v___y_2430_){
_start:
{
lean_object* v_lctx_2432_; lean_object* v_decls_2433_; lean_object* v_auxDeclToFullName_2434_; lean_object* v___x_2435_; lean_object* v___x_2436_; 
v_lctx_2432_ = lean_ctor_get(v___y_2427_, 2);
v_decls_2433_ = lean_ctor_get(v_lctx_2432_, 1);
v_auxDeclToFullName_2434_ = lean_ctor_get(v_lctx_2432_, 2);
v___x_2435_ = l_Lean_extractMacroScopes(v_n_2426_);
lean_inc(v_auxDeclToFullName_2434_);
lean_inc_ref(v_decls_2433_);
v___x_2436_ = l_Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20(v___x_2435_, v_decls_2433_, v_auxDeclToFullName_2434_, v___y_2427_, v___y_2428_, v___y_2429_, v___y_2430_);
return v___x_2436_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14___boxed(lean_object* v_n_2437_, lean_object* v___y_2438_, lean_object* v___y_2439_, lean_object* v___y_2440_, lean_object* v___y_2441_, lean_object* v___y_2442_){
_start:
{
lean_object* v_res_2443_; 
v_res_2443_ = l_Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14(v_n_2437_, v___y_2438_, v___y_2439_, v___y_2440_, v___y_2441_);
lean_dec(v___y_2441_);
lean_dec_ref(v___y_2440_);
lean_dec(v___y_2439_);
lean_dec_ref(v___y_2438_);
return v_res_2443_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7___lam__0(uint8_t v___x_2444_, lean_object* v_n_2445_, lean_object* v___y_2446_, lean_object* v___y_2447_, lean_object* v___y_2448_, lean_object* v___y_2449_){
_start:
{
lean_object* v___x_2451_; 
v___x_2451_ = l_Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14(v_n_2445_, v___y_2446_, v___y_2447_, v___y_2448_, v___y_2449_);
if (lean_ptr_tag(v___x_2451_) == 0)
{
lean_object* v_a_2452_; lean_object* v___x_2454_; uint8_t v_isShared_2455_; uint8_t v_isSharedCheck_2465_; 
v_a_2452_ = lean_ctor_get(v___x_2451_, 0);
v_isSharedCheck_2465_ = !lean_is_exclusive(v___x_2451_);
if (v_isSharedCheck_2465_ == 0)
{
v___x_2454_ = v___x_2451_;
v_isShared_2455_ = v_isSharedCheck_2465_;
goto v_resetjp_2453_;
}
else
{
lean_inc(v_a_2452_);
lean_dec(v___x_2451_);
v___x_2454_ = lean_box(0);
v_isShared_2455_ = v_isSharedCheck_2465_;
goto v_resetjp_2453_;
}
v_resetjp_2453_:
{
if (!lean_is_scalar(v_a_2452_))
{
lean_object* v___x_2461_; lean_object* v___x_2463_; 
lean_dec_ref_known(v_a_2452_, 1);
v___x_2461_ = lean_box(v___x_2444_);
if (v_isShared_2455_ == 0)
{
lean_ctor_set(v___x_2454_, 0, v___x_2461_);
v___x_2463_ = v___x_2454_;
goto v_reusejp_2462_;
}
else
{
lean_object* v_reuseFailAlloc_2464_; 
v_reuseFailAlloc_2464_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2464_, 0, v___x_2461_);
v___x_2463_ = v_reuseFailAlloc_2464_;
goto v_reusejp_2462_;
}
v_reusejp_2462_:
{
return v___x_2463_;
}
}
else
{
uint8_t v___x_2456_; lean_object* v___x_2457_; lean_object* v___x_2459_; 
v___x_2456_ = 1;
v___x_2457_ = lean_box(v___x_2456_);
if (v_isShared_2455_ == 0)
{
lean_ctor_set(v___x_2454_, 0, v___x_2457_);
v___x_2459_ = v___x_2454_;
goto v_reusejp_2458_;
}
else
{
lean_object* v_reuseFailAlloc_2460_; 
v_reuseFailAlloc_2460_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2460_, 0, v___x_2457_);
v___x_2459_ = v_reuseFailAlloc_2460_;
goto v_reusejp_2458_;
}
v_reusejp_2458_:
{
return v___x_2459_;
}
}
}
}
else
{
lean_object* v_a_2466_; lean_object* v___x_2468_; uint8_t v_isShared_2469_; uint8_t v_isSharedCheck_2473_; 
v_a_2466_ = lean_ctor_get(v___x_2451_, 0);
v_isSharedCheck_2473_ = !lean_is_exclusive(v___x_2451_);
if (v_isSharedCheck_2473_ == 0)
{
v___x_2468_ = v___x_2451_;
v_isShared_2469_ = v_isSharedCheck_2473_;
goto v_resetjp_2467_;
}
else
{
lean_inc(v_a_2466_);
lean_dec(v___x_2451_);
v___x_2468_ = lean_box(0);
v_isShared_2469_ = v_isSharedCheck_2473_;
goto v_resetjp_2467_;
}
v_resetjp_2467_:
{
lean_object* v___x_2471_; 
if (v_isShared_2469_ == 0)
{
v___x_2471_ = v___x_2468_;
goto v_reusejp_2470_;
}
else
{
lean_object* v_reuseFailAlloc_2472_; 
v_reuseFailAlloc_2472_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2472_, 0, v_a_2466_);
v___x_2471_ = v_reuseFailAlloc_2472_;
goto v_reusejp_2470_;
}
v_reusejp_2470_:
{
return v___x_2471_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7___lam__0___boxed(lean_object* v___x_2474_, lean_object* v_n_2475_, lean_object* v___y_2476_, lean_object* v___y_2477_, lean_object* v___y_2478_, lean_object* v___y_2479_, lean_object* v___y_2480_){
_start:
{
uint8_t v___x_40462__boxed_2481_; lean_object* v_res_2482_; 
v___x_40462__boxed_2481_ = lean_unbox(v___x_2474_);
v_res_2482_ = l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7___lam__0(v___x_40462__boxed_2481_, v_n_2475_, v___y_2476_, v___y_2477_, v___y_2478_, v___y_2479_);
lean_dec(v___y_2479_);
lean_dec_ref(v___y_2478_);
lean_dec(v___y_2477_);
lean_dec_ref(v___y_2476_);
return v_res_2482_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7(lean_object* v_n_u2080_2486_, uint8_t v_fullNames_2487_, lean_object* v___y_2488_, lean_object* v___y_2489_, lean_object* v___y_2490_, lean_object* v___y_2491_){
_start:
{
uint8_t v___x_2493_; lean_object* v___f_2494_; lean_object* v___x_2495_; 
v___x_2493_ = 0;
v___f_2494_ = ((lean_object*)(l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7___closed__0));
v___x_2495_ = l_Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15(v_n_u2080_2486_, v_fullNames_2487_, v___x_2493_, v___f_2494_, v___y_2488_, v___y_2489_, v___y_2490_, v___y_2491_);
return v___x_2495_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7___boxed(lean_object* v_n_u2080_2496_, lean_object* v_fullNames_2497_, lean_object* v___y_2498_, lean_object* v___y_2499_, lean_object* v___y_2500_, lean_object* v___y_2501_, lean_object* v___y_2502_){
_start:
{
uint8_t v_fullNames_boxed_2503_; lean_object* v_res_2504_; 
v_fullNames_boxed_2503_ = lean_unbox(v_fullNames_2497_);
v_res_2504_ = l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7(v_n_u2080_2496_, v_fullNames_boxed_2503_, v___y_2498_, v___y_2499_, v___y_2500_, v___y_2501_);
lean_dec(v___y_2501_);
lean_dec_ref(v___y_2500_);
lean_dec(v___y_2499_);
lean_dec_ref(v___y_2498_);
return v_res_2504_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__1_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2506_; lean_object* v___x_2507_; 
v___x_2506_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__0_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2507_ = l_Lean_stringToMessageData(v___x_2506_);
return v___x_2507_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__4_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2511_; lean_object* v___x_2512_; 
v___x_2511_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__3_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2512_ = l_Lean_MessageData_ofFormat(v___x_2511_);
return v___x_2512_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__6_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2514_; lean_object* v___x_2515_; 
v___x_2514_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__5_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2515_ = l_Lean_stringToMessageData(v___x_2514_);
return v___x_2515_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__8_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2517_; lean_object* v___x_2518_; 
v___x_2517_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__7_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2518_ = l_Lean_stringToMessageData(v___x_2517_);
return v___x_2518_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__10_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2520_; lean_object* v___x_2521_; 
v___x_2520_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__9_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2521_ = l_Lean_stringToMessageData(v___x_2520_);
return v___x_2521_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__13_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2525_; lean_object* v___x_2526_; 
v___x_2525_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__12_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2526_ = l_Lean_MessageData_ofFormat(v___x_2525_);
return v___x_2526_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__14_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2527_; lean_object* v___x_2528_; 
v___x_2527_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__13_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__13_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__13_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2528_ = l_Lean_MessageData_hint_x27(v___x_2527_);
return v___x_2528_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2530_; lean_object* v___x_2531_; 
v___x_2530_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__15_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2531_ = l_Lean_stringToMessageData(v___x_2530_);
return v___x_2531_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__19_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2535_; lean_object* v___x_2536_; 
v___x_2535_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__18_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2536_ = l_Lean_MessageData_ofFormat(v___x_2535_);
return v___x_2536_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__24_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2543_; lean_object* v___x_2544_; 
v___x_2543_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__23_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2544_ = l_Lean_MessageData_ofFormat(v___x_2543_);
return v___x_2544_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__25_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2545_; lean_object* v___x_2546_; 
v___x_2545_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__24_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__24_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__24_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2546_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2546_, 0, v___x_2545_);
return v___x_2546_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2547_; lean_object* v___x_2548_; 
v___x_2547_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___redArg___closed__0);
v___x_2548_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2548_, 0, v___x_2547_);
return v___x_2548_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__27_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2549_; lean_object* v___x_2550_; lean_object* v___x_2551_; lean_object* v___x_2552_; 
v___x_2549_ = lean_box(1);
v___x_2550_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3);
v___x_2551_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2552_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2552_, 0, v___x_2551_);
lean_ctor_set(v___x_2552_, 1, v___x_2550_);
lean_ctor_set(v___x_2552_, 2, v___x_2549_);
return v___x_2552_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__29_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2555_; lean_object* v___x_2556_; lean_object* v___x_2557_; 
v___x_2555_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2556_ = lean_unsigned_to_nat(0u);
v___x_2557_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_2557_, 0, v___x_2556_);
lean_ctor_set(v___x_2557_, 1, v___x_2556_);
lean_ctor_set(v___x_2557_, 2, v___x_2556_);
lean_ctor_set(v___x_2557_, 3, v___x_2556_);
lean_ctor_set(v___x_2557_, 4, v___x_2555_);
lean_ctor_set(v___x_2557_, 5, v___x_2555_);
lean_ctor_set(v___x_2557_, 6, v___x_2555_);
lean_ctor_set(v___x_2557_, 7, v___x_2555_);
lean_ctor_set(v___x_2557_, 8, v___x_2555_);
lean_ctor_set(v___x_2557_, 9, v___x_2555_);
lean_ctor_set(v___x_2557_, 10, v___x_2555_);
return v___x_2557_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2558_; 
v___x_2558_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8___redArg();
return v___x_2558_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__31_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2559_; lean_object* v___x_2560_; 
v___x_2559_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2560_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2560_, 0, v___x_2559_);
lean_ctor_set(v___x_2560_, 1, v___x_2559_);
return v___x_2560_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__32_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2561_; lean_object* v___x_2562_; lean_object* v___x_2563_; 
v___x_2561_ = lean_unsigned_to_nat(0u);
v___x_2562_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2563_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2563_, 0, v___x_2562_);
lean_ctor_set(v___x_2563_, 1, v___x_2562_);
lean_ctor_set(v___x_2563_, 2, v___x_2561_);
return v___x_2563_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__33_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2564_; lean_object* v___x_2565_; 
v___x_2564_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___closed__0);
v___x_2565_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2565_, 0, v___x_2564_);
lean_ctor_set(v___x_2565_, 1, v___x_2564_);
return v___x_2565_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__34_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2566_; lean_object* v___x_2567_; lean_object* v___x_2568_; lean_object* v___x_2569_; lean_object* v___x_2570_; lean_object* v___x_2571_; lean_object* v___x_2572_; 
v___x_2566_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__4___closed__0);
v___x_2567_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__33_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__33_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__33_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2568_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__32_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__32_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__32_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2569_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__31_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__31_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__31_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2570_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2571_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2572_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_2572_, 0, v___x_2571_);
lean_ctor_set(v___x_2572_, 1, v___x_2570_);
lean_ctor_set(v___x_2572_, 2, v___x_2569_);
lean_ctor_set(v___x_2572_, 3, v___x_2570_);
lean_ctor_set(v___x_2572_, 4, v___x_2570_);
lean_ctor_set(v___x_2572_, 5, v___x_2570_);
lean_ctor_set(v___x_2572_, 6, v___x_2568_);
lean_ctor_set(v___x_2572_, 7, v___x_2567_);
lean_ctor_set(v___x_2572_, 8, v___x_2566_);
return v___x_2572_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__35_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2573_; lean_object* v___x_2574_; 
v___x_2573_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__26_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2574_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2574_, 0, v___x_2573_);
lean_ctor_set(v___x_2574_, 1, v___x_2573_);
lean_ctor_set(v___x_2574_, 2, v___x_2573_);
lean_ctor_set(v___x_2574_, 3, v___x_2573_);
lean_ctor_set(v___x_2574_, 4, v___x_2573_);
return v___x_2574_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__38_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2578_; lean_object* v___x_2579_; 
v___x_2578_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__37_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2579_ = l_Lean_MessageData_ofFormat(v___x_2578_);
return v___x_2579_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__40_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2581_; lean_object* v___x_2582_; 
v___x_2581_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__39_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2582_ = l_Lean_stringToMessageData(v___x_2581_);
return v___x_2582_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__42_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2584_; lean_object* v___x_2585_; 
v___x_2584_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__41_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2585_ = l_Lean_stringToMessageData(v___x_2584_);
return v___x_2585_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2587_; lean_object* v___x_2588_; 
v___x_2587_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__43_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2588_ = l_Lean_stringToMessageData(v___x_2587_);
return v___x_2588_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__46_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2590_; lean_object* v___x_2591_; 
v___x_2590_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__45_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2591_ = l_Lean_stringToMessageData(v___x_2590_);
return v___x_2591_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__48_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2593_; lean_object* v___x_2594_; 
v___x_2593_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__47_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2594_ = l_Lean_stringToMessageData(v___x_2593_);
return v___x_2594_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__50_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2596_; lean_object* v___x_2597_; 
v___x_2596_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__49_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2597_ = l_Lean_stringToMessageData(v___x_2596_);
return v___x_2597_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__52_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2599_; lean_object* v___x_2600_; 
v___x_2599_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__51_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2600_ = l_Lean_stringToMessageData(v___x_2599_);
return v___x_2600_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__54_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2602_; lean_object* v___x_2603_; 
v___x_2602_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__53_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2603_ = l_Lean_stringToMessageData(v___x_2602_);
return v___x_2603_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__56_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2605_; lean_object* v___x_2606_; 
v___x_2605_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__55_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2606_ = l_Lean_stringToMessageData(v___x_2605_);
return v___x_2606_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__58_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2608_; lean_object* v___x_2609_; 
v___x_2608_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__57_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2609_ = l_Lean_stringToMessageData(v___x_2608_);
return v___x_2609_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__60_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2611_; lean_object* v___x_2612_; 
v___x_2611_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__59_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2612_ = l_Lean_stringToMessageData(v___x_2611_);
return v___x_2612_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__62_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2614_; lean_object* v___x_2615_; 
v___x_2614_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__61_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2615_ = l_Lean_stringToMessageData(v___x_2614_);
return v___x_2615_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__64_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2617_; lean_object* v___x_2618_; 
v___x_2617_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__63_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2618_ = l_Lean_stringToMessageData(v___x_2617_);
return v___x_2618_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(lean_object* v___x_2619_, lean_object* v___x_2620_, lean_object* v___f_2621_, uint8_t v___x_2622_, lean_object* v___x_2623_, lean_object* v___x_2624_, lean_object* v_a_2625_, lean_object* v_declName_2626_, lean_object* v_stx_2627_, lean_object* v___y_2628_, lean_object* v___y_2629_){
_start:
{
lean_object* v___y_2632_; lean_object* v___y_2633_; lean_object* v___y_2634_; lean_object* v___y_2638_; lean_object* v___y_2639_; lean_object* v___y_2640_; lean_object* v___y_2641_; lean_object* v___y_2642_; lean_object* v___y_2665_; lean_object* v___y_2666_; lean_object* v___y_2667_; lean_object* v___y_2668_; lean_object* v___y_2669_; lean_object* v___y_2670_; lean_object* v___y_2682_; lean_object* v___y_2683_; lean_object* v___y_2684_; lean_object* v___y_2685_; lean_object* v___y_2686_; lean_object* v___y_2687_; lean_object* v___y_2699_; lean_object* v___y_2700_; lean_object* v___y_2701_; lean_object* v___y_2702_; lean_object* v___y_2703_; lean_object* v___y_2704_; lean_object* v___y_2716_; lean_object* v___y_2717_; lean_object* v___y_2718_; lean_object* v___y_2719_; lean_object* v___y_2720_; lean_object* v___y_2721_; lean_object* v_hint_2722_; lean_object* v___y_2723_; lean_object* v___y_2724_; lean_object* v___y_2747_; lean_object* v___y_2748_; lean_object* v___y_2749_; lean_object* v___y_2750_; lean_object* v___y_2751_; lean_object* v___y_2752_; lean_object* v___y_2753_; lean_object* v___y_2754_; lean_object* v___x_2756_; uint8_t v___x_2757_; 
v___x_2756_ = l_Lean_Name_mkStr2(v___x_2619_, v___x_2620_);
lean_inc(v_stx_2627_);
v___x_2757_ = l_Lean_Syntax_isOfKind(v_stx_2627_, v___x_2756_);
lean_dec(v___x_2756_);
if (v___x_2757_ == 0)
{
lean_object* v___x_2758_; lean_object* v___x_2759_; 
lean_dec(v_stx_2627_);
lean_dec(v_declName_2626_);
lean_dec_ref(v___x_2624_);
lean_dec(v___x_2623_);
lean_dec_ref(v___f_2621_);
v___x_2758_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2759_ = l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___redArg(v___x_2758_, v___y_2628_, v___y_2629_);
return v___x_2759_;
}
else
{
lean_object* v___x_2760_; lean_object* v___x_2761_; lean_object* v___y_2763_; lean_object* v___y_2764_; lean_object* v___y_2765_; lean_object* v___y_2766_; lean_object* v___y_2767_; lean_object* v___y_2768_; lean_object* v___y_2769_; lean_object* v___y_2770_; lean_object* v_val_2771_; lean_object* v___y_2796_; lean_object* v___y_2797_; lean_object* v___y_2798_; lean_object* v___y_2799_; lean_object* v___y_2800_; lean_object* v___y_2801_; lean_object* v___y_2802_; lean_object* v___y_2803_; lean_object* v___y_2808_; lean_object* v___y_2809_; lean_object* v___y_2810_; lean_object* v___y_2811_; lean_object* v___y_2812_; lean_object* v___y_2813_; lean_object* v___y_2814_; lean_object* v___y_2815_; lean_object* v___y_2816_; lean_object* v___y_2863_; lean_object* v___y_2864_; lean_object* v___y_2865_; lean_object* v___y_2866_; lean_object* v___y_2867_; lean_object* v___y_2868_; lean_object* v___y_2869_; lean_object* v_msg_2870_; lean_object* v___y_2871_; lean_object* v___y_2872_; lean_object* v___y_2883_; lean_object* v___y_2884_; lean_object* v___y_2885_; lean_object* v___y_2886_; lean_object* v___y_2887_; lean_object* v___y_2888_; lean_object* v___y_2889_; lean_object* v___y_3025_; lean_object* v___y_3026_; lean_object* v___y_3027_; lean_object* v___y_3028_; lean_object* v___y_3029_; lean_object* v___y_3030_; lean_object* v_a_3031_; lean_object* v___y_3049_; lean_object* v___y_3050_; lean_object* v___y_3051_; lean_object* v_since_x3f_3052_; lean_object* v___y_3053_; lean_object* v___y_3054_; lean_object* v___y_3070_; lean_object* v___y_3071_; lean_object* v___y_3072_; lean_object* v_typeChanged_x3f_3073_; lean_object* v___y_3074_; lean_object* v___y_3075_; lean_object* v___y_3087_; lean_object* v_text_x3f_3088_; lean_object* v___y_3089_; lean_object* v___y_3090_; lean_object* v_id_x3f_3101_; lean_object* v___y_3102_; lean_object* v___y_3103_; lean_object* v___x_3113_; uint8_t v___x_3114_; 
v___x_2760_ = lean_unsigned_to_nat(0u);
v___x_2761_ = lean_unsigned_to_nat(1u);
v___x_3113_ = l_Lean_Syntax_getArg(v_stx_2627_, v___x_2761_);
v___x_3114_ = l_Lean_Syntax_isNone(v___x_3113_);
if (v___x_3114_ == 0)
{
uint8_t v___x_3115_; 
lean_inc(v___x_3113_);
v___x_3115_ = l_Lean_Syntax_matchesNull(v___x_3113_, v___x_2761_);
if (v___x_3115_ == 0)
{
lean_object* v___x_3116_; lean_object* v___x_3117_; 
lean_dec(v___x_3113_);
lean_dec(v_stx_2627_);
lean_dec(v_declName_2626_);
lean_dec_ref(v___x_2624_);
lean_dec(v___x_2623_);
lean_dec_ref(v___f_2621_);
v___x_3116_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_3117_ = l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___redArg(v___x_3116_, v___y_2628_, v___y_2629_);
return v___x_3117_;
}
else
{
lean_object* v___x_3118_; lean_object* v___x_3119_; 
v___x_3118_ = l_Lean_Syntax_getArg(v___x_3113_, v___x_2760_);
lean_dec(v___x_3113_);
v___x_3119_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3119_, 0, v___x_3118_);
v_id_x3f_3101_ = v___x_3119_;
v___y_3102_ = v___y_2628_;
v___y_3103_ = v___y_2629_;
goto v___jp_3100_;
}
}
else
{
lean_object* v___x_3120_; 
lean_dec(v___x_3113_);
v___x_3120_ = lean_box(0);
v_id_x3f_3101_ = v___x_3120_;
v___y_3102_ = v___y_2628_;
v___y_3103_ = v___y_2629_;
goto v___jp_3100_;
}
v___jp_2762_:
{
lean_object* v___x_2772_; lean_object* v___x_2773_; lean_object* v___x_2774_; lean_object* v___x_2775_; lean_object* v___x_2776_; lean_object* v___x_2777_; lean_object* v___x_2778_; lean_object* v___x_2779_; lean_object* v___x_2780_; uint8_t v___x_2781_; lean_object* v___x_2782_; lean_object* v___x_2783_; lean_object* v___x_2784_; lean_object* v___x_2785_; 
v___x_2772_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__19_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__19_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__19_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2773_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__21_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2774_ = lean_box(0);
v___x_2775_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__25_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__25_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__25_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2776_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2776_, 0, v___f_2621_);
v___x_2777_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_2777_, 0, v___x_2773_);
lean_ctor_set(v___x_2777_, 1, v___x_2774_);
lean_ctor_set(v___x_2777_, 2, v___x_2774_);
lean_ctor_set(v___x_2777_, 3, v___x_2774_);
lean_ctor_set(v___x_2777_, 4, v___x_2775_);
lean_ctor_set(v___x_2777_, 5, v___x_2776_);
lean_inc(v_val_2771_);
v___x_2778_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2778_, 0, v_val_2771_);
lean_ctor_set(v___x_2778_, 1, v_val_2771_);
v___x_2779_ = l_Lean_Syntax_ofRange(v___x_2778_, v___x_2757_);
v___x_2780_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2780_, 0, v___x_2779_);
v___x_2781_ = 4;
v___x_2782_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_2782_, 0, v___x_2777_);
lean_ctor_set(v___x_2782_, 1, v___x_2780_);
lean_ctor_set(v___x_2782_, 2, v___x_2774_);
lean_ctor_set_uint8(v___x_2782_, sizeof(void*)*3, v___x_2781_);
v___x_2783_ = lean_mk_empty_array_with_capacity(v___x_2761_);
v___x_2784_ = lean_array_push(v___x_2783_, v___x_2782_);
v___x_2785_ = l_Lean_MessageData_hint(v___x_2772_, v___x_2784_, v___x_2774_, v___x_2774_, v___x_2622_, v___y_2764_, v___y_2768_);
lean_dec_ref(v___x_2784_);
if (lean_ptr_tag(v___x_2785_) == 0)
{
lean_object* v_a_2786_; 
v_a_2786_ = lean_ctor_get(v___x_2785_, 0);
lean_inc(v_a_2786_);
lean_dec_ref_known(v___x_2785_, 1);
v___y_2716_ = v___y_2763_;
v___y_2717_ = v___y_2765_;
v___y_2718_ = v___y_2767_;
v___y_2719_ = v___y_2766_;
v___y_2720_ = v___y_2769_;
v___y_2721_ = v___y_2770_;
v_hint_2722_ = v_a_2786_;
v___y_2723_ = v___y_2764_;
v___y_2724_ = v___y_2768_;
goto v___jp_2715_;
}
else
{
lean_object* v_a_2787_; lean_object* v___x_2789_; uint8_t v_isShared_2790_; uint8_t v_isSharedCheck_2794_; 
lean_dec(v___y_2770_);
lean_dec(v___y_2769_);
lean_dec(v___y_2767_);
lean_dec(v___y_2766_);
lean_dec_ref(v___y_2765_);
lean_dec_ref(v___y_2763_);
lean_dec(v_stx_2627_);
v_a_2787_ = lean_ctor_get(v___x_2785_, 0);
v_isSharedCheck_2794_ = !lean_is_exclusive(v___x_2785_);
if (v_isSharedCheck_2794_ == 0)
{
v___x_2789_ = v___x_2785_;
v_isShared_2790_ = v_isSharedCheck_2794_;
goto v_resetjp_2788_;
}
else
{
lean_inc(v_a_2787_);
lean_dec(v___x_2785_);
v___x_2789_ = lean_box(0);
v_isShared_2790_ = v_isSharedCheck_2794_;
goto v_resetjp_2788_;
}
v_resetjp_2788_:
{
lean_object* v___x_2792_; 
if (v_isShared_2790_ == 0)
{
v___x_2792_ = v___x_2789_;
goto v_reusejp_2791_;
}
else
{
lean_object* v_reuseFailAlloc_2793_; 
v_reuseFailAlloc_2793_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2793_, 0, v_a_2787_);
v___x_2792_ = v_reuseFailAlloc_2793_;
goto v_reusejp_2791_;
}
v_reusejp_2791_:
{
return v___x_2792_;
}
}
}
}
v___jp_2795_:
{
if (!lean_is_scalar(v___y_2802_))
{
lean_object* v_val_2804_; lean_object* v___x_2805_; 
v_val_2804_ = lean_ctor_get(v___y_2802_, 0);
v___x_2805_ = l_Lean_Syntax_getTailPos_x3f(v_val_2804_, v___x_2757_);
if (lean_obj_tag(v___x_2805_) == 1)
{
lean_object* v_val_2806_; 
v_val_2806_ = lean_ctor_get(v___x_2805_, 0);
lean_inc(v_val_2806_);
lean_dec_ref_known(v___x_2805_, 1);
v___y_2763_ = v___y_2797_;
v___y_2764_ = v___y_2796_;
v___y_2765_ = v___y_2798_;
v___y_2766_ = v___y_2801_;
v___y_2767_ = v___y_2800_;
v___y_2768_ = v___y_2799_;
v___y_2769_ = v___y_2802_;
v___y_2770_ = v___y_2803_;
v_val_2771_ = v_val_2806_;
goto v___jp_2762_;
}
else
{
lean_dec(v___x_2805_);
lean_dec_ref(v___f_2621_);
v___y_2747_ = v___y_2797_;
v___y_2748_ = v___y_2796_;
v___y_2749_ = v___y_2798_;
v___y_2750_ = v___y_2801_;
v___y_2751_ = v___y_2800_;
v___y_2752_ = v___y_2799_;
v___y_2753_ = v___y_2802_;
v___y_2754_ = v___y_2803_;
goto v___jp_2746_;
}
}
else
{
lean_dec_ref(v___f_2621_);
v___y_2747_ = v___y_2797_;
v___y_2748_ = v___y_2796_;
v___y_2749_ = v___y_2798_;
v___y_2750_ = v___y_2801_;
v___y_2751_ = v___y_2800_;
v___y_2752_ = v___y_2799_;
v___y_2753_ = v___y_2802_;
v___y_2754_ = v___y_2803_;
goto v___jp_2746_;
}
}
v___jp_2807_:
{
lean_object* v___x_2817_; 
v___x_2817_ = l_Lean_Environment_findConstVal_x3f(v___y_2808_, v_declName_2626_, v___x_2622_);
lean_dec(v_declName_2626_);
if (lean_obj_tag(v___x_2817_) == 1)
{
lean_object* v_val_2818_; lean_object* v___x_2819_; 
v_val_2818_ = lean_ctor_get(v___x_2817_, 0);
lean_inc(v_val_2818_);
lean_dec_ref_known(v___x_2817_, 1);
v___x_2819_ = l_Lean_Environment_findConstVal_x3f(v___y_2808_, v___y_2810_, v___x_2622_);
lean_dec(v___y_2810_);
lean_dec_ref(v___y_2808_);
if (lean_obj_tag(v___x_2819_) == 1)
{
lean_object* v_val_2820_; uint8_t v___x_2821_; uint8_t v___x_2822_; uint8_t v___x_2823_; lean_object* v___x_2824_; uint64_t v___x_2825_; lean_object* v___x_2826_; lean_object* v___x_2827_; lean_object* v___x_2828_; lean_object* v___x_2829_; lean_object* v___x_2830_; lean_object* v___x_2831_; lean_object* v___x_2832_; lean_object* v___x_2833_; lean_object* v___x_2834_; lean_object* v___x_2835_; lean_object* v___x_2836_; lean_object* v___x_2837_; 
v_val_2820_ = lean_ctor_get(v___x_2819_, 0);
lean_inc(v_val_2820_);
lean_dec_ref_known(v___x_2819_, 1);
v___x_2821_ = 1;
v___x_2822_ = 0;
v___x_2823_ = 2;
v___x_2824_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v___x_2824_, 0, v___x_2622_);
lean_ctor_set_uint8(v___x_2824_, 1, v___x_2622_);
lean_ctor_set_uint8(v___x_2824_, 2, v___x_2622_);
lean_ctor_set_uint8(v___x_2824_, 3, v___x_2622_);
lean_ctor_set_uint8(v___x_2824_, 4, v___x_2622_);
lean_ctor_set_uint8(v___x_2824_, 5, v___x_2757_);
lean_ctor_set_uint8(v___x_2824_, 6, v___x_2757_);
lean_ctor_set_uint8(v___x_2824_, 7, v___x_2622_);
lean_ctor_set_uint8(v___x_2824_, 8, v___x_2757_);
lean_ctor_set_uint8(v___x_2824_, 9, v___x_2821_);
lean_ctor_set_uint8(v___x_2824_, 10, v___x_2822_);
lean_ctor_set_uint8(v___x_2824_, 11, v___x_2757_);
lean_ctor_set_uint8(v___x_2824_, 12, v___x_2757_);
lean_ctor_set_uint8(v___x_2824_, 13, v___x_2757_);
lean_ctor_set_uint8(v___x_2824_, 14, v___x_2823_);
lean_ctor_set_uint8(v___x_2824_, 15, v___x_2757_);
lean_ctor_set_uint8(v___x_2824_, 16, v___x_2757_);
lean_ctor_set_uint8(v___x_2824_, 17, v___x_2757_);
lean_ctor_set_uint8(v___x_2824_, 18, v___x_2757_);
lean_ctor_set_uint8(v___x_2824_, 19, v___x_2622_);
lean_ctor_set_uint8(v___x_2824_, 20, v___x_2757_);
v___x_2825_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_2824_);
v___x_2826_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_2826_, 0, v___x_2824_);
lean_ctor_set_uint64(v___x_2826_, sizeof(void*)*1, v___x_2825_);
v___x_2827_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3);
v___x_2828_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__27_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__27_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__27_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2829_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__28_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2830_ = lean_box(0);
lean_inc(v___x_2623_);
v___x_2831_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_2831_, 0, v___x_2826_);
lean_ctor_set(v___x_2831_, 1, v___x_2623_);
lean_ctor_set(v___x_2831_, 2, v___x_2828_);
lean_ctor_set(v___x_2831_, 3, v___x_2829_);
lean_ctor_set(v___x_2831_, 4, v___x_2830_);
lean_ctor_set(v___x_2831_, 5, v___x_2760_);
lean_ctor_set(v___x_2831_, 6, v___x_2830_);
lean_ctor_set_uint8(v___x_2831_, sizeof(void*)*7, v___x_2622_);
lean_ctor_set_uint8(v___x_2831_, sizeof(void*)*7 + 1, v___x_2622_);
lean_ctor_set_uint8(v___x_2831_, sizeof(void*)*7 + 2, v___x_2622_);
lean_ctor_set_uint8(v___x_2831_, sizeof(void*)*7 + 3, v___x_2757_);
v___x_2832_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__29_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__29_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__29_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2833_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__34_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__34_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__34_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2834_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__35_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__35_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__35_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2835_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2835_, 0, v___x_2832_);
lean_ctor_set(v___x_2835_, 1, v___x_2833_);
lean_ctor_set(v___x_2835_, 2, v___x_2623_);
lean_ctor_set(v___x_2835_, 3, v___x_2827_);
lean_ctor_set(v___x_2835_, 4, v___x_2834_);
v___x_2836_ = lean_st_mk_ref(v___x_2835_);
v___x_2837_ = l___private_Lean_Linter_Deprecated_0__Lean_Linter_areTypesReduciblyDefEq(v_val_2818_, v_val_2820_, v___x_2831_, v___x_2836_, v___y_2815_, v___y_2816_);
lean_dec_ref_known(v___x_2831_, 7);
if (lean_ptr_tag(v___x_2837_) == 0)
{
lean_object* v_a_2838_; lean_object* v___x_2839_; uint8_t v___x_2840_; 
v_a_2838_ = lean_ctor_get(v___x_2837_, 0);
lean_inc(v_a_2838_);
lean_dec_ref_known(v___x_2837_, 1);
v___x_2839_ = lean_st_ref_get(v___x_2836_);
lean_dec(v___x_2836_);
lean_dec(v___x_2839_);
v___x_2840_ = lean_unbox(v_a_2838_);
lean_dec(v_a_2838_);
if (v___x_2840_ == 0)
{
if (!lean_is_scalar(v___y_2809_))
{
lean_dec_ref_known(v___y_2809_, 1);
lean_dec(v_val_2820_);
lean_dec(v_val_2818_);
lean_dec_ref(v___f_2621_);
v___y_2699_ = v___y_2811_;
v___y_2700_ = v___y_2812_;
v___y_2701_ = v___y_2813_;
v___y_2702_ = v___y_2814_;
v___y_2703_ = v___y_2815_;
v___y_2704_ = v___y_2816_;
goto v___jp_2698_;
}
else
{
if (!lean_is_scalar(v___y_2811_))
{
lean_object* v_val_2841_; lean_object* v___x_2842_; 
v_val_2841_ = lean_ctor_get(v___y_2811_, 0);
v___x_2842_ = l_Lean_Syntax_getTailPos_x3f(v_val_2841_, v___x_2757_);
if (!lean_is_scalar(v___x_2842_))
{
lean_object* v_val_2843_; 
v_val_2843_ = lean_ctor_get(v___x_2842_, 0);
lean_inc(v_val_2843_);
lean_dec_ref_known(v___x_2842_, 1);
v___y_2763_ = v_val_2820_;
v___y_2764_ = v___y_2815_;
v___y_2765_ = v_val_2818_;
v___y_2766_ = v___y_2811_;
v___y_2767_ = v___y_2812_;
v___y_2768_ = v___y_2816_;
v___y_2769_ = v___y_2813_;
v___y_2770_ = v___y_2814_;
v_val_2771_ = v_val_2843_;
goto v___jp_2762_;
}
else
{
v___y_2796_ = v___y_2815_;
v___y_2797_ = v_val_2820_;
v___y_2798_ = v_val_2818_;
v___y_2799_ = v___y_2816_;
v___y_2800_ = v___y_2812_;
v___y_2801_ = v___y_2811_;
v___y_2802_ = v___y_2813_;
v___y_2803_ = v___y_2814_;
goto v___jp_2795_;
}
}
else
{
v___y_2796_ = v___y_2815_;
v___y_2797_ = v_val_2820_;
v___y_2798_ = v_val_2818_;
v___y_2799_ = v___y_2816_;
v___y_2800_ = v___y_2812_;
v___y_2801_ = v___y_2811_;
v___y_2802_ = v___y_2813_;
v___y_2803_ = v___y_2814_;
goto v___jp_2795_;
}
}
}
else
{
lean_dec(v_val_2820_);
lean_dec(v_val_2818_);
lean_dec_ref(v___f_2621_);
if (!lean_is_scalar(v___y_2809_))
{
lean_object* v___x_2844_; lean_object* v___x_2845_; 
lean_dec_ref_known(v___y_2809_, 1);
v___x_2844_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__38_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__38_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__38_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2845_ = l_Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1(v___x_2844_, v___y_2815_, v___y_2816_);
if (lean_ptr_tag(v___x_2845_) == 0)
{
lean_dec_ref_known(v___x_2845_, 1);
v___y_2699_ = v___y_2811_;
v___y_2700_ = v___y_2812_;
v___y_2701_ = v___y_2813_;
v___y_2702_ = v___y_2814_;
v___y_2703_ = v___y_2815_;
v___y_2704_ = v___y_2816_;
goto v___jp_2698_;
}
else
{
lean_object* v_a_2846_; lean_object* v___x_2848_; uint8_t v_isShared_2849_; uint8_t v_isSharedCheck_2853_; 
lean_dec(v___y_2814_);
lean_dec(v___y_2813_);
lean_dec(v___y_2812_);
lean_dec(v___y_2811_);
lean_dec(v_stx_2627_);
v_a_2846_ = lean_ctor_get(v___x_2845_, 0);
v_isSharedCheck_2853_ = !lean_is_exclusive(v___x_2845_);
if (v_isSharedCheck_2853_ == 0)
{
v___x_2848_ = v___x_2845_;
v_isShared_2849_ = v_isSharedCheck_2853_;
goto v_resetjp_2847_;
}
else
{
lean_inc(v_a_2846_);
lean_dec(v___x_2845_);
v___x_2848_ = lean_box(0);
v_isShared_2849_ = v_isSharedCheck_2853_;
goto v_resetjp_2847_;
}
v_resetjp_2847_:
{
lean_object* v___x_2851_; 
if (v_isShared_2849_ == 0)
{
v___x_2851_ = v___x_2848_;
goto v_reusejp_2850_;
}
else
{
lean_object* v_reuseFailAlloc_2852_; 
v_reuseFailAlloc_2852_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2852_, 0, v_a_2846_);
v___x_2851_ = v_reuseFailAlloc_2852_;
goto v_reusejp_2850_;
}
v_reusejp_2850_:
{
return v___x_2851_;
}
}
}
}
else
{
v___y_2699_ = v___y_2811_;
v___y_2700_ = v___y_2812_;
v___y_2701_ = v___y_2813_;
v___y_2702_ = v___y_2814_;
v___y_2703_ = v___y_2815_;
v___y_2704_ = v___y_2816_;
goto v___jp_2698_;
}
}
}
else
{
lean_object* v_a_2854_; lean_object* v___x_2856_; uint8_t v_isShared_2857_; uint8_t v_isSharedCheck_2861_; 
lean_dec(v___x_2836_);
lean_dec(v_val_2820_);
lean_dec(v_val_2818_);
lean_dec(v___y_2814_);
lean_dec(v___y_2813_);
lean_dec(v___y_2812_);
lean_dec(v___y_2811_);
lean_dec(v___y_2809_);
lean_dec(v_stx_2627_);
lean_dec_ref(v___f_2621_);
v_a_2854_ = lean_ctor_get(v___x_2837_, 0);
v_isSharedCheck_2861_ = !lean_is_exclusive(v___x_2837_);
if (v_isSharedCheck_2861_ == 0)
{
v___x_2856_ = v___x_2837_;
v_isShared_2857_ = v_isSharedCheck_2861_;
goto v_resetjp_2855_;
}
else
{
lean_inc(v_a_2854_);
lean_dec(v___x_2837_);
v___x_2856_ = lean_box(0);
v_isShared_2857_ = v_isSharedCheck_2861_;
goto v_resetjp_2855_;
}
v_resetjp_2855_:
{
lean_object* v___x_2859_; 
if (v_isShared_2857_ == 0)
{
v___x_2859_ = v___x_2856_;
goto v_reusejp_2858_;
}
else
{
lean_object* v_reuseFailAlloc_2860_; 
v_reuseFailAlloc_2860_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2860_, 0, v_a_2854_);
v___x_2859_ = v_reuseFailAlloc_2860_;
goto v_reusejp_2858_;
}
v_reusejp_2858_:
{
return v___x_2859_;
}
}
}
}
else
{
lean_dec(v___x_2819_);
lean_dec(v_val_2818_);
lean_dec(v___y_2809_);
lean_dec(v___x_2623_);
lean_dec_ref(v___f_2621_);
v___y_2699_ = v___y_2811_;
v___y_2700_ = v___y_2812_;
v___y_2701_ = v___y_2813_;
v___y_2702_ = v___y_2814_;
v___y_2703_ = v___y_2815_;
v___y_2704_ = v___y_2816_;
goto v___jp_2698_;
}
}
else
{
lean_dec(v___x_2817_);
lean_dec(v___y_2810_);
lean_dec(v___y_2809_);
lean_dec_ref(v___y_2808_);
lean_dec(v___x_2623_);
lean_dec_ref(v___f_2621_);
v___y_2699_ = v___y_2811_;
v___y_2700_ = v___y_2812_;
v___y_2701_ = v___y_2813_;
v___y_2702_ = v___y_2814_;
v___y_2703_ = v___y_2815_;
v___y_2704_ = v___y_2816_;
goto v___jp_2698_;
}
}
v___jp_2862_:
{
lean_object* v___x_2873_; 
v___x_2873_ = l_Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1(v_msg_2870_, v___y_2871_, v___y_2872_);
if (lean_ptr_tag(v___x_2873_) == 0)
{
lean_dec_ref_known(v___x_2873_, 1);
v___y_2808_ = v___y_2863_;
v___y_2809_ = v___y_2864_;
v___y_2810_ = v___y_2865_;
v___y_2811_ = v___y_2867_;
v___y_2812_ = v___y_2866_;
v___y_2813_ = v___y_2868_;
v___y_2814_ = v___y_2869_;
v___y_2815_ = v___y_2871_;
v___y_2816_ = v___y_2872_;
goto v___jp_2807_;
}
else
{
lean_object* v_a_2874_; lean_object* v___x_2876_; uint8_t v_isShared_2877_; uint8_t v_isSharedCheck_2881_; 
lean_dec(v___y_2869_);
lean_dec(v___y_2868_);
lean_dec(v___y_2867_);
lean_dec(v___y_2866_);
lean_dec(v___y_2865_);
lean_dec(v___y_2864_);
lean_dec_ref(v___y_2863_);
lean_dec(v_stx_2627_);
lean_dec(v_declName_2626_);
lean_dec(v___x_2623_);
lean_dec_ref(v___f_2621_);
v_a_2874_ = lean_ctor_get(v___x_2873_, 0);
v_isSharedCheck_2881_ = !lean_is_exclusive(v___x_2873_);
if (v_isSharedCheck_2881_ == 0)
{
v___x_2876_ = v___x_2873_;
v_isShared_2877_ = v_isSharedCheck_2881_;
goto v_resetjp_2875_;
}
else
{
lean_inc(v_a_2874_);
lean_dec(v___x_2873_);
v___x_2876_ = lean_box(0);
v_isShared_2877_ = v_isSharedCheck_2881_;
goto v_resetjp_2875_;
}
v_resetjp_2875_:
{
lean_object* v___x_2879_; 
if (v_isShared_2877_ == 0)
{
v___x_2879_ = v___x_2876_;
goto v_reusejp_2878_;
}
else
{
lean_object* v_reuseFailAlloc_2880_; 
v_reuseFailAlloc_2880_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2880_, 0, v_a_2874_);
v___x_2879_ = v_reuseFailAlloc_2880_;
goto v_reusejp_2878_;
}
v_reusejp_2878_:
{
return v___x_2879_;
}
}
}
}
v___jp_2882_:
{
if (lean_obj_tag(v___y_2887_) == 1)
{
lean_object* v_val_2890_; lean_object* v___x_2891_; 
v_val_2890_ = lean_ctor_get(v___y_2887_, 0);
lean_inc_n(v_val_2890_, 2);
v___x_2891_ = l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2(v_val_2890_, v___x_2622_, v___y_2888_, v___y_2889_);
if (lean_ptr_tag(v___x_2891_) == 0)
{
lean_object* v___x_2892_; lean_object* v_env_2893_; lean_object* v___x_2894_; lean_object* v_a_2895_; lean_object* v___x_2896_; uint8_t v___x_2897_; 
lean_dec_ref_known(v___x_2891_, 1);
v___x_2892_ = lean_st_ref_get(v___y_2889_);
v_env_2893_ = lean_ctor_get(v___x_2892_, 0);
lean_inc_ref(v_env_2893_);
lean_dec(v___x_2892_);
v___x_2894_ = l_Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5(v___y_2888_, v___y_2889_);
v_a_2895_ = lean_ctor_get(v___x_2894_, 0);
lean_inc(v_a_2895_);
lean_dec_ref(v___x_2894_);
v___x_2896_ = l_Lean_Linter_linter_deprecated;
v___x_2897_ = l_Lean_Linter_getLinterValue(v___x_2896_, v_a_2895_);
lean_dec(v_a_2895_);
if (v___x_2897_ == 0)
{
lean_dec_ref(v___x_2624_);
v___y_2808_ = v_env_2893_;
v___y_2809_ = v___y_2883_;
v___y_2810_ = v_val_2890_;
v___y_2811_ = v___y_2885_;
v___y_2812_ = v___y_2884_;
v___y_2813_ = v___y_2886_;
v___y_2814_ = v___y_2887_;
v___y_2815_ = v___y_2888_;
v___y_2816_ = v___y_2889_;
goto v___jp_2807_;
}
else
{
lean_object* v___x_2898_; lean_object* v___x_2899_; uint8_t v___x_2900_; 
v___x_2898_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_2888_);
v___x_2899_ = l_Lean_Linter_linter_deprecated_deprecatedTarget;
v___x_2900_ = l_Lean_Option_get___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6(v___x_2898_, v___x_2899_);
lean_dec_ref(v___x_2898_);
if (v___x_2900_ == 0)
{
lean_dec_ref(v___x_2624_);
v___y_2808_ = v_env_2893_;
v___y_2809_ = v___y_2883_;
v___y_2810_ = v_val_2890_;
v___y_2811_ = v___y_2885_;
v___y_2812_ = v___y_2884_;
v___y_2813_ = v___y_2886_;
v___y_2814_ = v___y_2887_;
v___y_2815_ = v___y_2888_;
v___y_2816_ = v___y_2889_;
goto v___jp_2807_;
}
else
{
lean_object* v___x_2901_; lean_object* v___x_2902_; 
v___x_2901_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_2893_, v_val_2890_);
lean_inc(v_val_2890_);
v___x_2902_ = l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg(v___x_2624_, v_a_2625_, v___x_2622_, v_env_2893_, v_val_2890_, v___x_2901_);
lean_dec(v___x_2901_);
if (lean_obj_tag(v___x_2902_) == 1)
{
lean_object* v_val_2903_; lean_object* v_name_2904_; lean_object* v_newName_x3f_2905_; lean_object* v___x_2906_; lean_object* v___x_2907_; lean_object* v___x_2908_; lean_object* v___x_2909_; lean_object* v___x_2910_; lean_object* v___x_2911_; 
v_val_2903_ = lean_ctor_get(v___x_2902_, 0);
lean_inc(v_val_2903_);
lean_dec_ref_known(v___x_2902_, 1);
v_name_2904_ = lean_ctor_get(v___x_2899_, 0);
v_newName_x3f_2905_ = lean_ctor_get(v_val_2903_, 0);
lean_inc(v_newName_x3f_2905_);
lean_dec(v_val_2903_);
v___x_2906_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__40_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__40_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__40_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
lean_inc(v_name_2904_);
v___x_2907_ = l_Lean_MessageData_ofName(v_name_2904_);
v___x_2908_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2908_, 0, v___x_2906_);
lean_ctor_set(v___x_2908_, 1, v___x_2907_);
v___x_2909_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__42_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__42_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__42_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2910_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2910_, 0, v___x_2908_);
lean_ctor_set(v___x_2910_, 1, v___x_2909_);
v___x_2911_ = l_Lean_MessageData_note(v___x_2910_);
if (!lean_is_scalar(v_newName_x3f_2905_))
{
lean_object* v_val_2931_; uint8_t v___x_2932_; 
v_val_2931_ = lean_ctor_get(v_newName_x3f_2905_, 0);
lean_inc(v_val_2931_);
lean_dec_ref_known(v_newName_x3f_2905_, 1);
v___x_2932_ = lean_name_eq(v_val_2931_, v_val_2890_);
if (v___x_2932_ == 0)
{
lean_object* v___x_2933_; lean_object* v___x_2934_; lean_object* v___x_2935_; lean_object* v___x_2936_; lean_object* v___x_2937_; lean_object* v___x_2938_; lean_object* v___x_2939_; lean_object* v___x_2940_; lean_object* v___x_2941_; lean_object* v___x_2942_; lean_object* v___x_2943_; lean_object* v___x_2944_; lean_object* v___x_2945_; lean_object* v___x_2946_; lean_object* v___x_2947_; lean_object* v___x_2948_; lean_object* v___x_2949_; 
v___x_2933_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
lean_inc(v_val_2890_);
v___x_2934_ = l_Lean_MessageData_ofConstName(v_val_2890_, v___x_2757_);
v___x_2935_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2935_, 0, v___x_2933_);
lean_ctor_set(v___x_2935_, 1, v___x_2934_);
v___x_2936_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__50_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__50_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__50_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2937_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2937_, 0, v___x_2935_);
lean_ctor_set(v___x_2937_, 1, v___x_2936_);
lean_inc(v_val_2931_);
v___x_2938_ = l_Lean_MessageData_ofConstName(v_val_2931_, v___x_2757_);
lean_inc_ref_n(v___x_2938_, 2);
v___x_2939_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2939_, 0, v___x_2937_);
lean_ctor_set(v___x_2939_, 1, v___x_2938_);
v___x_2940_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__52_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__52_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__52_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2941_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2941_, 0, v___x_2939_);
lean_ctor_set(v___x_2941_, 1, v___x_2940_);
lean_inc(v_declName_2626_);
v___x_2942_ = l_Lean_MessageData_ofConstName(v_declName_2626_, v___x_2757_);
v___x_2943_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2943_, 0, v___x_2941_);
lean_ctor_set(v___x_2943_, 1, v___x_2942_);
v___x_2944_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__54_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__54_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__54_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2945_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2945_, 0, v___x_2943_);
lean_ctor_set(v___x_2945_, 1, v___x_2944_);
v___x_2946_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2946_, 0, v___x_2945_);
lean_ctor_set(v___x_2946_, 1, v___x_2938_);
v___x_2947_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__56_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__56_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__56_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2948_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2948_, 0, v___x_2946_);
lean_ctor_set(v___x_2948_, 1, v___x_2947_);
v___x_2949_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2949_, 0, v___x_2948_);
lean_ctor_set(v___x_2949_, 1, v___x_2911_);
if (lean_obj_tag(v___y_2886_) == 1)
{
lean_object* v_val_2950_; lean_object* v___x_2951_; 
v_val_2950_ = lean_ctor_get(v___y_2886_, 0);
v___x_2951_ = l_Lean_Syntax_getRange_x3f(v_val_2950_, v___x_2757_);
if (!lean_is_scalar(v___x_2951_))
{
lean_object* v___x_2953_; uint8_t v_isShared_2954_; uint8_t v_isSharedCheck_3014_; 
v_isSharedCheck_3014_ = !lean_is_exclusive(v___x_2951_);
if (v_isSharedCheck_3014_ == 0)
{
lean_object* v_unused_3015_; 
v_unused_3015_ = lean_ctor_get(v___x_2951_, 0);
lean_dec(v_unused_3015_);
v___x_2953_ = v___x_2951_;
v_isShared_2954_ = v_isSharedCheck_3014_;
goto v_resetjp_2952_;
}
else
{
lean_dec(v___x_2951_);
v___x_2953_ = lean_box(0);
v_isShared_2954_ = v_isSharedCheck_3014_;
goto v_resetjp_2952_;
}
v_resetjp_2952_:
{
uint8_t v___x_2955_; uint8_t v___x_2956_; uint8_t v___x_2957_; lean_object* v___x_2958_; uint64_t v___x_2959_; lean_object* v___x_2960_; lean_object* v___x_2961_; lean_object* v___x_2962_; lean_object* v___x_2963_; lean_object* v___x_2964_; lean_object* v___x_2965_; lean_object* v___x_2966_; lean_object* v___x_2967_; lean_object* v___x_2968_; lean_object* v___x_2969_; lean_object* v___x_2970_; lean_object* v___x_2971_; 
v___x_2955_ = 1;
v___x_2956_ = 0;
v___x_2957_ = 2;
v___x_2958_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v___x_2958_, 0, v___x_2932_);
lean_ctor_set_uint8(v___x_2958_, 1, v___x_2932_);
lean_ctor_set_uint8(v___x_2958_, 2, v___x_2932_);
lean_ctor_set_uint8(v___x_2958_, 3, v___x_2932_);
lean_ctor_set_uint8(v___x_2958_, 4, v___x_2932_);
lean_ctor_set_uint8(v___x_2958_, 5, v___x_2900_);
lean_ctor_set_uint8(v___x_2958_, 6, v___x_2900_);
lean_ctor_set_uint8(v___x_2958_, 7, v___x_2932_);
lean_ctor_set_uint8(v___x_2958_, 8, v___x_2900_);
lean_ctor_set_uint8(v___x_2958_, 9, v___x_2955_);
lean_ctor_set_uint8(v___x_2958_, 10, v___x_2956_);
lean_ctor_set_uint8(v___x_2958_, 11, v___x_2900_);
lean_ctor_set_uint8(v___x_2958_, 12, v___x_2900_);
lean_ctor_set_uint8(v___x_2958_, 13, v___x_2900_);
lean_ctor_set_uint8(v___x_2958_, 14, v___x_2957_);
lean_ctor_set_uint8(v___x_2958_, 15, v___x_2900_);
lean_ctor_set_uint8(v___x_2958_, 16, v___x_2900_);
lean_ctor_set_uint8(v___x_2958_, 17, v___x_2900_);
lean_ctor_set_uint8(v___x_2958_, 18, v___x_2900_);
lean_ctor_set_uint8(v___x_2958_, 19, v___x_2932_);
lean_ctor_set_uint8(v___x_2958_, 20, v___x_2900_);
v___x_2959_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_2958_);
v___x_2960_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_2960_, 0, v___x_2958_);
lean_ctor_set_uint64(v___x_2960_, sizeof(void*)*1, v___x_2959_);
v___x_2961_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3);
v___x_2962_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__27_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__27_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__27_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2963_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__28_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_2964_ = lean_box(0);
lean_inc_n(v___x_2623_, 2);
v___x_2965_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_2965_, 0, v___x_2960_);
lean_ctor_set(v___x_2965_, 1, v___x_2623_);
lean_ctor_set(v___x_2965_, 2, v___x_2962_);
lean_ctor_set(v___x_2965_, 3, v___x_2963_);
lean_ctor_set(v___x_2965_, 4, v___x_2964_);
lean_ctor_set(v___x_2965_, 5, v___x_2760_);
lean_ctor_set(v___x_2965_, 6, v___x_2964_);
lean_ctor_set_uint8(v___x_2965_, sizeof(void*)*7, v___x_2622_);
lean_ctor_set_uint8(v___x_2965_, sizeof(void*)*7 + 1, v___x_2622_);
lean_ctor_set_uint8(v___x_2965_, sizeof(void*)*7 + 2, v___x_2622_);
lean_ctor_set_uint8(v___x_2965_, sizeof(void*)*7 + 3, v___x_2757_);
v___x_2966_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__29_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__29_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__29_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2967_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__34_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__34_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__34_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2968_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__35_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__35_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__35_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2969_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2969_, 0, v___x_2966_);
lean_ctor_set(v___x_2969_, 1, v___x_2967_);
lean_ctor_set(v___x_2969_, 2, v___x_2623_);
lean_ctor_set(v___x_2969_, 3, v___x_2961_);
lean_ctor_set(v___x_2969_, 4, v___x_2968_);
v___x_2970_ = lean_st_mk_ref(v___x_2969_);
v___x_2971_ = l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7(v_val_2931_, v___x_2622_, v___x_2965_, v___x_2970_, v___y_2888_, v___y_2889_);
lean_dec_ref_known(v___x_2965_, 7);
if (lean_ptr_tag(v___x_2971_) == 0)
{
lean_object* v_a_2972_; lean_object* v___x_2973_; 
v_a_2972_ = lean_ctor_get(v___x_2971_, 0);
lean_inc(v_a_2972_);
lean_dec_ref_known(v___x_2971_, 1);
v___x_2973_ = lean_st_ref_get(v___x_2970_);
lean_dec(v___x_2970_);
lean_dec(v___x_2973_);
if (lean_obj_tag(v_a_2972_) == 1)
{
lean_object* v_val_2974_; lean_object* v___x_2976_; uint8_t v_isShared_2977_; uint8_t v_isSharedCheck_3005_; 
v_val_2974_ = lean_ctor_get(v_a_2972_, 0);
v_isSharedCheck_3005_ = !lean_is_exclusive(v_a_2972_);
if (v_isSharedCheck_3005_ == 0)
{
v___x_2976_ = v_a_2972_;
v_isShared_2977_ = v_isSharedCheck_3005_;
goto v_resetjp_2975_;
}
else
{
lean_inc(v_val_2974_);
lean_dec(v_a_2972_);
v___x_2976_ = lean_box(0);
v_isShared_2977_ = v_isSharedCheck_3005_;
goto v_resetjp_2975_;
}
v_resetjp_2975_:
{
lean_object* v___x_2978_; lean_object* v___x_2979_; lean_object* v___x_2980_; lean_object* v___x_2981_; lean_object* v___x_2982_; lean_object* v___x_2984_; 
v___x_2978_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__58_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__58_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__58_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2979_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2979_, 0, v___x_2978_);
lean_ctor_set(v___x_2979_, 1, v___x_2938_);
v___x_2980_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__60_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__60_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__60_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2981_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2981_, 0, v___x_2979_);
lean_ctor_set(v___x_2981_, 1, v___x_2980_);
v___x_2982_ = l_Lean_Name_toString(v_val_2974_, v___x_2757_);
if (v_isShared_2954_ == 0)
{
lean_ctor_set(v___x_2953_, 0, v___x_2982_);
v___x_2984_ = v___x_2953_;
goto v_reusejp_2983_;
}
else
{
lean_object* v_reuseFailAlloc_3004_; 
v_reuseFailAlloc_3004_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3004_, 0, v___x_2982_);
v___x_2984_ = v_reuseFailAlloc_3004_;
goto v_reusejp_2983_;
}
v_reusejp_2983_:
{
lean_object* v___x_2985_; uint8_t v___x_2986_; lean_object* v___x_2987_; lean_object* v___x_2988_; lean_object* v___x_2989_; lean_object* v___x_2991_; 
v___x_2985_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_2985_, 0, v___x_2984_);
lean_ctor_set(v___x_2985_, 1, v___x_2964_);
lean_ctor_set(v___x_2985_, 2, v___x_2964_);
lean_ctor_set(v___x_2985_, 3, v___x_2964_);
lean_ctor_set(v___x_2985_, 4, v___x_2964_);
lean_ctor_set(v___x_2985_, 5, v___x_2964_);
v___x_2986_ = 0;
v___x_2987_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_2987_, 0, v___x_2985_);
lean_ctor_set(v___x_2987_, 1, v___x_2964_);
lean_ctor_set(v___x_2987_, 2, v___x_2964_);
lean_ctor_set_uint8(v___x_2987_, sizeof(void*)*3, v___x_2986_);
v___x_2988_ = lean_mk_empty_array_with_capacity(v___x_2761_);
v___x_2989_ = lean_array_push(v___x_2988_, v___x_2987_);
lean_inc(v_val_2950_);
if (v_isShared_2977_ == 0)
{
lean_ctor_set(v___x_2976_, 0, v_val_2950_);
v___x_2991_ = v___x_2976_;
goto v_reusejp_2990_;
}
else
{
lean_object* v_reuseFailAlloc_3003_; 
v_reuseFailAlloc_3003_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3003_, 0, v_val_2950_);
v___x_2991_ = v_reuseFailAlloc_3003_;
goto v_reusejp_2990_;
}
v_reusejp_2990_:
{
lean_object* v___x_2992_; 
v___x_2992_ = l_Lean_MessageData_hint(v___x_2981_, v___x_2989_, v___x_2991_, v___x_2964_, v___x_2622_, v___y_2888_, v___y_2889_);
lean_dec_ref(v___x_2989_);
if (lean_ptr_tag(v___x_2992_) == 0)
{
lean_object* v_a_2993_; lean_object* v___x_2994_; 
v_a_2993_ = lean_ctor_get(v___x_2992_, 0);
lean_inc(v_a_2993_);
lean_dec_ref_known(v___x_2992_, 1);
v___x_2994_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2994_, 0, v___x_2949_);
lean_ctor_set(v___x_2994_, 1, v_a_2993_);
v___y_2863_ = v_env_2893_;
v___y_2864_ = v___y_2883_;
v___y_2865_ = v_val_2890_;
v___y_2866_ = v___y_2884_;
v___y_2867_ = v___y_2885_;
v___y_2868_ = v___y_2886_;
v___y_2869_ = v___y_2887_;
v_msg_2870_ = v___x_2994_;
v___y_2871_ = v___y_2888_;
v___y_2872_ = v___y_2889_;
goto v___jp_2862_;
}
else
{
lean_object* v_a_2995_; lean_object* v___x_2997_; uint8_t v_isShared_2998_; uint8_t v_isSharedCheck_3002_; 
lean_dec_ref_known(v___y_2886_, 1);
lean_dec_ref_known(v___x_2949_, 2);
lean_dec_ref(v_env_2893_);
lean_dec(v_val_2890_);
lean_dec_ref_known(v___y_2887_, 1);
lean_dec(v___y_2885_);
lean_dec(v___y_2884_);
lean_dec(v___y_2883_);
lean_dec(v_stx_2627_);
lean_dec(v_declName_2626_);
lean_dec(v___x_2623_);
lean_dec_ref(v___f_2621_);
v_a_2995_ = lean_ctor_get(v___x_2992_, 0);
v_isSharedCheck_3002_ = !lean_is_exclusive(v___x_2992_);
if (v_isSharedCheck_3002_ == 0)
{
v___x_2997_ = v___x_2992_;
v_isShared_2998_ = v_isSharedCheck_3002_;
goto v_resetjp_2996_;
}
else
{
lean_inc(v_a_2995_);
lean_dec(v___x_2992_);
v___x_2997_ = lean_box(0);
v_isShared_2998_ = v_isSharedCheck_3002_;
goto v_resetjp_2996_;
}
v_resetjp_2996_:
{
lean_object* v___x_3000_; 
if (v_isShared_2998_ == 0)
{
v___x_3000_ = v___x_2997_;
goto v_reusejp_2999_;
}
else
{
lean_object* v_reuseFailAlloc_3001_; 
v_reuseFailAlloc_3001_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3001_, 0, v_a_2995_);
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
}
}
}
else
{
lean_dec(v_a_2972_);
lean_del_object(v___x_2953_);
lean_dec_ref(v___x_2938_);
v___y_2863_ = v_env_2893_;
v___y_2864_ = v___y_2883_;
v___y_2865_ = v_val_2890_;
v___y_2866_ = v___y_2884_;
v___y_2867_ = v___y_2885_;
v___y_2868_ = v___y_2886_;
v___y_2869_ = v___y_2887_;
v_msg_2870_ = v___x_2949_;
v___y_2871_ = v___y_2888_;
v___y_2872_ = v___y_2889_;
goto v___jp_2862_;
}
}
else
{
lean_object* v_a_3006_; lean_object* v___x_3008_; uint8_t v_isShared_3009_; uint8_t v_isSharedCheck_3013_; 
lean_dec(v___x_2970_);
lean_del_object(v___x_2953_);
lean_dec_ref_known(v___y_2886_, 1);
lean_dec_ref_known(v___x_2949_, 2);
lean_dec_ref(v___x_2938_);
lean_dec_ref(v_env_2893_);
lean_dec(v_val_2890_);
lean_dec_ref_known(v___y_2887_, 1);
lean_dec(v___y_2885_);
lean_dec(v___y_2884_);
lean_dec(v___y_2883_);
lean_dec(v_stx_2627_);
lean_dec(v_declName_2626_);
lean_dec(v___x_2623_);
lean_dec_ref(v___f_2621_);
v_a_3006_ = lean_ctor_get(v___x_2971_, 0);
v_isSharedCheck_3013_ = !lean_is_exclusive(v___x_2971_);
if (v_isSharedCheck_3013_ == 0)
{
v___x_3008_ = v___x_2971_;
v_isShared_3009_ = v_isSharedCheck_3013_;
goto v_resetjp_3007_;
}
else
{
lean_inc(v_a_3006_);
lean_dec(v___x_2971_);
v___x_3008_ = lean_box(0);
v_isShared_3009_ = v_isSharedCheck_3013_;
goto v_resetjp_3007_;
}
v_resetjp_3007_:
{
lean_object* v___x_3011_; 
if (v_isShared_3009_ == 0)
{
v___x_3011_ = v___x_3008_;
goto v_reusejp_3010_;
}
else
{
lean_object* v_reuseFailAlloc_3012_; 
v_reuseFailAlloc_3012_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3012_, 0, v_a_3006_);
v___x_3011_ = v_reuseFailAlloc_3012_;
goto v_reusejp_3010_;
}
v_reusejp_3010_:
{
return v___x_3011_;
}
}
}
}
}
else
{
lean_dec_ref(v___x_2938_);
lean_dec(v_val_2931_);
v___y_2863_ = v_env_2893_;
v___y_2864_ = v___y_2883_;
v___y_2865_ = v_val_2890_;
v___y_2866_ = v___y_2884_;
v___y_2867_ = v___y_2885_;
v___y_2868_ = v___y_2886_;
v___y_2869_ = v___y_2887_;
v_msg_2870_ = v___x_2949_;
v___y_2871_ = v___y_2888_;
v___y_2872_ = v___y_2889_;
goto v___jp_2862_;
}
}
else
{
lean_dec_ref(v___x_2938_);
lean_dec(v_val_2931_);
v___y_2863_ = v_env_2893_;
v___y_2864_ = v___y_2883_;
v___y_2865_ = v_val_2890_;
v___y_2866_ = v___y_2884_;
v___y_2867_ = v___y_2885_;
v___y_2868_ = v___y_2886_;
v___y_2869_ = v___y_2887_;
v_msg_2870_ = v___x_2949_;
v___y_2871_ = v___y_2888_;
v___y_2872_ = v___y_2889_;
goto v___jp_2862_;
}
}
else
{
lean_dec(v_val_2931_);
lean_dec_ref(v___x_2911_);
v___y_2808_ = v_env_2893_;
v___y_2809_ = v___y_2883_;
v___y_2810_ = v_val_2890_;
v___y_2811_ = v___y_2885_;
v___y_2812_ = v___y_2884_;
v___y_2813_ = v___y_2886_;
v___y_2814_ = v___y_2887_;
v___y_2815_ = v___y_2888_;
v___y_2816_ = v___y_2889_;
goto v___jp_2807_;
}
}
else
{
lean_object* v___x_2912_; lean_object* v___x_2913_; lean_object* v___x_2914_; lean_object* v___x_2915_; lean_object* v___x_2916_; lean_object* v___x_2917_; lean_object* v___x_2918_; lean_object* v___x_2919_; lean_object* v___x_2920_; lean_object* v___x_2921_; lean_object* v___x_2922_; 
v___x_2912_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
lean_inc(v_val_2890_);
v___x_2913_ = l_Lean_MessageData_ofConstName(v_val_2890_, v___x_2757_);
v___x_2914_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2914_, 0, v___x_2912_);
lean_ctor_set(v___x_2914_, 1, v___x_2913_);
v___x_2915_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__46_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__46_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__46_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2916_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2916_, 0, v___x_2914_);
lean_ctor_set(v___x_2916_, 1, v___x_2915_);
lean_inc(v_declName_2626_);
v___x_2917_ = l_Lean_MessageData_ofConstName(v_declName_2626_, v___x_2757_);
v___x_2918_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2918_, 0, v___x_2916_);
lean_ctor_set(v___x_2918_, 1, v___x_2917_);
v___x_2919_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__48_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__48_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__48_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2920_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2920_, 0, v___x_2918_);
lean_ctor_set(v___x_2920_, 1, v___x_2919_);
v___x_2921_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2921_, 0, v___x_2920_);
lean_ctor_set(v___x_2921_, 1, v___x_2911_);
v___x_2922_ = l_Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1(v___x_2921_, v___y_2888_, v___y_2889_);
if (lean_ptr_tag(v___x_2922_) == 0)
{
lean_dec_ref_known(v___x_2922_, 1);
v___y_2808_ = v_env_2893_;
v___y_2809_ = v___y_2883_;
v___y_2810_ = v_val_2890_;
v___y_2811_ = v___y_2885_;
v___y_2812_ = v___y_2884_;
v___y_2813_ = v___y_2886_;
v___y_2814_ = v___y_2887_;
v___y_2815_ = v___y_2888_;
v___y_2816_ = v___y_2889_;
goto v___jp_2807_;
}
else
{
lean_object* v_a_2923_; lean_object* v___x_2925_; uint8_t v_isShared_2926_; uint8_t v_isSharedCheck_2930_; 
lean_dec_ref(v_env_2893_);
lean_dec_ref_known(v___y_2887_, 1);
lean_dec(v_val_2890_);
lean_dec(v___y_2886_);
lean_dec(v___y_2885_);
lean_dec(v___y_2884_);
lean_dec(v___y_2883_);
lean_dec(v_stx_2627_);
lean_dec(v_declName_2626_);
lean_dec(v___x_2623_);
lean_dec_ref(v___f_2621_);
v_a_2923_ = lean_ctor_get(v___x_2922_, 0);
v_isSharedCheck_2930_ = !lean_is_exclusive(v___x_2922_);
if (v_isSharedCheck_2930_ == 0)
{
v___x_2925_ = v___x_2922_;
v_isShared_2926_ = v_isSharedCheck_2930_;
goto v_resetjp_2924_;
}
else
{
lean_inc(v_a_2923_);
lean_dec(v___x_2922_);
v___x_2925_ = lean_box(0);
v_isShared_2926_ = v_isSharedCheck_2930_;
goto v_resetjp_2924_;
}
v_resetjp_2924_:
{
lean_object* v___x_2928_; 
if (v_isShared_2926_ == 0)
{
v___x_2928_ = v___x_2925_;
goto v_reusejp_2927_;
}
else
{
lean_object* v_reuseFailAlloc_2929_; 
v_reuseFailAlloc_2929_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2929_, 0, v_a_2923_);
v___x_2928_ = v_reuseFailAlloc_2929_;
goto v_reusejp_2927_;
}
v_reusejp_2927_:
{
return v___x_2928_;
}
}
}
}
}
else
{
lean_dec(v___x_2902_);
v___y_2808_ = v_env_2893_;
v___y_2809_ = v___y_2883_;
v___y_2810_ = v_val_2890_;
v___y_2811_ = v___y_2885_;
v___y_2812_ = v___y_2884_;
v___y_2813_ = v___y_2886_;
v___y_2814_ = v___y_2887_;
v___y_2815_ = v___y_2888_;
v___y_2816_ = v___y_2889_;
goto v___jp_2807_;
}
}
}
}
else
{
lean_object* v_a_3016_; lean_object* v___x_3018_; uint8_t v_isShared_3019_; uint8_t v_isSharedCheck_3023_; 
lean_dec(v_val_2890_);
lean_dec_ref_known(v___y_2887_, 1);
lean_dec(v___y_2886_);
lean_dec(v___y_2885_);
lean_dec(v___y_2884_);
lean_dec(v___y_2883_);
lean_dec(v_stx_2627_);
lean_dec(v_declName_2626_);
lean_dec_ref(v___x_2624_);
lean_dec(v___x_2623_);
lean_dec_ref(v___f_2621_);
v_a_3016_ = lean_ctor_get(v___x_2891_, 0);
v_isSharedCheck_3023_ = !lean_is_exclusive(v___x_2891_);
if (v_isSharedCheck_3023_ == 0)
{
v___x_3018_ = v___x_2891_;
v_isShared_3019_ = v_isSharedCheck_3023_;
goto v_resetjp_3017_;
}
else
{
lean_inc(v_a_3016_);
lean_dec(v___x_2891_);
v___x_3018_ = lean_box(0);
v_isShared_3019_ = v_isSharedCheck_3023_;
goto v_resetjp_3017_;
}
v_resetjp_3017_:
{
lean_object* v___x_3021_; 
if (v_isShared_3019_ == 0)
{
v___x_3021_ = v___x_3018_;
goto v_reusejp_3020_;
}
else
{
lean_object* v_reuseFailAlloc_3022_; 
v_reuseFailAlloc_3022_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3022_, 0, v_a_3016_);
v___x_3021_ = v_reuseFailAlloc_3022_;
goto v_reusejp_3020_;
}
v_reusejp_3020_:
{
return v___x_3021_;
}
}
}
}
else
{
lean_dec(v___y_2883_);
lean_dec(v_declName_2626_);
lean_dec_ref(v___x_2624_);
lean_dec(v___x_2623_);
lean_dec_ref(v___f_2621_);
v___y_2699_ = v___y_2885_;
v___y_2700_ = v___y_2884_;
v___y_2701_ = v___y_2886_;
v___y_2702_ = v___y_2887_;
v___y_2703_ = v___y_2888_;
v___y_2704_ = v___y_2889_;
goto v___jp_2698_;
}
}
v___jp_3024_:
{
lean_object* v___x_3032_; uint8_t v___x_3033_; 
lean_inc(v_declName_2626_);
v___x_3032_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3032_, 0, v_declName_2626_);
v___x_3033_ = l_instBEqOption_beq___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__8(v_a_3031_, v___x_3032_);
lean_dec_ref_known(v___x_3032_, 1);
if (v___x_3033_ == 0)
{
v___y_2883_ = v___y_3026_;
v___y_2884_ = v___y_3027_;
v___y_2885_ = v___y_3028_;
v___y_2886_ = v___y_3029_;
v___y_2887_ = v_a_3031_;
v___y_2888_ = v___y_3025_;
v___y_2889_ = v___y_3030_;
goto v___jp_2882_;
}
else
{
lean_object* v___x_3034_; lean_object* v___x_3035_; lean_object* v___x_3036_; lean_object* v___x_3037_; lean_object* v___x_3038_; lean_object* v___x_3039_; lean_object* v_a_3040_; lean_object* v___x_3042_; uint8_t v_isShared_3043_; uint8_t v_isSharedCheck_3047_; 
lean_dec(v_a_3031_);
lean_dec(v___y_3029_);
lean_dec(v___y_3028_);
lean_dec(v___y_3027_);
lean_dec(v___y_3026_);
lean_dec(v_stx_2627_);
lean_dec_ref(v___x_2624_);
lean_dec(v___x_2623_);
lean_dec_ref(v___f_2621_);
v___x_3034_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__62_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__62_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__62_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_3035_ = l_Lean_MessageData_ofConstName(v_declName_2626_, v___x_2757_);
v___x_3036_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3036_, 0, v___x_3034_);
lean_ctor_set(v___x_3036_, 1, v___x_3035_);
v___x_3037_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__64_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__64_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__64_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_3038_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3038_, 0, v___x_3036_);
lean_ctor_set(v___x_3038_, 1, v___x_3037_);
v___x_3039_ = l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___redArg(v___x_3038_, v___y_3025_, v___y_3030_);
v_a_3040_ = lean_ctor_get(v___x_3039_, 0);
v_isSharedCheck_3047_ = !lean_is_exclusive(v___x_3039_);
if (v_isSharedCheck_3047_ == 0)
{
v___x_3042_ = v___x_3039_;
v_isShared_3043_ = v_isSharedCheck_3047_;
goto v_resetjp_3041_;
}
else
{
lean_inc(v_a_3040_);
lean_dec(v___x_3039_);
v___x_3042_ = lean_box(0);
v_isShared_3043_ = v_isSharedCheck_3047_;
goto v_resetjp_3041_;
}
v_resetjp_3041_:
{
lean_object* v___x_3045_; 
if (v_isShared_3043_ == 0)
{
v___x_3045_ = v___x_3042_;
goto v_reusejp_3044_;
}
else
{
lean_object* v_reuseFailAlloc_3046_; 
v_reuseFailAlloc_3046_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3046_, 0, v_a_3040_);
v___x_3045_ = v_reuseFailAlloc_3046_;
goto v_reusejp_3044_;
}
v_reusejp_3044_:
{
return v___x_3045_;
}
}
}
}
v___jp_3048_:
{
if (!lean_is_scalar(v___y_3051_))
{
lean_object* v_val_3056_; lean_object* v___x_3057_; lean_object* v___x_3058_; 
v_val_3056_ = lean_ctor_get(v___y_3051_, 0);
v___x_3057_ = lean_box(0);
lean_inc(v_val_3056_);
v___x_3058_ = l_Lean_Elab_realizeGlobalConstNoOverloadWithInfo(v_val_3056_, v___x_3057_, v___y_3053_, v___y_3054_);
if (lean_ptr_tag(v___x_3058_) == 0)
{
lean_object* v_a_3059_; lean_object* v___x_3060_; 
v_a_3059_ = lean_ctor_get(v___x_3058_, 0);
lean_inc(v_a_3059_);
lean_dec_ref_known(v___x_3058_, 1);
v___x_3060_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3060_, 0, v_a_3059_);
v___y_3025_ = v___y_3053_;
v___y_3026_ = v___y_3049_;
v___y_3027_ = v_since_x3f_3052_;
v___y_3028_ = v___y_3050_;
v___y_3029_ = v___y_3051_;
v___y_3030_ = v___y_3054_;
v_a_3031_ = v___x_3060_;
goto v___jp_3024_;
}
else
{
lean_object* v_a_3061_; lean_object* v___x_3063_; uint8_t v_isShared_3064_; uint8_t v_isSharedCheck_3068_; 
lean_dec_ref_known(v___y_3051_, 1);
lean_dec(v_since_x3f_3052_);
lean_dec(v___y_3050_);
lean_dec(v___y_3049_);
lean_dec(v_stx_2627_);
lean_dec(v_declName_2626_);
lean_dec_ref(v___x_2624_);
lean_dec(v___x_2623_);
lean_dec_ref(v___f_2621_);
v_a_3061_ = lean_ctor_get(v___x_3058_, 0);
v_isSharedCheck_3068_ = !lean_is_exclusive(v___x_3058_);
if (v_isSharedCheck_3068_ == 0)
{
v___x_3063_ = v___x_3058_;
v_isShared_3064_ = v_isSharedCheck_3068_;
goto v_resetjp_3062_;
}
else
{
lean_inc(v_a_3061_);
lean_dec(v___x_3058_);
v___x_3063_ = lean_box(0);
v_isShared_3064_ = v_isSharedCheck_3068_;
goto v_resetjp_3062_;
}
v_resetjp_3062_:
{
lean_object* v___x_3066_; 
if (v_isShared_3064_ == 0)
{
v___x_3066_ = v___x_3063_;
goto v_reusejp_3065_;
}
else
{
lean_object* v_reuseFailAlloc_3067_; 
v_reuseFailAlloc_3067_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3067_, 0, v_a_3061_);
v___x_3066_ = v_reuseFailAlloc_3067_;
goto v_reusejp_3065_;
}
v_reusejp_3065_:
{
return v___x_3066_;
}
}
}
}
else
{
lean_object* v___x_3055_; 
v___x_3055_ = lean_box(0);
v___y_3025_ = v___y_3053_;
v___y_3026_ = v___y_3049_;
v___y_3027_ = v_since_x3f_3052_;
v___y_3028_ = v___y_3050_;
v___y_3029_ = v___y_3051_;
v___y_3030_ = v___y_3054_;
v_a_3031_ = v___x_3055_;
goto v___jp_3024_;
}
}
v___jp_3069_:
{
lean_object* v___x_3076_; lean_object* v___x_3077_; uint8_t v___x_3078_; 
v___x_3076_ = lean_unsigned_to_nat(4u);
v___x_3077_ = l_Lean_Syntax_getArg(v_stx_2627_, v___x_3076_);
v___x_3078_ = l_Lean_Syntax_isNone(v___x_3077_);
if (v___x_3078_ == 0)
{
lean_object* v___x_3079_; uint8_t v___x_3080_; 
v___x_3079_ = lean_unsigned_to_nat(5u);
lean_inc(v___x_3077_);
v___x_3080_ = l_Lean_Syntax_matchesNull(v___x_3077_, v___x_3079_);
if (v___x_3080_ == 0)
{
lean_object* v___x_3081_; lean_object* v___x_3082_; 
lean_dec(v___x_3077_);
lean_dec(v_typeChanged_x3f_3073_);
lean_dec(v___y_3072_);
lean_dec(v___y_3071_);
lean_dec(v_stx_2627_);
lean_dec(v_declName_2626_);
lean_dec_ref(v___x_2624_);
lean_dec(v___x_2623_);
lean_dec_ref(v___f_2621_);
v___x_3081_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_3082_ = l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___redArg(v___x_3081_, v___y_3074_, v___y_3075_);
return v___x_3082_;
}
else
{
lean_object* v___x_3083_; lean_object* v___x_3084_; 
v___x_3083_ = l_Lean_Syntax_getArg(v___x_3077_, v___y_3070_);
lean_dec(v___x_3077_);
v___x_3084_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3084_, 0, v___x_3083_);
v___y_3049_ = v_typeChanged_x3f_3073_;
v___y_3050_ = v___y_3071_;
v___y_3051_ = v___y_3072_;
v_since_x3f_3052_ = v___x_3084_;
v___y_3053_ = v___y_3074_;
v___y_3054_ = v___y_3075_;
goto v___jp_3048_;
}
}
else
{
lean_object* v___x_3085_; 
lean_dec(v___x_3077_);
v___x_3085_ = lean_box(0);
v___y_3049_ = v_typeChanged_x3f_3073_;
v___y_3050_ = v___y_3071_;
v___y_3051_ = v___y_3072_;
v_since_x3f_3052_ = v___x_3085_;
v___y_3053_ = v___y_3074_;
v___y_3054_ = v___y_3075_;
goto v___jp_3048_;
}
}
v___jp_3086_:
{
lean_object* v___x_3091_; lean_object* v___x_3092_; uint8_t v___x_3093_; 
v___x_3091_ = lean_unsigned_to_nat(3u);
v___x_3092_ = l_Lean_Syntax_getArg(v_stx_2627_, v___x_3091_);
v___x_3093_ = l_Lean_Syntax_isNone(v___x_3092_);
if (v___x_3093_ == 0)
{
uint8_t v___x_3094_; 
lean_inc(v___x_3092_);
v___x_3094_ = l_Lean_Syntax_matchesNull(v___x_3092_, v___x_2761_);
if (v___x_3094_ == 0)
{
lean_object* v___x_3095_; lean_object* v___x_3096_; 
lean_dec(v___x_3092_);
lean_dec(v_text_x3f_3088_);
lean_dec(v___y_3087_);
lean_dec(v_stx_2627_);
lean_dec(v_declName_2626_);
lean_dec_ref(v___x_2624_);
lean_dec(v___x_2623_);
lean_dec_ref(v___f_2621_);
v___x_3095_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_3096_ = l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___redArg(v___x_3095_, v___y_3089_, v___y_3090_);
return v___x_3096_;
}
else
{
lean_object* v___x_3097_; lean_object* v___x_3098_; 
v___x_3097_ = l_Lean_Syntax_getArg(v___x_3092_, v___x_2760_);
lean_dec(v___x_3092_);
v___x_3098_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3098_, 0, v___x_3097_);
v___y_3070_ = v___x_3091_;
v___y_3071_ = v_text_x3f_3088_;
v___y_3072_ = v___y_3087_;
v_typeChanged_x3f_3073_ = v___x_3098_;
v___y_3074_ = v___y_3089_;
v___y_3075_ = v___y_3090_;
goto v___jp_3069_;
}
}
else
{
lean_object* v___x_3099_; 
lean_dec(v___x_3092_);
v___x_3099_ = lean_box(0);
v___y_3070_ = v___x_3091_;
v___y_3071_ = v_text_x3f_3088_;
v___y_3072_ = v___y_3087_;
v_typeChanged_x3f_3073_ = v___x_3099_;
v___y_3074_ = v___y_3089_;
v___y_3075_ = v___y_3090_;
goto v___jp_3069_;
}
}
v___jp_3100_:
{
lean_object* v___x_3104_; lean_object* v___x_3105_; uint8_t v___x_3106_; 
v___x_3104_ = lean_unsigned_to_nat(2u);
v___x_3105_ = l_Lean_Syntax_getArg(v_stx_2627_, v___x_3104_);
v___x_3106_ = l_Lean_Syntax_isNone(v___x_3105_);
if (v___x_3106_ == 0)
{
uint8_t v___x_3107_; 
lean_inc(v___x_3105_);
v___x_3107_ = l_Lean_Syntax_matchesNull(v___x_3105_, v___x_2761_);
if (v___x_3107_ == 0)
{
lean_object* v___x_3108_; lean_object* v___x_3109_; 
lean_dec(v___x_3105_);
lean_dec(v_id_x3f_3101_);
lean_dec(v_stx_2627_);
lean_dec(v_declName_2626_);
lean_dec_ref(v___x_2624_);
lean_dec(v___x_2623_);
lean_dec_ref(v___f_2621_);
v___x_3108_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__16_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_3109_ = l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___redArg(v___x_3108_, v___y_3102_, v___y_3103_);
return v___x_3109_;
}
else
{
lean_object* v___x_3110_; lean_object* v___x_3111_; 
v___x_3110_ = l_Lean_Syntax_getArg(v___x_3105_, v___x_2760_);
lean_dec(v___x_3105_);
v___x_3111_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3111_, 0, v___x_3110_);
v___y_3087_ = v_id_x3f_3101_;
v_text_x3f_3088_ = v___x_3111_;
v___y_3089_ = v___y_3102_;
v___y_3090_ = v___y_3103_;
goto v___jp_3086_;
}
}
else
{
lean_object* v___x_3112_; 
lean_dec(v___x_3105_);
v___x_3112_ = lean_box(0);
v___y_3087_ = v_id_x3f_3101_;
v_text_x3f_3088_ = v___x_3112_;
v___y_3089_ = v___y_3102_;
v___y_3090_ = v___y_3103_;
goto v___jp_3086_;
}
}
}
v___jp_2631_:
{
lean_object* v___x_2635_; lean_object* v___x_2636_; 
v___x_2635_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2635_, 0, v___y_2633_);
lean_ctor_set(v___x_2635_, 1, v___y_2634_);
lean_ctor_set(v___x_2635_, 2, v___y_2632_);
v___x_2636_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2636_, 0, v___x_2635_);
return v___x_2636_;
}
v___jp_2637_:
{
if (!lean_is_scalar(v___y_2638_))
{
lean_dec(v_stx_2627_);
v___y_2632_ = v___y_2638_;
v___y_2633_ = v___y_2639_;
v___y_2634_ = v___y_2640_;
goto v___jp_2631_;
}
else
{
lean_object* v___x_2643_; 
v___x_2643_ = l_Lean_Linter_mkSinceHint(v_stx_2627_, v___y_2641_, v___y_2642_);
if (lean_ptr_tag(v___x_2643_) == 0)
{
lean_object* v_a_2644_; lean_object* v___x_2645_; lean_object* v___x_2646_; lean_object* v___x_2647_; 
v_a_2644_ = lean_ctor_get(v___x_2643_, 0);
lean_inc(v_a_2644_);
lean_dec_ref_known(v___x_2643_, 1);
v___x_2645_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__1_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__1_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__1_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2646_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2646_, 0, v___x_2645_);
lean_ctor_set(v___x_2646_, 1, v_a_2644_);
v___x_2647_ = l_Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1(v___x_2646_, v___y_2641_, v___y_2642_);
if (lean_ptr_tag(v___x_2647_) == 0)
{
lean_dec_ref_known(v___x_2647_, 1);
v___y_2632_ = v___y_2638_;
v___y_2633_ = v___y_2639_;
v___y_2634_ = v___y_2640_;
goto v___jp_2631_;
}
else
{
lean_object* v_a_2648_; lean_object* v___x_2650_; uint8_t v_isShared_2651_; uint8_t v_isSharedCheck_2655_; 
lean_dec(v___y_2640_);
lean_dec(v___y_2639_);
v_a_2648_ = lean_ctor_get(v___x_2647_, 0);
v_isSharedCheck_2655_ = !lean_is_exclusive(v___x_2647_);
if (v_isSharedCheck_2655_ == 0)
{
v___x_2650_ = v___x_2647_;
v_isShared_2651_ = v_isSharedCheck_2655_;
goto v_resetjp_2649_;
}
else
{
lean_inc(v_a_2648_);
lean_dec(v___x_2647_);
v___x_2650_ = lean_box(0);
v_isShared_2651_ = v_isSharedCheck_2655_;
goto v_resetjp_2649_;
}
v_resetjp_2649_:
{
lean_object* v___x_2653_; 
if (v_isShared_2651_ == 0)
{
v___x_2653_ = v___x_2650_;
goto v_reusejp_2652_;
}
else
{
lean_object* v_reuseFailAlloc_2654_; 
v_reuseFailAlloc_2654_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2654_, 0, v_a_2648_);
v___x_2653_ = v_reuseFailAlloc_2654_;
goto v_reusejp_2652_;
}
v_reusejp_2652_:
{
return v___x_2653_;
}
}
}
}
else
{
lean_object* v_a_2656_; lean_object* v___x_2658_; uint8_t v_isShared_2659_; uint8_t v_isSharedCheck_2663_; 
lean_dec(v___y_2640_);
lean_dec(v___y_2639_);
v_a_2656_ = lean_ctor_get(v___x_2643_, 0);
v_isSharedCheck_2663_ = !lean_is_exclusive(v___x_2643_);
if (v_isSharedCheck_2663_ == 0)
{
v___x_2658_ = v___x_2643_;
v_isShared_2659_ = v_isSharedCheck_2663_;
goto v_resetjp_2657_;
}
else
{
lean_inc(v_a_2656_);
lean_dec(v___x_2643_);
v___x_2658_ = lean_box(0);
v_isShared_2659_ = v_isSharedCheck_2663_;
goto v_resetjp_2657_;
}
v_resetjp_2657_:
{
lean_object* v___x_2661_; 
if (v_isShared_2659_ == 0)
{
v___x_2661_ = v___x_2658_;
goto v_reusejp_2660_;
}
else
{
lean_object* v_reuseFailAlloc_2662_; 
v_reuseFailAlloc_2662_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2662_, 0, v_a_2656_);
v___x_2661_ = v_reuseFailAlloc_2662_;
goto v_reusejp_2660_;
}
v_reusejp_2660_:
{
return v___x_2661_;
}
}
}
}
}
v___jp_2664_:
{
if (!lean_is_scalar(v___y_2666_))
{
lean_dec_ref_known(v___y_2666_, 1);
v___y_2638_ = v___y_2670_;
v___y_2639_ = v___y_2667_;
v___y_2640_ = v___y_2669_;
v___y_2641_ = v___y_2665_;
v___y_2642_ = v___y_2668_;
goto v___jp_2637_;
}
else
{
if (!lean_is_scalar(v___y_2669_))
{
v___y_2638_ = v___y_2670_;
v___y_2639_ = v___y_2667_;
v___y_2640_ = v___y_2669_;
v___y_2641_ = v___y_2665_;
v___y_2642_ = v___y_2668_;
goto v___jp_2637_;
}
else
{
lean_object* v___x_2671_; lean_object* v___x_2672_; 
v___x_2671_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__4_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__4_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__4_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2672_ = l_Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1(v___x_2671_, v___y_2665_, v___y_2668_);
if (lean_ptr_tag(v___x_2672_) == 0)
{
lean_dec_ref_known(v___x_2672_, 1);
v___y_2638_ = v___y_2670_;
v___y_2639_ = v___y_2667_;
v___y_2640_ = v___y_2669_;
v___y_2641_ = v___y_2665_;
v___y_2642_ = v___y_2668_;
goto v___jp_2637_;
}
else
{
lean_object* v_a_2673_; lean_object* v___x_2675_; uint8_t v_isShared_2676_; uint8_t v_isSharedCheck_2680_; 
lean_dec(v___y_2670_);
lean_dec(v___y_2667_);
lean_dec(v_stx_2627_);
v_a_2673_ = lean_ctor_get(v___x_2672_, 0);
v_isSharedCheck_2680_ = !lean_is_exclusive(v___x_2672_);
if (v_isSharedCheck_2680_ == 0)
{
v___x_2675_ = v___x_2672_;
v_isShared_2676_ = v_isSharedCheck_2680_;
goto v_resetjp_2674_;
}
else
{
lean_inc(v_a_2673_);
lean_dec(v___x_2672_);
v___x_2675_ = lean_box(0);
v_isShared_2676_ = v_isSharedCheck_2680_;
goto v_resetjp_2674_;
}
v_resetjp_2674_:
{
lean_object* v___x_2678_; 
if (v_isShared_2676_ == 0)
{
v___x_2678_ = v___x_2675_;
goto v_reusejp_2677_;
}
else
{
lean_object* v_reuseFailAlloc_2679_; 
v_reuseFailAlloc_2679_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2679_, 0, v_a_2673_);
v___x_2678_ = v_reuseFailAlloc_2679_;
goto v_reusejp_2677_;
}
v_reusejp_2677_:
{
return v___x_2678_;
}
}
}
}
}
}
v___jp_2681_:
{
if (!lean_is_scalar(v___y_2683_))
{
lean_object* v_val_2689_; lean_object* v___x_2691_; uint8_t v_isShared_2692_; uint8_t v_isSharedCheck_2697_; 
v_val_2689_ = lean_ctor_get(v___y_2683_, 0);
v_isSharedCheck_2697_ = !lean_is_exclusive(v___y_2683_);
if (v_isSharedCheck_2697_ == 0)
{
v___x_2691_ = v___y_2683_;
v_isShared_2692_ = v_isSharedCheck_2697_;
goto v_resetjp_2690_;
}
else
{
lean_inc(v_val_2689_);
lean_dec(v___y_2683_);
v___x_2691_ = lean_box(0);
v_isShared_2692_ = v_isSharedCheck_2697_;
goto v_resetjp_2690_;
}
v_resetjp_2690_:
{
lean_object* v___x_2693_; lean_object* v___x_2695_; 
v___x_2693_ = l_Lean_TSyntax_getString(v_val_2689_);
lean_dec(v_val_2689_);
if (v_isShared_2692_ == 0)
{
lean_ctor_set(v___x_2691_, 0, v___x_2693_);
v___x_2695_ = v___x_2691_;
goto v_reusejp_2694_;
}
else
{
lean_object* v_reuseFailAlloc_2696_; 
v_reuseFailAlloc_2696_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2696_, 0, v___x_2693_);
v___x_2695_ = v_reuseFailAlloc_2696_;
goto v_reusejp_2694_;
}
v_reusejp_2694_:
{
v___y_2665_ = v___y_2682_;
v___y_2666_ = v___y_2684_;
v___y_2667_ = v___y_2685_;
v___y_2668_ = v___y_2686_;
v___y_2669_ = v___y_2687_;
v___y_2670_ = v___x_2695_;
goto v___jp_2664_;
}
}
}
else
{
lean_object* v___x_2688_; 
v___x_2688_ = lean_box(0);
v___y_2665_ = v___y_2682_;
v___y_2666_ = v___y_2684_;
v___y_2667_ = v___y_2685_;
v___y_2668_ = v___y_2686_;
v___y_2669_ = v___y_2687_;
v___y_2670_ = v___x_2688_;
goto v___jp_2664_;
}
}
v___jp_2698_:
{
if (!lean_is_scalar(v___y_2699_))
{
lean_object* v_val_2706_; lean_object* v___x_2708_; uint8_t v_isShared_2709_; uint8_t v_isSharedCheck_2714_; 
v_val_2706_ = lean_ctor_get(v___y_2699_, 0);
v_isSharedCheck_2714_ = !lean_is_exclusive(v___y_2699_);
if (v_isSharedCheck_2714_ == 0)
{
v___x_2708_ = v___y_2699_;
v_isShared_2709_ = v_isSharedCheck_2714_;
goto v_resetjp_2707_;
}
else
{
lean_inc(v_val_2706_);
lean_dec(v___y_2699_);
v___x_2708_ = lean_box(0);
v_isShared_2709_ = v_isSharedCheck_2714_;
goto v_resetjp_2707_;
}
v_resetjp_2707_:
{
lean_object* v___x_2710_; lean_object* v___x_2712_; 
v___x_2710_ = l_Lean_TSyntax_getString(v_val_2706_);
lean_dec(v_val_2706_);
if (v_isShared_2709_ == 0)
{
lean_ctor_set(v___x_2708_, 0, v___x_2710_);
v___x_2712_ = v___x_2708_;
goto v_reusejp_2711_;
}
else
{
lean_object* v_reuseFailAlloc_2713_; 
v_reuseFailAlloc_2713_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2713_, 0, v___x_2710_);
v___x_2712_ = v_reuseFailAlloc_2713_;
goto v_reusejp_2711_;
}
v_reusejp_2711_:
{
v___y_2682_ = v___y_2703_;
v___y_2683_ = v___y_2700_;
v___y_2684_ = v___y_2701_;
v___y_2685_ = v___y_2702_;
v___y_2686_ = v___y_2704_;
v___y_2687_ = v___x_2712_;
goto v___jp_2681_;
}
}
}
else
{
lean_object* v___x_2705_; 
v___x_2705_ = lean_box(0);
v___y_2682_ = v___y_2703_;
v___y_2683_ = v___y_2700_;
v___y_2684_ = v___y_2701_;
v___y_2685_ = v___y_2702_;
v___y_2686_ = v___y_2704_;
v___y_2687_ = v___x_2705_;
goto v___jp_2681_;
}
}
v___jp_2715_:
{
lean_object* v_type_2725_; lean_object* v_type_2726_; lean_object* v___x_2727_; lean_object* v___x_2728_; lean_object* v___x_2729_; lean_object* v___x_2730_; lean_object* v___x_2731_; lean_object* v___x_2732_; lean_object* v___x_2733_; lean_object* v___x_2734_; lean_object* v___x_2735_; lean_object* v___x_2736_; lean_object* v___x_2737_; 
v_type_2725_ = lean_ctor_get(v___y_2716_, 2);
lean_inc_ref(v_type_2725_);
lean_dec_ref(v___y_2716_);
v_type_2726_ = lean_ctor_get(v___y_2717_, 2);
lean_inc_ref(v_type_2726_);
lean_dec_ref(v___y_2717_);
v___x_2727_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__6_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__6_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__6_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2728_ = l_Lean_indentExpr(v_type_2725_);
v___x_2729_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2729_, 0, v___x_2727_);
lean_ctor_set(v___x_2729_, 1, v___x_2728_);
v___x_2730_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__8_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__8_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__8_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2731_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2731_, 0, v___x_2729_);
lean_ctor_set(v___x_2731_, 1, v___x_2730_);
v___x_2732_ = l_Lean_indentExpr(v_type_2726_);
v___x_2733_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2733_, 0, v___x_2731_);
lean_ctor_set(v___x_2733_, 1, v___x_2732_);
v___x_2734_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__10_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__10_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__10_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_2735_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2735_, 0, v___x_2733_);
lean_ctor_set(v___x_2735_, 1, v___x_2734_);
v___x_2736_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2736_, 0, v___x_2735_);
lean_ctor_set(v___x_2736_, 1, v_hint_2722_);
v___x_2737_ = l_Lean_logWarning___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__1(v___x_2736_, v___y_2723_, v___y_2724_);
if (lean_ptr_tag(v___x_2737_) == 0)
{
lean_dec_ref_known(v___x_2737_, 1);
v___y_2699_ = v___y_2719_;
v___y_2700_ = v___y_2718_;
v___y_2701_ = v___y_2720_;
v___y_2702_ = v___y_2721_;
v___y_2703_ = v___y_2723_;
v___y_2704_ = v___y_2724_;
goto v___jp_2698_;
}
else
{
lean_object* v_a_2738_; lean_object* v___x_2740_; uint8_t v_isShared_2741_; uint8_t v_isSharedCheck_2745_; 
lean_dec(v___y_2721_);
lean_dec(v___y_2720_);
lean_dec(v___y_2719_);
lean_dec(v___y_2718_);
lean_dec(v_stx_2627_);
v_a_2738_ = lean_ctor_get(v___x_2737_, 0);
v_isSharedCheck_2745_ = !lean_is_exclusive(v___x_2737_);
if (v_isSharedCheck_2745_ == 0)
{
v___x_2740_ = v___x_2737_;
v_isShared_2741_ = v_isSharedCheck_2745_;
goto v_resetjp_2739_;
}
else
{
lean_inc(v_a_2738_);
lean_dec(v___x_2737_);
v___x_2740_ = lean_box(0);
v_isShared_2741_ = v_isSharedCheck_2745_;
goto v_resetjp_2739_;
}
v_resetjp_2739_:
{
lean_object* v___x_2743_; 
if (v_isShared_2741_ == 0)
{
v___x_2743_ = v___x_2740_;
goto v_reusejp_2742_;
}
else
{
lean_object* v_reuseFailAlloc_2744_; 
v_reuseFailAlloc_2744_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2744_, 0, v_a_2738_);
v___x_2743_ = v_reuseFailAlloc_2744_;
goto v_reusejp_2742_;
}
v_reusejp_2742_:
{
return v___x_2743_;
}
}
}
}
v___jp_2746_:
{
lean_object* v___x_2755_; 
v___x_2755_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__14_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__14_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__14_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___y_2716_ = v___y_2747_;
v___y_2717_ = v___y_2749_;
v___y_2718_ = v___y_2751_;
v___y_2719_ = v___y_2750_;
v___y_2720_ = v___y_2753_;
v___y_2721_ = v___y_2754_;
v_hint_2722_ = v___x_2755_;
v___y_2723_ = v___y_2748_;
v___y_2724_ = v___y_2752_;
goto v___jp_2715_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2____boxed(lean_object* v___x_3121_, lean_object* v___x_3122_, lean_object* v___f_3123_, lean_object* v___x_3124_, lean_object* v___x_3125_, lean_object* v___x_3126_, lean_object* v_a_3127_, lean_object* v_declName_3128_, lean_object* v_stx_3129_, lean_object* v___y_3130_, lean_object* v___y_3131_, lean_object* v___y_3132_){
_start:
{
uint8_t v___x_40911__boxed_3133_; lean_object* v_res_3134_; 
v___x_40911__boxed_3133_ = lean_unbox(v___x_3124_);
v_res_3134_ = l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(v___x_3121_, v___x_3122_, v___f_3123_, v___x_40911__boxed_3133_, v___x_3125_, v___x_3126_, v_a_3127_, v_declName_3128_, v_stx_3129_, v___y_3130_, v___y_3131_);
lean_dec(v___y_3131_);
lean_dec_ref(v___y_3130_);
lean_dec_ref(v_a_3127_);
return v_res_3134_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_3152_; lean_object* v___f_3153_; lean_object* v___f_3154_; lean_object* v___x_3155_; lean_object* v___x_3156_; lean_object* v___x_3157_; lean_object* v___x_3158_; uint8_t v___x_3159_; lean_object* v___x_3160_; 
v___f_3152_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___f_3153_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___f_3154_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__2_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_3155_ = lean_box(1);
v___x_3156_ = ((lean_object*)(l_Lean_Linter_instInhabitedDeprecationEntry_default));
v___x_3157_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__5_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4_));
v___x_3158_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_3159_ = 0;
v___x_3160_ = l_Lean_registerParametricAttributeExt___redArg(v___x_3158_, v___x_3159_, v___f_3152_, v___x_3159_);
if (lean_ptr_tag(v___x_3160_) == 0)
{
lean_object* v_a_3161_; lean_object* v___x_3162_; lean_object* v___x_3163_; lean_object* v___f_3164_; lean_object* v___x_3165_; lean_object* v___x_3166_; lean_object* v___x_3167_; 
v_a_3161_ = lean_ctor_get(v___x_3160_, 0);
lean_inc_n(v_a_3161_, 2);
lean_dec_ref_known(v___x_3160_, 1);
v___x_3162_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4_));
v___x_3163_ = lean_box(v___x_3159_);
v___f_3164_ = lean_alloc_closure((void*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2____boxed), 12, 7);
lean_closure_set(v___f_3164_, 0, v___x_3157_);
lean_closure_set(v___f_3164_, 1, v___x_3162_);
lean_closure_set(v___f_3164_, 2, v___f_3153_);
lean_closure_set(v___f_3164_, 3, v___x_3163_);
lean_closure_set(v___f_3164_, 4, v___x_3155_);
lean_closure_set(v___f_3164_, 5, v___x_3156_);
lean_closure_set(v___f_3164_, 6, v_a_3161_);
v___x_3165_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_3166_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_3166_, 0, v___x_3165_);
lean_ctor_set(v___x_3166_, 1, v___f_3164_);
lean_ctor_set(v___x_3166_, 2, v___f_3154_);
lean_ctor_set(v___x_3166_, 3, v___f_3152_);
lean_ctor_set_uint8(v___x_3166_, sizeof(void*)*4, v___x_3159_);
v___x_3167_ = l_Lean_registerParametricAttributeForExt___redArg(v___x_3166_, v_a_3161_);
return v___x_3167_;
}
else
{
lean_object* v_a_3168_; lean_object* v___x_3170_; uint8_t v_isShared_3171_; uint8_t v_isSharedCheck_3175_; 
v_a_3168_ = lean_ctor_get(v___x_3160_, 0);
v_isSharedCheck_3175_ = !lean_is_exclusive(v___x_3160_);
if (v_isSharedCheck_3175_ == 0)
{
v___x_3170_ = v___x_3160_;
v_isShared_3171_ = v_isSharedCheck_3175_;
goto v_resetjp_3169_;
}
else
{
lean_inc(v_a_3168_);
lean_dec(v___x_3160_);
v___x_3170_ = lean_box(0);
v_isShared_3171_ = v_isSharedCheck_3175_;
goto v_resetjp_3169_;
}
v_resetjp_3169_:
{
lean_object* v___x_3173_; 
if (v_isShared_3171_ == 0)
{
v___x_3173_ = v___x_3170_;
goto v_reusejp_3172_;
}
else
{
lean_object* v_reuseFailAlloc_3174_; 
v_reuseFailAlloc_3174_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3174_, 0, v_a_3168_);
v___x_3173_ = v_reuseFailAlloc_3174_;
goto v_reusejp_3172_;
}
v_reusejp_3172_:
{
return v___x_3173_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2____boxed(lean_object* v_a_3176_){
_start:
{
lean_object* v_res_3177_; 
v_res_3177_ = l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_();
return v_res_3177_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0(lean_object* v_00_u03b1_3178_, lean_object* v_msg_3179_, lean_object* v___y_3180_, lean_object* v___y_3181_){
_start:
{
lean_object* v___x_3183_; 
v___x_3183_ = l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___redArg(v_msg_3179_, v___y_3180_, v___y_3181_);
return v___x_3183_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0___boxed(lean_object* v_00_u03b1_3184_, lean_object* v_msg_3185_, lean_object* v___y_3186_, lean_object* v___y_3187_, lean_object* v___y_3188_){
_start:
{
lean_object* v_res_3189_; 
v_res_3189_ = l_Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0(v_00_u03b1_3184_, v_msg_3185_, v___y_3186_, v___y_3187_);
lean_dec(v___y_3187_);
lean_dec_ref(v___y_3186_);
return v_res_3189_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3_spec__8(lean_object* v_00_u03b2_3190_){
_start:
{
lean_object* v___x_3191_; 
v___x_3191_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
return v___x_3191_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3___redArg(){
_start:
{
lean_object* v___x_3193_; 
v___x_3193_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
return v___x_3193_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3___redArg___boxed(lean_object* v___dummy_3194_){
_start:
{
lean_object* v_res_3195_; 
v_res_3195_ = l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3___redArg();
return v_res_3195_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__3(lean_object* v_00_u03b2_3196_){
_start:
{
lean_object* v___x_3197_; 
v___x_3197_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__30_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
return v___x_3197_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11(lean_object* v_o_3198_, lean_object* v___y_3199_, lean_object* v___y_3200_){
_start:
{
lean_object* v___x_3202_; 
v___x_3202_ = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11___redArg(v_o_3198_, v___y_3200_);
return v___x_3202_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11___boxed(lean_object* v_o_3203_, lean_object* v___y_3204_, lean_object* v___y_3205_, lean_object* v___y_3206_){
_start:
{
lean_object* v_res_3207_; 
v_res_3207_ = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11(v_o_3203_, v___y_3204_, v___y_3205_);
lean_dec(v___y_3205_);
lean_dec_ref(v___y_3204_);
return v_res_3207_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6(lean_object* v_00_u03b2_3208_, lean_object* v_m_3209_, lean_object* v_a_3210_){
_start:
{
lean_object* v___x_3211_; 
v___x_3211_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6___redArg(v_m_3209_, v_a_3210_);
return v___x_3211_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6___boxed(lean_object* v_00_u03b2_3212_, lean_object* v_m_3213_, lean_object* v_a_3214_){
_start:
{
lean_object* v_res_3215_; 
v_res_3215_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6(v_00_u03b2_3212_, v_m_3213_, v_a_3214_);
lean_dec(v_a_3214_);
lean_dec_ref(v_m_3213_);
return v_res_3215_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9(lean_object* v_00_u03b2_3216_, lean_object* v_x_3217_, lean_object* v_x_3218_){
_start:
{
uint8_t v___x_3219_; 
v___x_3219_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9___redArg(v_x_3217_, v_x_3218_);
return v___x_3219_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9___boxed(lean_object* v_00_u03b2_3220_, lean_object* v_x_3221_, lean_object* v_x_3222_){
_start:
{
uint8_t v_res_3223_; lean_object* v_r_3224_; 
v_res_3223_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9(v_00_u03b2_3220_, v_x_3221_, v_x_3222_);
lean_dec_ref(v_x_3222_);
lean_dec_ref(v_x_3221_);
v_r_3224_ = lean_box(v_res_3223_);
return v_r_3224_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6_spec__13(lean_object* v_00_u03b2_3225_, lean_object* v_a_3226_, lean_object* v_x_3227_){
_start:
{
lean_object* v___x_3228_; 
v___x_3228_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6_spec__13___redArg(v_a_3226_, v_x_3227_);
return v___x_3228_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6_spec__13___boxed(lean_object* v_00_u03b2_3229_, lean_object* v_a_3230_, lean_object* v_x_3231_){
_start:
{
lean_object* v_res_3232_; 
v_res_3232_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__6_spec__13(v_00_u03b2_3229_, v_a_3230_, v_x_3231_);
lean_dec(v_x_3231_);
lean_dec(v_a_3230_);
return v_res_3232_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15(lean_object* v_00_u03b2_3233_, lean_object* v_x_3234_, size_t v_x_3235_, lean_object* v_x_3236_){
_start:
{
uint8_t v___x_3237_; 
v___x_3237_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15___redArg(v_x_3234_, v_x_3235_, v_x_3236_);
return v___x_3237_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15___boxed(lean_object* v_00_u03b2_3238_, lean_object* v_x_3239_, lean_object* v_x_3240_, lean_object* v_x_3241_){
_start:
{
size_t v_x_42174__boxed_3242_; uint8_t v_res_3243_; lean_object* v_r_3244_; 
v_x_42174__boxed_3242_ = lean_unbox_usize(v_x_3240_);
lean_dec(v_x_3240_);
v_res_3243_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15(v_00_u03b2_3238_, v_x_3239_, v_x_42174__boxed_3242_, v_x_3241_);
lean_dec_ref(v_x_3241_);
lean_dec_ref(v_x_3239_);
v_r_3244_ = lean_box(v_res_3243_);
return v_r_3244_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__22(lean_object* v_00_u03b4_3245_, lean_object* v_t_3246_, lean_object* v_k_3247_){
_start:
{
lean_object* v___x_3248_; 
v___x_3248_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__22___redArg(v_t_3246_, v_k_3247_);
return v___x_3248_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__22___boxed(lean_object* v_00_u03b4_3249_, lean_object* v_t_3250_, lean_object* v_k_3251_){
_start:
{
lean_object* v_res_3252_; 
v_res_3252_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__22(v_00_u03b4_3249_, v_t_3250_, v_k_3251_);
lean_dec(v_k_3251_);
lean_dec(v_t_3250_);
return v_res_3252_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22_spec__28(lean_object* v_n_u2080_3253_, lean_object* v_filter_3254_, lean_object* v_view_x3f_3255_, lean_object* v_inst_3256_, lean_object* v_R_3257_, lean_object* v_a_3258_, lean_object* v_b_3259_, lean_object* v_c_3260_, lean_object* v___y_3261_, lean_object* v___y_3262_, lean_object* v___y_3263_, lean_object* v___y_3264_){
_start:
{
lean_object* v___x_3266_; 
v___x_3266_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22_spec__28___redArg(v_n_u2080_3253_, v_filter_3254_, v_view_x3f_3255_, v_a_3258_, v_b_3259_, v___y_3261_, v___y_3262_, v___y_3263_, v___y_3264_);
return v___x_3266_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22_spec__28___boxed(lean_object* v_n_u2080_3267_, lean_object* v_filter_3268_, lean_object* v_view_x3f_3269_, lean_object* v_inst_3270_, lean_object* v_R_3271_, lean_object* v_a_3272_, lean_object* v_b_3273_, lean_object* v_c_3274_, lean_object* v___y_3275_, lean_object* v___y_3276_, lean_object* v___y_3277_, lean_object* v___y_3278_, lean_object* v___y_3279_){
_start:
{
lean_object* v_res_3280_; 
v_res_3280_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__22_spec__28(v_n_u2080_3267_, v_filter_3268_, v_view_x3f_3269_, v_inst_3270_, v_R_3271_, v_a_3272_, v_b_3273_, v_c_3274_, v___y_3275_, v___y_3276_, v___y_3277_, v___y_3278_);
lean_dec(v___y_3278_);
lean_dec_ref(v___y_3277_);
lean_dec(v___y_3276_);
lean_dec_ref(v___y_3275_);
lean_dec(v_n_u2080_3267_);
return v_res_3280_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15_spec__20(lean_object* v_00_u03b2_3281_, lean_object* v_keys_3282_, lean_object* v_vals_3283_, lean_object* v_heq_3284_, lean_object* v_i_3285_, lean_object* v_k_3286_){
_start:
{
uint8_t v___x_3287_; 
v___x_3287_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15_spec__20___redArg(v_keys_3282_, v_i_3285_, v_k_3286_);
return v___x_3287_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15_spec__20___boxed(lean_object* v_00_u03b2_3288_, lean_object* v_keys_3289_, lean_object* v_vals_3290_, lean_object* v_heq_3291_, lean_object* v_i_3292_, lean_object* v_k_3293_){
_start:
{
uint8_t v_res_3294_; lean_object* v_r_3295_; 
v_res_3294_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4_spec__9_spec__15_spec__20(v_00_u03b2_3288_, v_keys_3289_, v_vals_3290_, v_heq_3291_, v_i_3292_, v_k_3293_);
lean_dec_ref(v_k_3293_);
lean_dec_ref(v_vals_3290_);
lean_dec_ref(v_keys_3289_);
v_r_3295_ = lean_box(v_res_3294_);
return v_r_3295_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__26(lean_object* v_givenName_3296_, lean_object* v_auxDeclToFullName_3297_, lean_object* v___x_3298_, lean_object* v_givenNameView_3299_, lean_object* v_as_3300_, lean_object* v_i_3301_, lean_object* v_a_3302_){
_start:
{
lean_object* v___x_3303_; 
v___x_3303_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__26___redArg(v_givenName_3296_, v_auxDeclToFullName_3297_, v___x_3298_, v_givenNameView_3299_, v_as_3300_, v_i_3301_);
return v___x_3303_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__26___boxed(lean_object* v_givenName_3304_, lean_object* v_auxDeclToFullName_3305_, lean_object* v___x_3306_, lean_object* v_givenNameView_3307_, lean_object* v_as_3308_, lean_object* v_i_3309_, lean_object* v_a_3310_){
_start:
{
lean_object* v_res_3311_; 
v_res_3311_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__26(v_givenName_3304_, v_auxDeclToFullName_3305_, v___x_3306_, v_givenNameView_3307_, v_as_3308_, v_i_3309_, v_a_3310_);
lean_dec_ref(v_as_3308_);
lean_dec(v_auxDeclToFullName_3305_);
lean_dec(v_givenName_3304_);
return v_res_3311_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__29(lean_object* v_localDecl_x3f_3312_, lean_object* v_givenName_3313_, lean_object* v_as_3314_, lean_object* v_i_3315_, lean_object* v_a_3316_){
_start:
{
lean_object* v___x_3317_; 
v___x_3317_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__29___redArg(v_localDecl_x3f_3312_, v_givenName_3313_, v_as_3314_, v_i_3315_);
return v___x_3317_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__29___boxed(lean_object* v_localDecl_x3f_3318_, lean_object* v_givenName_3319_, lean_object* v_as_3320_, lean_object* v_i_3321_, lean_object* v_a_3322_){
_start:
{
lean_object* v_res_3323_; 
v_res_3323_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__29(v_localDecl_x3f_3318_, v_givenName_3319_, v_as_3320_, v_i_3321_, v_a_3322_);
lean_dec_ref(v_as_3320_);
lean_dec(v_givenName_3319_);
lean_dec(v_localDecl_x3f_3318_);
return v_res_3323_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__27_spec__32(lean_object* v_givenName_3324_, lean_object* v_auxDeclToFullName_3325_, lean_object* v___x_3326_, lean_object* v_givenNameView_3327_, lean_object* v_as_3328_, lean_object* v_i_3329_, lean_object* v_a_3330_){
_start:
{
lean_object* v___x_3331_; 
v___x_3331_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__27_spec__32___redArg(v_givenName_3324_, v_auxDeclToFullName_3325_, v___x_3326_, v_givenNameView_3327_, v_as_3328_, v_i_3329_);
return v___x_3331_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__27_spec__32___boxed(lean_object* v_givenName_3332_, lean_object* v_auxDeclToFullName_3333_, lean_object* v___x_3334_, lean_object* v_givenNameView_3335_, lean_object* v_as_3336_, lean_object* v_i_3337_, lean_object* v_a_3338_){
_start:
{
lean_object* v_res_3339_; 
v_res_3339_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__23_spec__27_spec__32(v_givenName_3332_, v_auxDeclToFullName_3333_, v___x_3334_, v_givenNameView_3335_, v_as_3336_, v_i_3337_, v_a_3338_);
lean_dec_ref(v_as_3336_);
lean_dec(v_auxDeclToFullName_3333_);
lean_dec(v_givenName_3332_);
return v_res_3339_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__30_spec__36(lean_object* v_localDecl_x3f_3340_, lean_object* v_givenName_3341_, lean_object* v_as_3342_, lean_object* v_i_3343_, lean_object* v_a_3344_){
_start:
{
lean_object* v___x_3345_; 
v___x_3345_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__30_spec__36___redArg(v_localDecl_x3f_3340_, v_givenName_3341_, v_as_3342_, v_i_3343_);
return v___x_3345_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__30_spec__36___boxed(lean_object* v_localDecl_x3f_3346_, lean_object* v_givenName_3347_, lean_object* v_as_3348_, lean_object* v_i_3349_, lean_object* v_a_3350_){
_start:
{
lean_object* v_res_3351_; 
v_res_3351_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__24_spec__30_spec__36(v_localDecl_x3f_3346_, v_givenName_3347_, v_as_3348_, v_i_3349_, v_a_3350_);
lean_dec_ref(v_as_3348_);
lean_dec(v_givenName_3347_);
lean_dec(v_localDecl_x3f_3346_);
return v_res_3351_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__45(lean_object* v_opt_3352_, lean_object* v___y_3353_, lean_object* v___y_3354_, lean_object* v___y_3355_, lean_object* v___y_3356_){
_start:
{
lean_object* v___x_3358_; 
v___x_3358_ = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__45___redArg(v_opt_3352_, v___y_3355_);
return v___x_3358_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__45___boxed(lean_object* v_opt_3359_, lean_object* v___y_3360_, lean_object* v___y_3361_, lean_object* v___y_3362_, lean_object* v___y_3363_, lean_object* v___y_3364_){
_start:
{
lean_object* v_res_3365_; 
v_res_3365_ = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___at___00Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15_spec__25_spec__32_spec__41_spec__45(v_opt_3359_, v___y_3360_, v___y_3361_, v___y_3362_, v___y_3363_);
lean_dec(v___y_3363_);
lean_dec_ref(v___y_3362_);
lean_dec(v___y_3361_);
lean_dec_ref(v___y_3360_);
lean_dec_ref(v_opt_3359_);
return v_res_3365_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__42(lean_object* v_opt_3366_, lean_object* v___y_3367_, lean_object* v___y_3368_, lean_object* v___y_3369_, lean_object* v___y_3370_){
_start:
{
lean_object* v___x_3372_; 
v___x_3372_ = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__42___redArg(v_opt_3366_, v___y_3369_);
return v___x_3372_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__42___boxed(lean_object* v_opt_3373_, lean_object* v___y_3374_, lean_object* v___y_3375_, lean_object* v___y_3376_, lean_object* v___y_3377_, lean_object* v___y_3378_){
_start:
{
lean_object* v_res_3379_; 
v_res_3379_ = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__42(v_opt_3373_, v___y_3374_, v___y_3375_, v___y_3376_, v___y_3377_);
lean_dec(v___y_3377_);
lean_dec_ref(v___y_3376_);
lean_dec(v___y_3375_);
lean_dec_ref(v___y_3374_);
lean_dec_ref(v_opt_3373_);
return v_res_3379_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_setDeprecated___redArg___lam__0(lean_object* v_declName_3380_, lean_object* v_entry_3381_, lean_object* v_inst_3382_, lean_object* v_inst_3383_, lean_object* v_inst_3384_, lean_object* v_env_3385_){
_start:
{
lean_object* v___x_3386_; lean_object* v___x_3387_; 
v___x_3386_ = l_Lean_Linter_deprecatedAttr;
v___x_3387_ = l_Lean_ParametricAttribute_setParam___redArg(v___x_3386_, v_env_3385_, v_declName_3380_, v_entry_3381_);
if (lean_ptr_tag(v___x_3387_) == 0)
{
lean_object* v_a_3388_; lean_object* v___x_3390_; uint8_t v_isShared_3391_; uint8_t v_isSharedCheck_3397_; 
lean_dec_ref(v_inst_3384_);
v_a_3388_ = lean_ctor_get(v___x_3387_, 0);
v_isSharedCheck_3397_ = !lean_is_exclusive(v___x_3387_);
if (v_isSharedCheck_3397_ == 0)
{
v___x_3390_ = v___x_3387_;
v_isShared_3391_ = v_isSharedCheck_3397_;
goto v_resetjp_3389_;
}
else
{
lean_inc(v_a_3388_);
lean_dec(v___x_3387_);
v___x_3390_ = lean_box(0);
v_isShared_3391_ = v_isSharedCheck_3397_;
goto v_resetjp_3389_;
}
v_resetjp_3389_:
{
lean_object* v___x_3393_; 
if (v_isShared_3391_ == 0)
{
lean_ctor_set_tag(v___x_3390_, 3);
v___x_3393_ = v___x_3390_;
goto v_reusejp_3392_;
}
else
{
lean_object* v_reuseFailAlloc_3396_; 
v_reuseFailAlloc_3396_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3396_, 0, v_a_3388_);
v___x_3393_ = v_reuseFailAlloc_3396_;
goto v_reusejp_3392_;
}
v_reusejp_3392_:
{
lean_object* v___x_3394_; lean_object* v___x_3395_; 
v___x_3394_ = l_Lean_MessageData_ofFormat(v___x_3393_);
v___x_3395_ = l_Lean_throwError___redArg(v_inst_3382_, v_inst_3383_, v___x_3394_);
return v___x_3395_;
}
}
}
else
{
lean_object* v_a_3398_; lean_object* v___x_3399_; 
lean_dec_ref(v_inst_3383_);
lean_dec_ref(v_inst_3382_);
v_a_3398_ = lean_ctor_get(v___x_3387_, 0);
lean_inc(v_a_3398_);
lean_dec_ref_known(v___x_3387_, 1);
v___x_3399_ = l_Lean_setEnv___redArg(v_inst_3384_, v_a_3398_);
return v___x_3399_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_setDeprecated___redArg(lean_object* v_inst_3400_, lean_object* v_inst_3401_, lean_object* v_inst_3402_, lean_object* v_declName_3403_, lean_object* v_entry_3404_){
_start:
{
lean_object* v_toBind_3405_; lean_object* v_getEnv_3406_; lean_object* v___f_3407_; lean_object* v___x_3408_; 
v_toBind_3405_ = lean_ctor_get(v_inst_3400_, 1);
lean_inc(v_toBind_3405_);
v_getEnv_3406_ = lean_ctor_get(v_inst_3401_, 0);
lean_inc(v_getEnv_3406_);
v___f_3407_ = lean_alloc_closure((void*)(l_Lean_Linter_setDeprecated___redArg___lam__0), 6, 5);
lean_closure_set(v___f_3407_, 0, v_declName_3403_);
lean_closure_set(v___f_3407_, 1, v_entry_3404_);
lean_closure_set(v___f_3407_, 2, v_inst_3400_);
lean_closure_set(v___f_3407_, 3, v_inst_3402_);
lean_closure_set(v___f_3407_, 4, v_inst_3401_);
v___x_3408_ = lean_apply_4(v_toBind_3405_, lean_box(0), lean_box(0), v_getEnv_3406_, v___f_3407_);
return v___x_3408_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_setDeprecated(lean_object* v_m_3409_, lean_object* v_inst_3410_, lean_object* v_inst_3411_, lean_object* v_inst_3412_, lean_object* v_declName_3413_, lean_object* v_entry_3414_){
_start:
{
lean_object* v___x_3415_; 
v___x_3415_ = l_Lean_Linter_setDeprecated___redArg(v_inst_3410_, v_inst_3411_, v_inst_3412_, v_declName_3413_, v_entry_3414_);
return v___x_3415_;
}
}
LEAN_EXPORT uint8_t l_Lean_Linter_isDeprecated(lean_object* v_env_3416_, lean_object* v_declName_3417_){
_start:
{
lean_object* v___x_3418_; lean_object* v___x_3419_; lean_object* v___x_3420_; lean_object* v___x_3421_; 
v___x_3418_ = ((lean_object*)(l_Lean_Linter_instInhabitedDeprecationEntry_default));
v___x_3419_ = l_Lean_Linter_deprecatedAttr;
v___x_3420_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_3416_, v_declName_3417_);
v___x_3421_ = l_Lean_ParametricAttribute_getParam_x3f___redArg(v___x_3418_, v___x_3419_, v_env_3416_, v_declName_3417_, v___x_3420_);
lean_dec(v___x_3420_);
if (!lean_is_scalar(v___x_3421_))
{
uint8_t v___x_3423_; 
lean_dec_ref_known(v___x_3421_, 1);
v___x_3423_ = 1;
return v___x_3423_;
}
else
{
uint8_t v___x_3422_; 
v___x_3422_ = 0;
return v___x_3422_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_isDeprecated___boxed(lean_object* v_env_3424_, lean_object* v_declName_3425_){
_start:
{
uint8_t v_res_3426_; lean_object* v_r_3427_; 
v_res_3426_ = l_Lean_Linter_isDeprecated(v_env_3424_, v_declName_3425_);
lean_dec_ref(v_env_3424_);
v_r_3427_ = lean_box(v_res_3426_);
return v_r_3427_;
}
}
LEAN_EXPORT uint8_t l_Lean_MessageData_isDeprecationWarning___lam__0(lean_object* v_x_3428_){
_start:
{
lean_object* v___x_3429_; uint8_t v___x_3430_; 
v___x_3429_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_3430_ = lean_name_eq(v_x_3428_, v___x_3429_);
return v___x_3430_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_isDeprecationWarning___lam__0___boxed(lean_object* v_x_3431_){
_start:
{
uint8_t v_res_3432_; lean_object* v_r_3433_; 
v_res_3432_ = l_Lean_MessageData_isDeprecationWarning___lam__0(v_x_3431_);
lean_dec(v_x_3431_);
v_r_3433_ = lean_box(v_res_3432_);
return v_r_3433_;
}
}
LEAN_EXPORT uint8_t l_Lean_MessageData_isDeprecationWarning(lean_object* v_msg_3435_){
_start:
{
lean_object* v___f_3436_; uint8_t v___x_3437_; 
v___f_3436_ = ((lean_object*)(l_Lean_MessageData_isDeprecationWarning___closed__0));
v___x_3437_ = l_Lean_MessageData_hasTag(v___f_3436_, v_msg_3435_);
return v___x_3437_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_isDeprecationWarning___boxed(lean_object* v_msg_3438_){
_start:
{
uint8_t v_res_3439_; lean_object* v_r_3440_; 
v_res_3439_ = l_Lean_MessageData_isDeprecationWarning(v_msg_3438_);
v_r_3440_ = lean_box(v_res_3439_);
return v_r_3440_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_getDeprecatedNewName(lean_object* v_env_3441_, lean_object* v_declName_3442_){
_start:
{
lean_object* v___x_3443_; lean_object* v___x_3444_; lean_object* v___x_3445_; lean_object* v___x_3446_; 
v___x_3443_ = ((lean_object*)(l_Lean_Linter_instInhabitedDeprecationEntry_default));
v___x_3444_ = l_Lean_Linter_deprecatedAttr;
v___x_3445_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_3441_, v_declName_3442_);
v___x_3446_ = l_Lean_ParametricAttribute_getParam_x3f___redArg(v___x_3443_, v___x_3444_, v_env_3441_, v_declName_3442_, v___x_3445_);
lean_dec(v___x_3445_);
if (!lean_is_scalar(v___x_3446_))
{
lean_object* v_val_3448_; lean_object* v_newName_x3f_3449_; 
v_val_3448_ = lean_ctor_get(v___x_3446_, 0);
lean_inc(v_val_3448_);
lean_dec_ref_known(v___x_3446_, 1);
v_newName_x3f_3449_ = lean_ctor_get(v_val_3448_, 0);
lean_inc(v_newName_x3f_3449_);
lean_dec(v_val_3448_);
return v_newName_x3f_3449_;
}
else
{
lean_object* v___x_3447_; 
v___x_3447_ = lean_box(0);
return v___x_3447_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_getDeprecatedNewName___boxed(lean_object* v_env_3450_, lean_object* v_declName_3451_){
_start:
{
lean_object* v_res_3452_; 
v_res_3452_ = l_Lean_Linter_getDeprecatedNewName(v_env_3450_, v_declName_3451_);
lean_dec_ref(v_env_3450_);
return v_res_3452_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_ctorIdx___impl(lean_object* v_x_3453_){
_start:
{
lean_object* v___x_3454_; 
v___x_3454_ = lean_obj_tag_nat(v_x_3453_);
return v___x_3454_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_ctorIdx___impl___boxed(lean_object* v_x_3455_){
_start:
{
lean_object* v_res_3456_; 
v_res_3456_ = l_Lean_Linter_DeprecationHint_ctorIdx___impl(v_x_3455_);
lean_dec(v_x_3455_);
return v_res_3456_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_ctorElim___redArg(lean_object* v_t_3457_, lean_object* v_k_3458_){
_start:
{
if (lean_obj_tag(v_t_3457_) == 2)
{
lean_object* v_mk_3459_; lean_object* v___x_3460_; 
v_mk_3459_ = lean_ctor_get(v_t_3457_, 0);
lean_inc_ref(v_mk_3459_);
lean_dec_ref_known(v_t_3457_, 1);
v___x_3460_ = lean_apply_1(v_k_3458_, v_mk_3459_);
return v___x_3460_;
}
else
{
lean_dec(v_t_3457_);
return v_k_3458_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_ctorElim(lean_object* v_motive_3461_, lean_object* v_ctorIdx_3462_, lean_object* v_t_3463_, lean_object* v_h_3464_, lean_object* v_k_3465_){
_start:
{
lean_object* v___x_3466_; 
v___x_3466_ = l_Lean_Linter_DeprecationHint_ctorElim___redArg(v_t_3463_, v_k_3465_);
return v___x_3466_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_ctorElim___boxed(lean_object* v_motive_3467_, lean_object* v_ctorIdx_3468_, lean_object* v_t_3469_, lean_object* v_h_3470_, lean_object* v_k_3471_){
_start:
{
lean_object* v_res_3472_; 
v_res_3472_ = l_Lean_Linter_DeprecationHint_ctorElim(v_motive_3467_, v_ctorIdx_3468_, v_t_3469_, v_h_3470_, v_k_3471_);
lean_dec(v_ctorIdx_3468_);
return v_res_3472_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_none_elim___redArg(lean_object* v_t_3473_, lean_object* v_none_3474_){
_start:
{
lean_object* v___x_3475_; 
v___x_3475_ = l_Lean_Linter_DeprecationHint_ctorElim___redArg(v_t_3473_, v_none_3474_);
return v___x_3475_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_none_elim(lean_object* v_motive_3476_, lean_object* v_t_3477_, lean_object* v_h_3478_, lean_object* v_none_3479_){
_start:
{
lean_object* v___x_3480_; 
v___x_3480_ = l_Lean_Linter_DeprecationHint_ctorElim___redArg(v_t_3477_, v_none_3479_);
return v___x_3480_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_ident_elim___redArg(lean_object* v_t_3481_, lean_object* v_ident_3482_){
_start:
{
lean_object* v___x_3483_; 
v___x_3483_ = l_Lean_Linter_DeprecationHint_ctorElim___redArg(v_t_3481_, v_ident_3482_);
return v___x_3483_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_ident_elim(lean_object* v_motive_3484_, lean_object* v_t_3485_, lean_object* v_h_3486_, lean_object* v_ident_3487_){
_start:
{
lean_object* v___x_3488_; 
v___x_3488_ = l_Lean_Linter_DeprecationHint_ctorElim___redArg(v_t_3485_, v_ident_3487_);
return v___x_3488_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_custom_elim___redArg(lean_object* v_t_3489_, lean_object* v_custom_3490_){
_start:
{
lean_object* v___x_3491_; 
v___x_3491_ = l_Lean_Linter_DeprecationHint_ctorElim___redArg(v_t_3489_, v_custom_3490_);
return v___x_3491_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_DeprecationHint_custom_elim(lean_object* v_motive_3492_, lean_object* v_t_3493_, lean_object* v_h_3494_, lean_object* v_custom_3495_){
_start:
{
lean_object* v___x_3496_; 
v___x_3496_ = l_Lean_Linter_DeprecationHint_ctorElim___redArg(v_t_3493_, v_custom_3495_);
return v___x_3496_;
}
}
static lean_object* _init_l_Lean_Linter_mkReplacementHint___redArg___closed__1(void){
_start:
{
lean_object* v___x_3498_; lean_object* v___x_3499_; 
v___x_3498_ = ((lean_object*)(l_Lean_Linter_mkReplacementHint___redArg___closed__0));
v___x_3499_ = l_Lean_stringToMessageData(v___x_3498_);
return v___x_3499_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_mkReplacementHint___redArg(lean_object* v_ref_3500_, lean_object* v_replacement_3501_, lean_object* v_a_3502_, lean_object* v_a_3503_){
_start:
{
uint8_t v___x_3505_; lean_object* v___x_3506_; 
v___x_3505_ = 1;
v___x_3506_ = l_Lean_Syntax_getRange_x3f(v_ref_3500_, v___x_3505_);
if (!lean_is_scalar(v___x_3506_))
{
lean_object* v___x_3510_; uint8_t v_isShared_3511_; uint8_t v_isSharedCheck_3526_; 
v_isSharedCheck_3526_ = !lean_is_exclusive(v___x_3506_);
if (v_isSharedCheck_3526_ == 0)
{
lean_object* v_unused_3527_; 
v_unused_3527_ = lean_ctor_get(v___x_3506_, 0);
lean_dec(v_unused_3527_);
v___x_3510_ = v___x_3506_;
v_isShared_3511_ = v_isSharedCheck_3526_;
goto v_resetjp_3509_;
}
else
{
lean_dec(v___x_3506_);
v___x_3510_ = lean_box(0);
v_isShared_3511_ = v_isSharedCheck_3526_;
goto v_resetjp_3509_;
}
v_resetjp_3509_:
{
lean_object* v___x_3512_; lean_object* v___x_3513_; lean_object* v___x_3514_; lean_object* v___x_3515_; uint8_t v___x_3516_; lean_object* v___x_3517_; lean_object* v___x_3518_; lean_object* v___x_3519_; lean_object* v___x_3520_; lean_object* v___x_3522_; 
v___x_3512_ = lean_obj_once(&l_Lean_Linter_mkReplacementHint___redArg___closed__1, &l_Lean_Linter_mkReplacementHint___redArg___closed__1_once, _init_l_Lean_Linter_mkReplacementHint___redArg___closed__1);
v___x_3513_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3513_, 0, v_replacement_3501_);
v___x_3514_ = lean_box(0);
v___x_3515_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_3515_, 0, v___x_3513_);
lean_ctor_set(v___x_3515_, 1, v___x_3514_);
lean_ctor_set(v___x_3515_, 2, v___x_3514_);
lean_ctor_set(v___x_3515_, 3, v___x_3514_);
lean_ctor_set(v___x_3515_, 4, v___x_3514_);
lean_ctor_set(v___x_3515_, 5, v___x_3514_);
v___x_3516_ = 0;
v___x_3517_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_3517_, 0, v___x_3515_);
lean_ctor_set(v___x_3517_, 1, v___x_3514_);
lean_ctor_set(v___x_3517_, 2, v___x_3514_);
lean_ctor_set_uint8(v___x_3517_, sizeof(void*)*3, v___x_3516_);
v___x_3518_ = lean_unsigned_to_nat(1u);
v___x_3519_ = lean_mk_empty_array_with_capacity(v___x_3518_);
v___x_3520_ = lean_array_push(v___x_3519_, v___x_3517_);
if (v_isShared_3511_ == 0)
{
lean_ctor_set(v___x_3510_, 0, v_ref_3500_);
v___x_3522_ = v___x_3510_;
goto v_reusejp_3521_;
}
else
{
lean_object* v_reuseFailAlloc_3525_; 
v_reuseFailAlloc_3525_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3525_, 0, v_ref_3500_);
v___x_3522_ = v_reuseFailAlloc_3525_;
goto v_reusejp_3521_;
}
v_reusejp_3521_:
{
uint8_t v___x_3523_; lean_object* v___x_3524_; 
v___x_3523_ = 0;
v___x_3524_ = l_Lean_MessageData_hint(v___x_3512_, v___x_3520_, v___x_3522_, v___x_3514_, v___x_3523_, v_a_3502_, v_a_3503_);
lean_dec_ref(v___x_3520_);
return v___x_3524_;
}
}
}
else
{
lean_object* v___x_3507_; lean_object* v___x_3508_; 
lean_dec_ref(v_replacement_3501_);
lean_dec(v_ref_3500_);
v___x_3507_ = l_Lean_MessageData_nil;
v___x_3508_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3508_, 0, v___x_3507_);
return v___x_3508_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_mkReplacementHint___redArg___boxed(lean_object* v_ref_3528_, lean_object* v_replacement_3529_, lean_object* v_a_3530_, lean_object* v_a_3531_, lean_object* v_a_3532_){
_start:
{
lean_object* v_res_3533_; 
v_res_3533_ = l_Lean_Linter_mkReplacementHint___redArg(v_ref_3528_, v_replacement_3529_, v_a_3530_, v_a_3531_);
lean_dec(v_a_3531_);
lean_dec_ref(v_a_3530_);
return v_res_3533_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_mkReplacementHint(lean_object* v_ref_3534_, lean_object* v_replacement_3535_, lean_object* v_a_3536_, lean_object* v_a_3537_, lean_object* v_a_3538_, lean_object* v_a_3539_){
_start:
{
lean_object* v___x_3541_; 
v___x_3541_ = l_Lean_Linter_mkReplacementHint___redArg(v_ref_3534_, v_replacement_3535_, v_a_3538_, v_a_3539_);
return v___x_3541_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_mkReplacementHint___boxed(lean_object* v_ref_3542_, lean_object* v_replacement_3543_, lean_object* v_a_3544_, lean_object* v_a_3545_, lean_object* v_a_3546_, lean_object* v_a_3547_, lean_object* v_a_3548_){
_start:
{
lean_object* v_res_3549_; 
v_res_3549_ = l_Lean_Linter_mkReplacementHint(v_ref_3542_, v_replacement_3543_, v_a_3544_, v_a_3545_, v_a_3546_, v_a_3547_);
lean_dec(v_a_3547_);
lean_dec_ref(v_a_3546_);
lean_dec(v_a_3545_);
lean_dec_ref(v_a_3544_);
return v_res_3549_;
}
}
LEAN_EXPORT uint8_t l_List_beq___at___00List_beq___at___00Lean_Linter_mkIdentHint_spec__0_spec__0(lean_object* v_x_3550_, lean_object* v_x_3551_){
_start:
{
if (!lean_is_scalar(v_x_3550_))
{
if (!lean_is_scalar(v_x_3551_))
{
lean_object* v_head_3555_; lean_object* v_tail_3556_; lean_object* v_head_3557_; lean_object* v_tail_3558_; uint8_t v___x_3559_; 
v_head_3555_ = lean_ctor_get(v_x_3550_, 0);
v_tail_3556_ = lean_ctor_get(v_x_3550_, 1);
v_head_3557_ = lean_ctor_get(v_x_3551_, 0);
v_tail_3558_ = lean_ctor_get(v_x_3551_, 1);
v___x_3559_ = lean_string_dec_eq(v_head_3555_, v_head_3557_);
if (v___x_3559_ == 0)
{
return v___x_3559_;
}
else
{
v_x_3550_ = v_tail_3556_;
v_x_3551_ = v_tail_3558_;
goto _start;
}
}
else
{
uint8_t v___x_3554_; 
v___x_3554_ = 0;
return v___x_3554_;
}
}
else
{
if (!lean_is_scalar(v_x_3551_))
{
uint8_t v___x_3553_; 
v___x_3553_ = 0;
return v___x_3553_;
}
else
{
uint8_t v___x_3552_; 
v___x_3552_ = 1;
return v___x_3552_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_beq___at___00List_beq___at___00Lean_Linter_mkIdentHint_spec__0_spec__0___boxed(lean_object* v_x_3561_, lean_object* v_x_3562_){
_start:
{
uint8_t v_res_3563_; lean_object* v_r_3564_; 
v_res_3563_ = l_List_beq___at___00List_beq___at___00Lean_Linter_mkIdentHint_spec__0_spec__0(v_x_3561_, v_x_3562_);
lean_dec(v_x_3562_);
lean_dec(v_x_3561_);
v_r_3564_ = lean_box(v_res_3563_);
return v_r_3564_;
}
}
LEAN_EXPORT uint8_t l_List_beq___at___00Lean_Linter_mkIdentHint_spec__0(lean_object* v_x_3565_, lean_object* v_x_3566_){
_start:
{
if (!lean_is_scalar(v_x_3565_))
{
if (!lean_is_scalar(v_x_3566_))
{
lean_object* v_head_3570_; lean_object* v_head_3571_; lean_object* v_tail_3572_; lean_object* v_tail_3573_; lean_object* v_fst_3574_; lean_object* v_snd_3575_; lean_object* v_fst_3576_; lean_object* v_snd_3577_; uint8_t v___x_3578_; 
v_head_3570_ = lean_ctor_get(v_x_3565_, 0);
v_head_3571_ = lean_ctor_get(v_x_3566_, 0);
v_tail_3572_ = lean_ctor_get(v_x_3565_, 1);
v_tail_3573_ = lean_ctor_get(v_x_3566_, 1);
v_fst_3574_ = lean_ctor_get(v_head_3570_, 0);
v_snd_3575_ = lean_ctor_get(v_head_3570_, 1);
v_fst_3576_ = lean_ctor_get(v_head_3571_, 0);
v_snd_3577_ = lean_ctor_get(v_head_3571_, 1);
v___x_3578_ = lean_name_eq(v_fst_3574_, v_fst_3576_);
if (v___x_3578_ == 0)
{
return v___x_3578_;
}
else
{
uint8_t v___x_3579_; 
v___x_3579_ = l_List_beq___at___00List_beq___at___00Lean_Linter_mkIdentHint_spec__0_spec__0(v_snd_3575_, v_snd_3577_);
if (v___x_3579_ == 0)
{
return v___x_3579_;
}
else
{
v_x_3565_ = v_tail_3572_;
v_x_3566_ = v_tail_3573_;
goto _start;
}
}
}
else
{
uint8_t v___x_3569_; 
v___x_3569_ = 0;
return v___x_3569_;
}
}
else
{
if (!lean_is_scalar(v_x_3566_))
{
uint8_t v___x_3568_; 
v___x_3568_ = 0;
return v___x_3568_;
}
else
{
uint8_t v___x_3567_; 
v___x_3567_ = 1;
return v___x_3567_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_beq___at___00Lean_Linter_mkIdentHint_spec__0___boxed(lean_object* v_x_3581_, lean_object* v_x_3582_){
_start:
{
uint8_t v_res_3583_; lean_object* v_r_3584_; 
v_res_3583_ = l_List_beq___at___00Lean_Linter_mkIdentHint_spec__0(v_x_3581_, v_x_3582_);
lean_dec(v_x_3582_);
lean_dec(v_x_3581_);
v_r_3584_ = lean_box(v_res_3583_);
return v_r_3584_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_mkIdentHint(lean_object* v_declName_3585_, lean_object* v_newName_3586_, lean_object* v_a_3587_, lean_object* v_a_3588_, lean_object* v_a_3589_, lean_object* v_a_3590_){
_start:
{
lean_object* v_ref_3592_; 
v_ref_3592_ = lean_ctor_get(v_a_3589_, 2);
if (lean_obj_tag(v_ref_3592_) == 3)
{
lean_object* v_val_3593_; uint8_t v___x_3594_; 
v_val_3593_ = lean_ctor_get(v_ref_3592_, 2);
v___x_3594_ = l_Lean_Name_hasMacroScopes(v_val_3593_);
if (v___x_3594_ == 0)
{
uint8_t v___x_3595_; lean_object* v___x_3596_; 
v___x_3595_ = 1;
lean_inc(v_val_3593_);
v___x_3596_ = l_Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32(v_val_3593_, v___x_3595_, v_a_3587_, v_a_3588_, v_a_3589_, v_a_3590_);
if (lean_ptr_tag(v___x_3596_) == 0)
{
lean_object* v_a_3597_; lean_object* v___x_3599_; uint8_t v_isShared_3600_; uint8_t v_isSharedCheck_3630_; 
v_a_3597_ = lean_ctor_get(v___x_3596_, 0);
v_isSharedCheck_3630_ = !lean_is_exclusive(v___x_3596_);
if (v_isSharedCheck_3630_ == 0)
{
v___x_3599_ = v___x_3596_;
v_isShared_3600_ = v_isSharedCheck_3630_;
goto v_resetjp_3598_;
}
else
{
lean_inc(v_a_3597_);
lean_dec(v___x_3596_);
v___x_3599_ = lean_box(0);
v_isShared_3600_ = v_isSharedCheck_3630_;
goto v_resetjp_3598_;
}
v_resetjp_3598_:
{
lean_object* v___x_3601_; lean_object* v___x_3602_; lean_object* v___x_3603_; uint8_t v___x_3604_; 
v___x_3601_ = lean_box(0);
v___x_3602_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3602_, 0, v_declName_3585_);
lean_ctor_set(v___x_3602_, 1, v___x_3601_);
v___x_3603_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3603_, 0, v___x_3602_);
lean_ctor_set(v___x_3603_, 1, v___x_3601_);
v___x_3604_ = l_List_beq___at___00Lean_Linter_mkIdentHint_spec__0(v_a_3597_, v___x_3603_);
lean_dec_ref_known(v___x_3603_, 2);
lean_dec(v_a_3597_);
if (v___x_3604_ == 0)
{
lean_object* v___x_3605_; lean_object* v___x_3607_; 
lean_dec(v_newName_3586_);
v___x_3605_ = l_Lean_MessageData_nil;
if (v_isShared_3600_ == 0)
{
lean_ctor_set(v___x_3599_, 0, v___x_3605_);
v___x_3607_ = v___x_3599_;
goto v_reusejp_3606_;
}
else
{
lean_object* v_reuseFailAlloc_3608_; 
v_reuseFailAlloc_3608_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3608_, 0, v___x_3605_);
v___x_3607_ = v_reuseFailAlloc_3608_;
goto v_reusejp_3606_;
}
v_reusejp_3606_:
{
return v___x_3607_;
}
}
else
{
lean_object* v___x_3609_; 
lean_del_object(v___x_3599_);
v___x_3609_ = l_Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7(v_newName_3586_, v___x_3594_, v_a_3587_, v_a_3588_, v_a_3589_, v_a_3590_);
if (lean_ptr_tag(v___x_3609_) == 0)
{
lean_object* v_a_3610_; lean_object* v___x_3612_; uint8_t v_isShared_3613_; uint8_t v_isSharedCheck_3621_; 
v_a_3610_ = lean_ctor_get(v___x_3609_, 0);
v_isSharedCheck_3621_ = !lean_is_exclusive(v___x_3609_);
if (v_isSharedCheck_3621_ == 0)
{
v___x_3612_ = v___x_3609_;
v_isShared_3613_ = v_isSharedCheck_3621_;
goto v_resetjp_3611_;
}
else
{
lean_inc(v_a_3610_);
lean_dec(v___x_3609_);
v___x_3612_ = lean_box(0);
v_isShared_3613_ = v_isSharedCheck_3621_;
goto v_resetjp_3611_;
}
v_resetjp_3611_:
{
if (lean_obj_tag(v_a_3610_) == 1)
{
lean_object* v_val_3614_; lean_object* v___x_3615_; lean_object* v___x_3616_; 
lean_del_object(v___x_3612_);
v_val_3614_ = lean_ctor_get(v_a_3610_, 0);
lean_inc(v_val_3614_);
lean_dec_ref_known(v_a_3610_, 1);
v___x_3615_ = l_Lean_Name_toString(v_val_3614_, v___x_3595_);
lean_inc_ref(v_ref_3592_);
v___x_3616_ = l_Lean_Linter_mkReplacementHint___redArg(v_ref_3592_, v___x_3615_, v_a_3589_, v_a_3590_);
return v___x_3616_;
}
else
{
lean_object* v___x_3617_; lean_object* v___x_3619_; 
lean_dec(v_a_3610_);
v___x_3617_ = l_Lean_MessageData_nil;
if (v_isShared_3613_ == 0)
{
lean_ctor_set(v___x_3612_, 0, v___x_3617_);
v___x_3619_ = v___x_3612_;
goto v_reusejp_3618_;
}
else
{
lean_object* v_reuseFailAlloc_3620_; 
v_reuseFailAlloc_3620_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3620_, 0, v___x_3617_);
v___x_3619_ = v_reuseFailAlloc_3620_;
goto v_reusejp_3618_;
}
v_reusejp_3618_:
{
return v___x_3619_;
}
}
}
}
else
{
lean_object* v_a_3622_; lean_object* v___x_3624_; uint8_t v_isShared_3625_; uint8_t v_isSharedCheck_3629_; 
v_a_3622_ = lean_ctor_get(v___x_3609_, 0);
v_isSharedCheck_3629_ = !lean_is_exclusive(v___x_3609_);
if (v_isSharedCheck_3629_ == 0)
{
v___x_3624_ = v___x_3609_;
v_isShared_3625_ = v_isSharedCheck_3629_;
goto v_resetjp_3623_;
}
else
{
lean_inc(v_a_3622_);
lean_dec(v___x_3609_);
v___x_3624_ = lean_box(0);
v_isShared_3625_ = v_isSharedCheck_3629_;
goto v_resetjp_3623_;
}
v_resetjp_3623_:
{
lean_object* v___x_3627_; 
if (v_isShared_3625_ == 0)
{
v___x_3627_ = v___x_3624_;
goto v_reusejp_3626_;
}
else
{
lean_object* v_reuseFailAlloc_3628_; 
v_reuseFailAlloc_3628_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3628_, 0, v_a_3622_);
v___x_3627_ = v_reuseFailAlloc_3628_;
goto v_reusejp_3626_;
}
v_reusejp_3626_:
{
return v___x_3627_;
}
}
}
}
}
}
else
{
lean_object* v_a_3631_; lean_object* v___x_3633_; uint8_t v_isShared_3634_; uint8_t v_isSharedCheck_3638_; 
lean_dec(v_newName_3586_);
lean_dec(v_declName_3585_);
v_a_3631_ = lean_ctor_get(v___x_3596_, 0);
v_isSharedCheck_3638_ = !lean_is_exclusive(v___x_3596_);
if (v_isSharedCheck_3638_ == 0)
{
v___x_3633_ = v___x_3596_;
v_isShared_3634_ = v_isSharedCheck_3638_;
goto v_resetjp_3632_;
}
else
{
lean_inc(v_a_3631_);
lean_dec(v___x_3596_);
v___x_3633_ = lean_box(0);
v_isShared_3634_ = v_isSharedCheck_3638_;
goto v_resetjp_3632_;
}
v_resetjp_3632_:
{
lean_object* v___x_3636_; 
if (v_isShared_3634_ == 0)
{
v___x_3636_ = v___x_3633_;
goto v_reusejp_3635_;
}
else
{
lean_object* v_reuseFailAlloc_3637_; 
v_reuseFailAlloc_3637_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3637_, 0, v_a_3631_);
v___x_3636_ = v_reuseFailAlloc_3637_;
goto v_reusejp_3635_;
}
v_reusejp_3635_:
{
return v___x_3636_;
}
}
}
}
else
{
lean_object* v___x_3639_; lean_object* v___x_3640_; 
lean_dec(v_newName_3586_);
lean_dec(v_declName_3585_);
v___x_3639_ = l_Lean_MessageData_nil;
v___x_3640_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3640_, 0, v___x_3639_);
return v___x_3640_;
}
}
else
{
lean_object* v___x_3641_; lean_object* v___x_3642_; 
lean_dec(v_newName_3586_);
lean_dec(v_declName_3585_);
v___x_3641_ = l_Lean_MessageData_nil;
v___x_3642_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3642_, 0, v___x_3641_);
return v___x_3642_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_mkIdentHint___boxed(lean_object* v_declName_3643_, lean_object* v_newName_3644_, lean_object* v_a_3645_, lean_object* v_a_3646_, lean_object* v_a_3647_, lean_object* v_a_3648_, lean_object* v_a_3649_){
_start:
{
lean_object* v_res_3650_; 
v_res_3650_ = l_Lean_Linter_mkIdentHint(v_declName_3643_, v_newName_3644_, v_a_3645_, v_a_3646_, v_a_3647_, v_a_3648_);
lean_dec(v_a_3648_);
lean_dec_ref(v_a_3647_);
lean_dec(v_a_3646_);
lean_dec_ref(v_a_3645_);
return v_res_3650_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Linter_checkDeprecated_spec__1___redArg(lean_object* v_a_3651_, lean_object* v_b_3652_){
_start:
{
lean_object* v_countdown_3653_; lean_object* v_inner_3654_; lean_object* v___x_3656_; uint8_t v_isShared_3657_; uint8_t v_isSharedCheck_3677_; 
v_countdown_3653_ = lean_ctor_get(v_a_3651_, 0);
v_inner_3654_ = lean_ctor_get(v_a_3651_, 1);
v_isSharedCheck_3677_ = !lean_is_exclusive(v_a_3651_);
if (v_isSharedCheck_3677_ == 0)
{
v___x_3656_ = v_a_3651_;
v_isShared_3657_ = v_isSharedCheck_3677_;
goto v_resetjp_3655_;
}
else
{
lean_inc(v_inner_3654_);
lean_inc(v_countdown_3653_);
lean_dec(v_a_3651_);
v___x_3656_ = lean_box(0);
v_isShared_3657_ = v_isSharedCheck_3677_;
goto v_resetjp_3655_;
}
v_resetjp_3655_:
{
lean_object* v___x_3658_; lean_object* v_it_3660_; lean_object* v_out_3661_; uint8_t v___x_3668_; 
v___x_3658_ = lean_unsigned_to_nat(1u);
v___x_3668_ = lean_nat_dec_eq(v_countdown_3653_, v___x_3658_);
if (v___x_3668_ == 0)
{
switch(lean_obj_tag(v_inner_3654_))
{
case 0:
{
lean_del_object(v___x_3656_);
lean_dec(v_countdown_3653_);
return v_b_3652_;
}
case 1:
{
lean_object* v_pre_3669_; lean_object* v_str_3670_; lean_object* v___x_3671_; lean_object* v___x_3672_; 
v_pre_3669_ = lean_ctor_get(v_inner_3654_, 0);
lean_inc(v_pre_3669_);
v_str_3670_ = lean_ctor_get(v_inner_3654_, 1);
lean_inc_ref(v_str_3670_);
lean_dec_ref_known(v_inner_3654_, 2);
v___x_3671_ = lean_box(0);
v___x_3672_ = l_Lean_Name_str___override(v___x_3671_, v_str_3670_);
v_it_3660_ = v_pre_3669_;
v_out_3661_ = v___x_3672_;
goto v___jp_3659_;
}
default: 
{
lean_object* v_pre_3673_; lean_object* v_i_3674_; lean_object* v___x_3675_; lean_object* v___x_3676_; 
v_pre_3673_ = lean_ctor_get(v_inner_3654_, 0);
lean_inc(v_pre_3673_);
v_i_3674_ = lean_ctor_get(v_inner_3654_, 1);
lean_inc(v_i_3674_);
lean_dec_ref_known(v_inner_3654_, 2);
v___x_3675_ = lean_box(0);
v___x_3676_ = l_Lean_Name_num___override(v___x_3675_, v_i_3674_);
v_it_3660_ = v_pre_3673_;
v_out_3661_ = v___x_3676_;
goto v___jp_3659_;
}
}
}
else
{
lean_del_object(v___x_3656_);
lean_dec(v_inner_3654_);
lean_dec(v_countdown_3653_);
return v_b_3652_;
}
v___jp_3659_:
{
lean_object* v___x_3662_; lean_object* v___x_3664_; 
v___x_3662_ = lean_nat_sub(v_countdown_3653_, v___x_3658_);
lean_dec(v_countdown_3653_);
if (v_isShared_3657_ == 0)
{
lean_ctor_set(v___x_3656_, 1, v_it_3660_);
lean_ctor_set(v___x_3656_, 0, v___x_3662_);
v___x_3664_ = v___x_3656_;
goto v_reusejp_3663_;
}
else
{
lean_object* v_reuseFailAlloc_3667_; 
v_reuseFailAlloc_3667_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3667_, 0, v___x_3662_);
lean_ctor_set(v_reuseFailAlloc_3667_, 1, v_it_3660_);
v___x_3664_ = v_reuseFailAlloc_3667_;
goto v_reusejp_3663_;
}
v_reusejp_3663_:
{
lean_object* v___x_3665_; 
v___x_3665_ = lean_array_push(v_b_3652_, v_out_3661_);
v_a_3651_ = v___x_3664_;
v_b_3652_ = v___x_3665_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0_spec__0___redArg(lean_object* v_o_3678_, lean_object* v___y_3679_){
_start:
{
lean_object* v___x_3681_; lean_object* v_env_3682_; lean_object* v___x_3683_; lean_object* v_toEnvExtension_3684_; lean_object* v_asyncMode_3685_; lean_object* v___x_3686_; uint8_t v___x_3687_; lean_object* v___x_3688_; lean_object* v___x_3689_; lean_object* v_state_3690_; lean_object* v_merged_3691_; lean_object* v___x_3693_; uint8_t v_isShared_3694_; uint8_t v_isSharedCheck_3699_; 
v___x_3681_ = lean_st_ref_get(v___y_3679_);
v_env_3682_ = lean_ctor_get(v___x_3681_, 0);
lean_inc_ref(v_env_3682_);
lean_dec(v___x_3681_);
v___x_3683_ = l_Lean_Linter_linterSetsExt;
v_toEnvExtension_3684_ = lean_ctor_get(v___x_3683_, 0);
v_asyncMode_3685_ = lean_ctor_get(v_toEnvExtension_3684_, 2);
v___x_3686_ = lean_box(0);
v___x_3687_ = 0;
v___x_3688_ = lean_obj_once(&l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11___redArg___closed__0, &l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11___redArg___closed__0_once, _init_l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__5_spec__11___redArg___closed__0);
v___x_3689_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_3688_, v_toEnvExtension_3684_, v_env_3682_, v_asyncMode_3685_, v___x_3686_, v___x_3687_);
lean_dec_ref(v_env_3682_);
v_state_3690_ = lean_ctor_get(v___x_3689_, 1);
lean_inc(v_state_3690_);
lean_dec(v___x_3689_);
v_merged_3691_ = lean_ctor_get(v_state_3690_, 0);
v_isSharedCheck_3699_ = !lean_is_exclusive(v_state_3690_);
if (v_isSharedCheck_3699_ == 0)
{
lean_object* v_unused_3700_; 
v_unused_3700_ = lean_ctor_get(v_state_3690_, 1);
lean_dec(v_unused_3700_);
v___x_3693_ = v_state_3690_;
v_isShared_3694_ = v_isSharedCheck_3699_;
goto v_resetjp_3692_;
}
else
{
lean_inc(v_merged_3691_);
lean_dec(v_state_3690_);
v___x_3693_ = lean_box(0);
v_isShared_3694_ = v_isSharedCheck_3699_;
goto v_resetjp_3692_;
}
v_resetjp_3692_:
{
lean_object* v___x_3696_; 
if (v_isShared_3694_ == 0)
{
lean_ctor_set(v___x_3693_, 1, v_merged_3691_);
lean_ctor_set(v___x_3693_, 0, v_o_3678_);
v___x_3696_ = v___x_3693_;
goto v_reusejp_3695_;
}
else
{
lean_object* v_reuseFailAlloc_3698_; 
v_reuseFailAlloc_3698_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3698_, 0, v_o_3678_);
lean_ctor_set(v_reuseFailAlloc_3698_, 1, v_merged_3691_);
v___x_3696_ = v_reuseFailAlloc_3698_;
goto v_reusejp_3695_;
}
v_reusejp_3695_:
{
lean_object* v___x_3697_; 
v___x_3697_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3697_, 0, v___x_3696_);
return v___x_3697_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0_spec__0___redArg___boxed(lean_object* v_o_3701_, lean_object* v___y_3702_, lean_object* v___y_3703_){
_start:
{
lean_object* v_res_3704_; 
v_res_3704_ = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0_spec__0___redArg(v_o_3701_, v___y_3702_);
lean_dec(v___y_3702_);
return v_res_3704_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0(lean_object* v___y_3705_, lean_object* v___y_3706_, lean_object* v___y_3707_, lean_object* v___y_3708_){
_start:
{
lean_object* v___x_3710_; lean_object* v___x_3711_; 
v___x_3710_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_3707_);
v___x_3711_ = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0_spec__0___redArg(v___x_3710_, v___y_3708_);
return v___x_3711_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0___boxed(lean_object* v___y_3712_, lean_object* v___y_3713_, lean_object* v___y_3714_, lean_object* v___y_3715_, lean_object* v___y_3716_){
_start:
{
lean_object* v_res_3717_; 
v_res_3717_ = l_Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0(v___y_3712_, v___y_3713_, v___y_3714_, v___y_3715_);
lean_dec(v___y_3715_);
lean_dec_ref(v___y_3714_);
lean_dec(v___y_3713_);
lean_dec_ref(v___y_3712_);
return v_res_3717_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__1(void){
_start:
{
lean_object* v___x_3719_; lean_object* v___x_3720_; 
v___x_3719_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__0));
v___x_3720_ = l_Lean_stringToMessageData(v___x_3719_);
return v___x_3720_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__3(void){
_start:
{
lean_object* v___x_3722_; lean_object* v___x_3723_; 
v___x_3722_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__2));
v___x_3723_ = l_Lean_stringToMessageData(v___x_3722_);
return v___x_3723_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__5(void){
_start:
{
lean_object* v___x_3725_; lean_object* v___x_3726_; 
v___x_3725_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__4));
v___x_3726_ = l_Lean_stringToMessageData(v___x_3725_);
return v___x_3726_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__7(void){
_start:
{
lean_object* v___x_3728_; lean_object* v___x_3729_; 
v___x_3728_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__6));
v___x_3729_ = l_Lean_stringToMessageData(v___x_3728_);
return v___x_3729_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__9(void){
_start:
{
lean_object* v___x_3731_; lean_object* v___x_3732_; 
v___x_3731_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__8));
v___x_3732_ = l_Lean_stringToMessageData(v___x_3731_);
return v___x_3732_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__11(void){
_start:
{
lean_object* v___x_3735_; lean_object* v___x_3736_; 
v___x_3735_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__10));
v___x_3736_ = l_Lean_MessageData_ofFormat(v___x_3735_);
return v___x_3736_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__13(void){
_start:
{
lean_object* v___x_3738_; lean_object* v___x_3739_; 
v___x_3738_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__12));
v___x_3739_ = l_Lean_stringToMessageData(v___x_3738_);
return v___x_3739_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__15(void){
_start:
{
lean_object* v___x_3741_; lean_object* v___x_3742_; 
v___x_3741_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__14));
v___x_3742_ = l_Lean_stringToMessageData(v___x_3741_);
return v___x_3742_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__17(void){
_start:
{
lean_object* v___x_3744_; lean_object* v___x_3745_; 
v___x_3744_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__16));
v___x_3745_ = l_Lean_stringToMessageData(v___x_3744_);
return v___x_3745_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__19(void){
_start:
{
lean_object* v___x_3747_; lean_object* v___x_3748_; 
v___x_3747_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__18));
v___x_3748_ = l_Lean_stringToMessageData(v___x_3747_);
return v___x_3748_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__21(void){
_start:
{
lean_object* v___x_3750_; lean_object* v___x_3751_; 
v___x_3750_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__20));
v___x_3751_ = l_Lean_stringToMessageData(v___x_3750_);
return v___x_3751_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__23(void){
_start:
{
lean_object* v___x_3753_; lean_object* v___x_3754_; 
v___x_3753_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__22));
v___x_3754_ = l_Lean_stringToMessageData(v___x_3753_);
return v___x_3754_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__25(void){
_start:
{
lean_object* v___x_3756_; lean_object* v___x_3757_; 
v___x_3756_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__24));
v___x_3757_ = l_Lean_stringToMessageData(v___x_3756_);
return v___x_3757_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecated___closed__27(void){
_start:
{
lean_object* v___x_3759_; lean_object* v___x_3760_; 
v___x_3759_ = ((lean_object*)(l_Lean_Linter_checkDeprecated___closed__26));
v___x_3760_ = l_Lean_stringToMessageData(v___x_3759_);
return v___x_3760_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_checkDeprecated(lean_object* v_declName_3761_, lean_object* v_hint_3762_, lean_object* v_a_3763_, lean_object* v_a_3764_, lean_object* v_a_3765_, lean_object* v_a_3766_){
_start:
{
lean_object* v___x_3768_; lean_object* v___x_3769_; lean_object* v_a_3770_; lean_object* v___x_3772_; uint8_t v_isShared_3773_; uint8_t v_isSharedCheck_3968_; 
v___x_3768_ = ((lean_object*)(l_Lean_Linter_instInhabitedDeprecationEntry_default));
v___x_3769_ = l_Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0(v_a_3763_, v_a_3764_, v_a_3765_, v_a_3766_);
v_a_3770_ = lean_ctor_get(v___x_3769_, 0);
v_isSharedCheck_3968_ = !lean_is_exclusive(v___x_3769_);
if (v_isSharedCheck_3968_ == 0)
{
v___x_3772_ = v___x_3769_;
v_isShared_3773_ = v_isSharedCheck_3968_;
goto v_resetjp_3771_;
}
else
{
lean_inc(v_a_3770_);
lean_dec(v___x_3769_);
v___x_3772_ = lean_box(0);
v_isShared_3773_ = v_isSharedCheck_3968_;
goto v_resetjp_3771_;
}
v_resetjp_3771_:
{
lean_object* v___x_3774_; uint8_t v___x_3775_; lean_object* v_extraMsg_3777_; lean_object* v___y_3778_; lean_object* v___y_3779_; lean_object* v___y_3780_; lean_object* v___y_3781_; 
v___x_3774_ = l_Lean_Linter_linter_deprecated;
v___x_3775_ = l_Lean_Linter_getLinterValue(v___x_3774_, v_a_3770_);
lean_dec(v_a_3770_);
if (v___x_3775_ == 0)
{
lean_object* v___x_3791_; lean_object* v___x_3793_; 
lean_dec(v_hint_3762_);
lean_dec(v_declName_3761_);
v___x_3791_ = lean_box(0);
if (v_isShared_3773_ == 0)
{
lean_ctor_set(v___x_3772_, 0, v___x_3791_);
v___x_3793_ = v___x_3772_;
goto v_reusejp_3792_;
}
else
{
lean_object* v_reuseFailAlloc_3794_; 
v_reuseFailAlloc_3794_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3794_, 0, v___x_3791_);
v___x_3793_ = v_reuseFailAlloc_3794_;
goto v_reusejp_3792_;
}
v_reusejp_3792_:
{
return v___x_3793_;
}
}
else
{
lean_object* v___x_3795_; lean_object* v_env_3796_; lean_object* v___x_3797_; lean_object* v___x_3798_; lean_object* v___x_3799_; 
v___x_3795_ = lean_st_ref_get(v_a_3766_);
v_env_3796_ = lean_ctor_get(v___x_3795_, 0);
lean_inc_ref(v_env_3796_);
lean_dec(v___x_3795_);
v___x_3797_ = l_Lean_Linter_deprecatedAttr;
v___x_3798_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_3796_, v_declName_3761_);
lean_inc(v_declName_3761_);
v___x_3799_ = l_Lean_ParametricAttribute_getParam_x3f___redArg(v___x_3768_, v___x_3797_, v_env_3796_, v_declName_3761_, v___x_3798_);
lean_dec(v___x_3798_);
lean_dec_ref(v_env_3796_);
if (lean_obj_tag(v___x_3799_) == 1)
{
lean_object* v_val_3800_; lean_object* v_text_x3f_3801_; 
lean_del_object(v___x_3772_);
v_val_3800_ = lean_ctor_get(v___x_3799_, 0);
lean_inc(v_val_3800_);
lean_dec_ref_known(v___x_3799_, 1);
v_text_x3f_3801_ = lean_ctor_get(v_val_3800_, 1);
if (!lean_is_scalar(v_text_x3f_3801_))
{
lean_object* v_val_3960_; lean_object* v___x_3961_; lean_object* v___x_3962_; lean_object* v___x_3963_; 
lean_inc_ref(v_text_x3f_3801_);
lean_dec(v_val_3800_);
lean_dec(v_hint_3762_);
v_val_3960_ = lean_ctor_get(v_text_x3f_3801_, 0);
lean_inc(v_val_3960_);
lean_dec_ref_known(v_text_x3f_3801_, 1);
v___x_3961_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__27, &l_Lean_Linter_checkDeprecated___closed__27_once, _init_l_Lean_Linter_checkDeprecated___closed__27);
v___x_3962_ = l_Lean_stringToMessageData(v_val_3960_);
v___x_3963_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3963_, 0, v___x_3961_);
lean_ctor_set(v___x_3963_, 1, v___x_3962_);
v_extraMsg_3777_ = v___x_3963_;
v___y_3778_ = v_a_3763_;
v___y_3779_ = v_a_3764_;
v___y_3780_ = v_a_3765_;
v___y_3781_ = v_a_3766_;
goto v___jp_3776_;
}
else
{
lean_object* v_newName_x3f_3802_; 
v_newName_x3f_3802_ = lean_ctor_get(v_val_3800_, 0);
lean_inc(v_newName_x3f_3802_);
lean_dec(v_val_3800_);
if (!lean_is_scalar(v_newName_x3f_3802_))
{
lean_object* v_val_3804_; lean_object* v___x_3805_; lean_object* v___x_3806_; lean_object* v___x_3807_; lean_object* v___x_3808_; lean_object* v___x_3809_; lean_object* v___x_3810_; lean_object* v_env_3811_; uint8_t v___x_3812_; lean_object* v___x_3813_; 
v_val_3804_ = lean_ctor_get(v_newName_x3f_3802_, 0);
lean_inc_n(v_val_3804_, 2);
lean_dec_ref_known(v_newName_x3f_3802_, 1);
v___x_3805_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__3, &l_Lean_Linter_checkDeprecated___closed__3_once, _init_l_Lean_Linter_checkDeprecated___closed__3);
v___x_3806_ = l_Lean_MessageData_ofConstName(v_val_3804_, v___x_3775_);
lean_inc_ref(v___x_3806_);
v___x_3807_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3807_, 0, v___x_3805_);
lean_ctor_set(v___x_3807_, 1, v___x_3806_);
v___x_3808_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__56_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__56_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__56_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_3809_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3809_, 0, v___x_3807_);
lean_ctor_set(v___x_3809_, 1, v___x_3808_);
v___x_3810_ = lean_st_ref_get(v_a_3766_);
v_env_3811_ = lean_ctor_get(v___x_3810_, 0);
lean_inc_ref(v_env_3811_);
lean_dec(v___x_3810_);
v___x_3812_ = 0;
v___x_3813_ = l_Lean_Environment_findConstVal_x3f(v_env_3811_, v_declName_3761_, v___x_3812_);
if (lean_obj_tag(v___x_3813_) == 1)
{
lean_object* v_val_3814_; lean_object* v___x_3815_; 
v_val_3814_ = lean_ctor_get(v___x_3813_, 0);
lean_inc(v_val_3814_);
lean_dec_ref_known(v___x_3813_, 1);
v___x_3815_ = l_Lean_Environment_findConstVal_x3f(v_env_3811_, v_val_3804_, v___x_3812_);
if (lean_obj_tag(v___x_3815_) == 1)
{
lean_object* v_val_3816_; lean_object* v___x_3817_; lean_object* v___x_3818_; lean_object* v___x_3819_; 
v_val_3816_ = lean_ctor_get(v___x_3815_, 0);
lean_inc(v_val_3816_);
lean_dec_ref_known(v___x_3815_, 1);
v___x_3817_ = l_Lean_Name_getPrefix(v_declName_3761_);
v___x_3818_ = l_Lean_Name_getPrefix(v_val_3804_);
v___x_3819_ = l___private_Lean_Linter_Deprecated_0__Lean_Linter_areTypesReduciblyDefEq(v_val_3814_, v_val_3816_, v_a_3763_, v_a_3764_, v_a_3765_, v_a_3766_);
if (lean_ptr_tag(v___x_3819_) == 0)
{
lean_object* v_a_3820_; lean_object* v_msg_3822_; lean_object* v___y_3823_; lean_object* v___y_3824_; lean_object* v___y_3825_; lean_object* v___y_3826_; lean_object* v___y_3852_; lean_object* v___y_3853_; lean_object* v___y_3854_; lean_object* v___y_3855_; lean_object* v___y_3856_; lean_object* v___y_3857_; lean_object* v___y_3872_; lean_object* v___y_3873_; lean_object* v___y_3874_; lean_object* v___y_3875_; lean_object* v___y_3876_; lean_object* v___y_3879_; lean_object* v___y_3880_; lean_object* v___y_3881_; lean_object* v___y_3882_; lean_object* v___y_3883_; lean_object* v___y_3884_; lean_object* v_msg_3892_; lean_object* v___y_3893_; lean_object* v___y_3894_; lean_object* v___y_3895_; lean_object* v___y_3896_; uint8_t v___x_3940_; 
v_a_3820_ = lean_ctor_get(v___x_3819_, 0);
lean_inc(v_a_3820_);
lean_dec_ref_known(v___x_3819_, 1);
v___x_3940_ = lean_unbox(v_a_3820_);
if (v___x_3940_ == 0)
{
lean_object* v_type_3941_; lean_object* v_type_3942_; lean_object* v___x_3943_; lean_object* v___x_3944_; lean_object* v___x_3945_; lean_object* v___x_3946_; lean_object* v___x_3947_; lean_object* v___x_3948_; lean_object* v___x_3949_; lean_object* v___x_3950_; lean_object* v___x_3951_; 
v_type_3941_ = lean_ctor_get(v_val_3816_, 2);
lean_inc_ref(v_type_3941_);
lean_dec(v_val_3816_);
v_type_3942_ = lean_ctor_get(v_val_3814_, 2);
lean_inc_ref(v_type_3942_);
lean_dec(v_val_3814_);
v___x_3943_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__6_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__6_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__6_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_3944_ = l_Lean_indentExpr(v_type_3941_);
v___x_3945_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3945_, 0, v___x_3943_);
lean_ctor_set(v___x_3945_, 1, v___x_3944_);
v___x_3946_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__8_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__8_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__8_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_3947_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3947_, 0, v___x_3945_);
lean_ctor_set(v___x_3947_, 1, v___x_3946_);
v___x_3948_ = l_Lean_indentExpr(v_type_3942_);
v___x_3949_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3949_, 0, v___x_3947_);
lean_ctor_set(v___x_3949_, 1, v___x_3948_);
v___x_3950_ = l_Lean_MessageData_note(v___x_3949_);
v___x_3951_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3951_, 0, v___x_3809_);
lean_ctor_set(v___x_3951_, 1, v___x_3950_);
v_msg_3892_ = v___x_3951_;
v___y_3893_ = v_a_3763_;
v___y_3894_ = v_a_3764_;
v___y_3895_ = v_a_3765_;
v___y_3896_ = v_a_3766_;
goto v___jp_3891_;
}
else
{
lean_dec(v_val_3816_);
lean_dec(v_val_3814_);
v_msg_3892_ = v___x_3809_;
v___y_3893_ = v_a_3763_;
v___y_3894_ = v_a_3764_;
v___y_3895_ = v_a_3765_;
v___y_3896_ = v_a_3766_;
goto v___jp_3891_;
}
v___jp_3821_:
{
uint8_t v___x_3827_; 
v___x_3827_ = lean_unbox(v_a_3820_);
lean_dec(v_a_3820_);
if (v___x_3827_ == 0)
{
lean_dec(v_val_3804_);
lean_dec(v_hint_3762_);
v_extraMsg_3777_ = v_msg_3822_;
v___y_3778_ = v___y_3823_;
v___y_3779_ = v___y_3824_;
v___y_3780_ = v___y_3825_;
v___y_3781_ = v___y_3826_;
goto v___jp_3776_;
}
else
{
if (!lean_is_scalar(v_hint_3762_))
{
lean_object* v_mk_3839_; lean_object* v___x_3840_; 
v_mk_3839_ = lean_ctor_get(v_hint_3762_, 0);
lean_inc_ref(v_mk_3839_);
lean_dec_ref_known(v_hint_3762_, 1);
lean_inc(v___y_3826_);
lean_inc_ref(v___y_3825_);
lean_inc(v___y_3824_);
lean_inc_ref(v___y_3823_);
v___x_3840_ = lean_apply_6(v_mk_3839_, v_val_3804_, v___y_3823_, v___y_3824_, v___y_3825_, v___y_3826_, lean_box(0));
if (lean_ptr_tag(v___x_3840_) == 0)
{
lean_object* v_a_3841_; lean_object* v___x_3842_; 
v_a_3841_ = lean_ctor_get(v___x_3840_, 0);
lean_inc(v_a_3841_);
lean_dec_ref_known(v___x_3840_, 1);
v___x_3842_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3842_, 0, v_msg_3822_);
lean_ctor_set(v___x_3842_, 1, v_a_3841_);
v_extraMsg_3777_ = v___x_3842_;
v___y_3778_ = v___y_3823_;
v___y_3779_ = v___y_3824_;
v___y_3780_ = v___y_3825_;
v___y_3781_ = v___y_3826_;
goto v___jp_3776_;
}
else
{
lean_object* v_a_3843_; lean_object* v___x_3845_; uint8_t v_isShared_3846_; uint8_t v_isSharedCheck_3850_; 
lean_dec_ref(v_msg_3822_);
lean_dec(v_declName_3761_);
v_a_3843_ = lean_ctor_get(v___x_3840_, 0);
v_isSharedCheck_3850_ = !lean_is_exclusive(v___x_3840_);
if (v_isSharedCheck_3850_ == 0)
{
v___x_3845_ = v___x_3840_;
v_isShared_3846_ = v_isSharedCheck_3850_;
goto v_resetjp_3844_;
}
else
{
lean_inc(v_a_3843_);
lean_dec(v___x_3840_);
v___x_3845_ = lean_box(0);
v_isShared_3846_ = v_isSharedCheck_3850_;
goto v_resetjp_3844_;
}
v_resetjp_3844_:
{
lean_object* v___x_3848_; 
if (v_isShared_3846_ == 0)
{
v___x_3848_ = v___x_3845_;
goto v_reusejp_3847_;
}
else
{
lean_object* v_reuseFailAlloc_3849_; 
v_reuseFailAlloc_3849_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3849_, 0, v_a_3843_);
v___x_3848_ = v_reuseFailAlloc_3849_;
goto v_reusejp_3847_;
}
v_reusejp_3847_:
{
return v___x_3848_;
}
}
}
}
else
switch(lean_unbox(v_hint_3762_))
{
case 0:
{
lean_dec(v_val_3804_);
v_extraMsg_3777_ = v_msg_3822_;
v___y_3778_ = v___y_3823_;
v___y_3779_ = v___y_3824_;
v___y_3780_ = v___y_3825_;
v___y_3781_ = v___y_3826_;
goto v___jp_3776_;
}
default: 
{
lean_object* v___x_3828_; 
lean_inc(v_declName_3761_);
v___x_3828_ = l_Lean_Linter_mkIdentHint(v_declName_3761_, v_val_3804_, v___y_3823_, v___y_3824_, v___y_3825_, v___y_3826_);
if (lean_ptr_tag(v___x_3828_) == 0)
{
lean_object* v_a_3829_; lean_object* v___x_3830_; 
v_a_3829_ = lean_ctor_get(v___x_3828_, 0);
lean_inc(v_a_3829_);
lean_dec_ref_known(v___x_3828_, 1);
v___x_3830_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3830_, 0, v_msg_3822_);
lean_ctor_set(v___x_3830_, 1, v_a_3829_);
v_extraMsg_3777_ = v___x_3830_;
v___y_3778_ = v___y_3823_;
v___y_3779_ = v___y_3824_;
v___y_3780_ = v___y_3825_;
v___y_3781_ = v___y_3826_;
goto v___jp_3776_;
}
else
{
lean_object* v_a_3831_; lean_object* v___x_3833_; uint8_t v_isShared_3834_; uint8_t v_isSharedCheck_3838_; 
lean_dec_ref(v_msg_3822_);
lean_dec(v_declName_3761_);
v_a_3831_ = lean_ctor_get(v___x_3828_, 0);
v_isSharedCheck_3838_ = !lean_is_exclusive(v___x_3828_);
if (v_isSharedCheck_3838_ == 0)
{
v___x_3833_ = v___x_3828_;
v_isShared_3834_ = v_isSharedCheck_3838_;
goto v_resetjp_3832_;
}
else
{
lean_inc(v_a_3831_);
lean_dec(v___x_3828_);
v___x_3833_ = lean_box(0);
v_isShared_3834_ = v_isSharedCheck_3838_;
goto v_resetjp_3832_;
}
v_resetjp_3832_:
{
lean_object* v___x_3836_; 
if (v_isShared_3834_ == 0)
{
v___x_3836_ = v___x_3833_;
goto v_reusejp_3835_;
}
else
{
lean_object* v_reuseFailAlloc_3837_; 
v_reuseFailAlloc_3837_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3837_, 0, v_a_3831_);
v___x_3836_ = v_reuseFailAlloc_3837_;
goto v_reusejp_3835_;
}
v_reusejp_3835_:
{
return v___x_3836_;
}
}
}
}
}
}
}
v___jp_3851_:
{
lean_object* v___x_3858_; lean_object* v___x_3859_; lean_object* v___x_3860_; lean_object* v___x_3861_; lean_object* v___x_3862_; lean_object* v___x_3863_; lean_object* v___x_3864_; lean_object* v___x_3865_; lean_object* v___x_3866_; lean_object* v___x_3867_; lean_object* v___x_3868_; lean_object* v___x_3869_; lean_object* v___x_3870_; 
v___x_3858_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_3859_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3859_, 0, v___x_3858_);
lean_ctor_set(v___x_3859_, 1, v___x_3806_);
v___x_3860_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__5, &l_Lean_Linter_checkDeprecated___closed__5_once, _init_l_Lean_Linter_checkDeprecated___closed__5);
v___x_3861_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3861_, 0, v___x_3859_);
lean_ctor_set(v___x_3861_, 1, v___x_3860_);
v___x_3862_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3862_, 0, v___x_3861_);
lean_ctor_set(v___x_3862_, 1, v___y_3857_);
v___x_3863_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__7, &l_Lean_Linter_checkDeprecated___closed__7_once, _init_l_Lean_Linter_checkDeprecated___closed__7);
v___x_3864_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3864_, 0, v___x_3862_);
lean_ctor_set(v___x_3864_, 1, v___x_3863_);
v___x_3865_ = l_Lean_MessageData_ofName(v___x_3818_);
v___x_3866_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3866_, 0, v___x_3864_);
lean_ctor_set(v___x_3866_, 1, v___x_3865_);
v___x_3867_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__9, &l_Lean_Linter_checkDeprecated___closed__9_once, _init_l_Lean_Linter_checkDeprecated___closed__9);
v___x_3868_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3868_, 0, v___x_3866_);
lean_ctor_set(v___x_3868_, 1, v___x_3867_);
v___x_3869_ = l_Lean_MessageData_note(v___x_3868_);
v___x_3870_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3870_, 0, v___y_3854_);
lean_ctor_set(v___x_3870_, 1, v___x_3869_);
v_msg_3822_ = v___x_3870_;
v___y_3823_ = v___y_3852_;
v___y_3824_ = v___y_3856_;
v___y_3825_ = v___y_3855_;
v___y_3826_ = v___y_3853_;
goto v___jp_3821_;
}
v___jp_3871_:
{
lean_object* v___x_3877_; 
v___x_3877_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__11, &l_Lean_Linter_checkDeprecated___closed__11_once, _init_l_Lean_Linter_checkDeprecated___closed__11);
v___y_3852_ = v___y_3872_;
v___y_3853_ = v___y_3873_;
v___y_3854_ = v___y_3874_;
v___y_3855_ = v___y_3875_;
v___y_3856_ = v___y_3876_;
v___y_3857_ = v___x_3877_;
goto v___jp_3851_;
}
v___jp_3878_:
{
lean_object* v___x_3885_; lean_object* v___x_3886_; lean_object* v___x_3887_; lean_object* v___x_3888_; lean_object* v___x_3889_; lean_object* v___x_3890_; 
v___x_3885_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__13, &l_Lean_Linter_checkDeprecated___closed__13_once, _init_l_Lean_Linter_checkDeprecated___closed__13);
v___x_3886_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3886_, 0, v___x_3885_);
lean_ctor_set(v___x_3886_, 1, v___y_3884_);
v___x_3887_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__15, &l_Lean_Linter_checkDeprecated___closed__15_once, _init_l_Lean_Linter_checkDeprecated___closed__15);
v___x_3888_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3888_, 0, v___x_3886_);
lean_ctor_set(v___x_3888_, 1, v___x_3887_);
v___x_3889_ = l_Lean_MessageData_note(v___x_3888_);
v___x_3890_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3890_, 0, v___y_3881_);
lean_ctor_set(v___x_3890_, 1, v___x_3889_);
v_msg_3822_ = v___x_3890_;
v___y_3823_ = v___y_3879_;
v___y_3824_ = v___y_3883_;
v___y_3825_ = v___y_3882_;
v___y_3826_ = v___y_3880_;
goto v___jp_3821_;
}
v___jp_3891_:
{
uint8_t v___x_3897_; 
v___x_3897_ = l_Lean_Name_isAnonymous(v___x_3817_);
if (v___x_3897_ == 0)
{
uint8_t v___x_3898_; 
v___x_3898_ = lean_name_eq(v___x_3817_, v___x_3818_);
lean_dec(v___x_3817_);
if (v___x_3898_ == 0)
{
lean_dec(v___x_3818_);
lean_dec_ref(v_env_3811_);
lean_dec_ref(v___x_3806_);
if (lean_obj_tag(v_declName_3761_) == 1)
{
lean_object* v_str_3899_; lean_object* v___x_3900_; lean_object* v___x_3901_; lean_object* v___x_3902_; lean_object* v___x_3903_; lean_object* v___x_3904_; lean_object* v___x_3905_; lean_object* v___x_3906_; lean_object* v___x_3907_; lean_object* v___x_3908_; 
v_str_3899_ = lean_ctor_get(v_declName_3761_, 1);
v___x_3900_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__17, &l_Lean_Linter_checkDeprecated___closed__17_once, _init_l_Lean_Linter_checkDeprecated___closed__17);
lean_inc_ref(v_str_3899_);
v___x_3901_ = l_Lean_stringToMessageData(v_str_3899_);
v___x_3902_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3902_, 0, v___x_3900_);
lean_ctor_set(v___x_3902_, 1, v___x_3901_);
v___x_3903_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__19, &l_Lean_Linter_checkDeprecated___closed__19_once, _init_l_Lean_Linter_checkDeprecated___closed__19);
v___x_3904_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3904_, 0, v___x_3902_);
lean_ctor_set(v___x_3904_, 1, v___x_3903_);
lean_inc(v_val_3804_);
v___x_3905_ = l_Lean_MessageData_ofConstName(v_val_3804_, v___x_3897_);
v___x_3906_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3906_, 0, v___x_3904_);
lean_ctor_set(v___x_3906_, 1, v___x_3905_);
v___x_3907_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__21, &l_Lean_Linter_checkDeprecated___closed__21_once, _init_l_Lean_Linter_checkDeprecated___closed__21);
v___x_3908_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3908_, 0, v___x_3906_);
lean_ctor_set(v___x_3908_, 1, v___x_3907_);
v___y_3879_ = v___y_3893_;
v___y_3880_ = v___y_3896_;
v___y_3881_ = v_msg_3892_;
v___y_3882_ = v___y_3895_;
v___y_3883_ = v___y_3894_;
v___y_3884_ = v___x_3908_;
goto v___jp_3878_;
}
else
{
lean_object* v___x_3909_; 
v___x_3909_ = l_Lean_MessageData_nil;
v___y_3879_ = v___y_3893_;
v___y_3880_ = v___y_3896_;
v___y_3881_ = v_msg_3892_;
v___y_3882_ = v___y_3895_;
v___y_3883_ = v___y_3894_;
v___y_3884_ = v___x_3909_;
goto v___jp_3878_;
}
}
else
{
uint8_t v___x_3910_; 
lean_inc(v_declName_3761_);
v___x_3910_ = l_Lean_isProtected(v_env_3811_, v_declName_3761_);
if (v___x_3910_ == 0)
{
uint8_t v___x_3911_; 
lean_inc(v_val_3804_);
v___x_3911_ = l_Lean_isProtected(v_env_3811_, v_val_3804_);
lean_dec_ref(v_env_3811_);
if (v___x_3911_ == 0)
{
lean_dec(v___x_3818_);
lean_dec_ref(v___x_3806_);
v_msg_3822_ = v_msg_3892_;
v___y_3823_ = v___y_3893_;
v___y_3824_ = v___y_3894_;
v___y_3825_ = v___y_3895_;
v___y_3826_ = v___y_3896_;
goto v___jp_3821_;
}
else
{
lean_object* v___x_3912_; lean_object* v___x_3913_; lean_object* v___x_3914_; lean_object* v___x_3915_; lean_object* v___x_3916_; lean_object* v___x_3917_; 
v___x_3912_ = l_Lean_Name_revIter(v___x_3818_);
v___x_3913_ = lean_unsigned_to_nat(3u);
v___x_3914_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3914_, 0, v___x_3913_);
lean_ctor_set(v___x_3914_, 1, v___x_3912_);
v___x_3915_ = ((lean_object*)(l_Lean_unresolveNameGlobal_x3f___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__15___closed__0));
v___x_3916_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Linter_checkDeprecated_spec__1___redArg(v___x_3914_, v___x_3915_);
v___x_3917_ = lean_array_to_list(v___x_3916_);
if (lean_obj_tag(v___x_3917_) == 1)
{
lean_object* v_tail_3918_; 
v_tail_3918_ = lean_ctor_get(v___x_3917_, 1);
lean_inc(v_tail_3918_);
if (lean_obj_tag(v_tail_3918_) == 1)
{
lean_object* v_tail_3919_; lean_object* v___x_3921_; uint8_t v_isShared_3922_; uint8_t v_isSharedCheck_3938_; 
v_tail_3919_ = lean_ctor_get(v_tail_3918_, 1);
v_isSharedCheck_3938_ = !lean_is_exclusive(v_tail_3918_);
if (v_isSharedCheck_3938_ == 0)
{
lean_object* v_unused_3939_; 
v_unused_3939_ = lean_ctor_get(v_tail_3918_, 0);
lean_dec(v_unused_3939_);
v___x_3921_ = v_tail_3918_;
v_isShared_3922_ = v_isSharedCheck_3938_;
goto v_resetjp_3920_;
}
else
{
lean_inc(v_tail_3919_);
lean_dec(v_tail_3918_);
v___x_3921_ = lean_box(0);
v_isShared_3922_ = v_isSharedCheck_3938_;
goto v_resetjp_3920_;
}
v_resetjp_3920_:
{
if (lean_obj_tag(v_tail_3919_) == 0)
{
lean_object* v_head_3923_; lean_object* v___x_3925_; uint8_t v_isShared_3926_; uint8_t v_isSharedCheck_3936_; 
v_head_3923_ = lean_ctor_get(v___x_3917_, 0);
v_isSharedCheck_3936_ = !lean_is_exclusive(v___x_3917_);
if (v_isSharedCheck_3936_ == 0)
{
lean_object* v_unused_3937_; 
v_unused_3937_ = lean_ctor_get(v___x_3917_, 1);
lean_dec(v_unused_3937_);
v___x_3925_ = v___x_3917_;
v_isShared_3926_ = v_isSharedCheck_3936_;
goto v_resetjp_3924_;
}
else
{
lean_inc(v_head_3923_);
lean_dec(v___x_3917_);
v___x_3925_ = lean_box(0);
v_isShared_3926_ = v_isSharedCheck_3936_;
goto v_resetjp_3924_;
}
v_resetjp_3924_:
{
lean_object* v___x_3927_; lean_object* v___x_3928_; lean_object* v___x_3930_; 
v___x_3927_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__23, &l_Lean_Linter_checkDeprecated___closed__23_once, _init_l_Lean_Linter_checkDeprecated___closed__23);
v___x_3928_ = l_Lean_MessageData_ofName(v_head_3923_);
if (v_isShared_3922_ == 0)
{
lean_ctor_set_tag(v___x_3921_, 7);
lean_ctor_set(v___x_3921_, 1, v___x_3928_);
lean_ctor_set(v___x_3921_, 0, v___x_3927_);
v___x_3930_ = v___x_3921_;
goto v_reusejp_3929_;
}
else
{
lean_object* v_reuseFailAlloc_3935_; 
v_reuseFailAlloc_3935_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3935_, 0, v___x_3927_);
lean_ctor_set(v_reuseFailAlloc_3935_, 1, v___x_3928_);
v___x_3930_ = v_reuseFailAlloc_3935_;
goto v_reusejp_3929_;
}
v_reusejp_3929_:
{
lean_object* v___x_3931_; lean_object* v___x_3933_; 
v___x_3931_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__25, &l_Lean_Linter_checkDeprecated___closed__25_once, _init_l_Lean_Linter_checkDeprecated___closed__25);
if (v_isShared_3926_ == 0)
{
lean_ctor_set_tag(v___x_3925_, 7);
lean_ctor_set(v___x_3925_, 1, v___x_3931_);
lean_ctor_set(v___x_3925_, 0, v___x_3930_);
v___x_3933_ = v___x_3925_;
goto v_reusejp_3932_;
}
else
{
lean_object* v_reuseFailAlloc_3934_; 
v_reuseFailAlloc_3934_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3934_, 0, v___x_3930_);
lean_ctor_set(v_reuseFailAlloc_3934_, 1, v___x_3931_);
v___x_3933_ = v_reuseFailAlloc_3934_;
goto v_reusejp_3932_;
}
v_reusejp_3932_:
{
v___y_3852_ = v___y_3893_;
v___y_3853_ = v___y_3896_;
v___y_3854_ = v_msg_3892_;
v___y_3855_ = v___y_3895_;
v___y_3856_ = v___y_3894_;
v___y_3857_ = v___x_3933_;
goto v___jp_3851_;
}
}
}
}
else
{
lean_del_object(v___x_3921_);
lean_dec(v_tail_3919_);
lean_dec_ref_known(v___x_3917_, 2);
v___y_3872_ = v___y_3893_;
v___y_3873_ = v___y_3896_;
v___y_3874_ = v_msg_3892_;
v___y_3875_ = v___y_3895_;
v___y_3876_ = v___y_3894_;
goto v___jp_3871_;
}
}
}
else
{
lean_dec_ref_known(v___x_3917_, 2);
lean_dec(v_tail_3918_);
v___y_3872_ = v___y_3893_;
v___y_3873_ = v___y_3896_;
v___y_3874_ = v_msg_3892_;
v___y_3875_ = v___y_3895_;
v___y_3876_ = v___y_3894_;
goto v___jp_3871_;
}
}
else
{
lean_dec(v___x_3917_);
v___y_3872_ = v___y_3893_;
v___y_3873_ = v___y_3896_;
v___y_3874_ = v_msg_3892_;
v___y_3875_ = v___y_3895_;
v___y_3876_ = v___y_3894_;
goto v___jp_3871_;
}
}
}
else
{
lean_dec(v___x_3818_);
lean_dec_ref(v_env_3811_);
lean_dec_ref(v___x_3806_);
v_msg_3822_ = v_msg_3892_;
v___y_3823_ = v___y_3893_;
v___y_3824_ = v___y_3894_;
v___y_3825_ = v___y_3895_;
v___y_3826_ = v___y_3896_;
goto v___jp_3821_;
}
}
}
else
{
lean_dec(v___x_3818_);
lean_dec(v___x_3817_);
lean_dec_ref(v_env_3811_);
lean_dec_ref(v___x_3806_);
v_msg_3822_ = v_msg_3892_;
v___y_3823_ = v___y_3893_;
v___y_3824_ = v___y_3894_;
v___y_3825_ = v___y_3895_;
v___y_3826_ = v___y_3896_;
goto v___jp_3821_;
}
}
}
else
{
lean_object* v_a_3952_; lean_object* v___x_3954_; uint8_t v_isShared_3955_; uint8_t v_isSharedCheck_3959_; 
lean_dec(v___x_3818_);
lean_dec(v___x_3817_);
lean_dec(v_val_3816_);
lean_dec(v_val_3814_);
lean_dec_ref(v_env_3811_);
lean_dec_ref_known(v___x_3809_, 2);
lean_dec_ref(v___x_3806_);
lean_dec(v_val_3804_);
lean_dec(v_hint_3762_);
lean_dec(v_declName_3761_);
v_a_3952_ = lean_ctor_get(v___x_3819_, 0);
v_isSharedCheck_3959_ = !lean_is_exclusive(v___x_3819_);
if (v_isSharedCheck_3959_ == 0)
{
v___x_3954_ = v___x_3819_;
v_isShared_3955_ = v_isSharedCheck_3959_;
goto v_resetjp_3953_;
}
else
{
lean_inc(v_a_3952_);
lean_dec(v___x_3819_);
v___x_3954_ = lean_box(0);
v_isShared_3955_ = v_isSharedCheck_3959_;
goto v_resetjp_3953_;
}
v_resetjp_3953_:
{
lean_object* v___x_3957_; 
if (v_isShared_3955_ == 0)
{
v___x_3957_ = v___x_3954_;
goto v_reusejp_3956_;
}
else
{
lean_object* v_reuseFailAlloc_3958_; 
v_reuseFailAlloc_3958_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3958_, 0, v_a_3952_);
v___x_3957_ = v_reuseFailAlloc_3958_;
goto v_reusejp_3956_;
}
v_reusejp_3956_:
{
return v___x_3957_;
}
}
}
}
else
{
lean_dec(v___x_3815_);
lean_dec(v_val_3814_);
lean_dec_ref(v_env_3811_);
lean_dec_ref(v___x_3806_);
lean_dec(v_val_3804_);
lean_dec(v_hint_3762_);
v_extraMsg_3777_ = v___x_3809_;
v___y_3778_ = v_a_3763_;
v___y_3779_ = v_a_3764_;
v___y_3780_ = v_a_3765_;
v___y_3781_ = v_a_3766_;
goto v___jp_3776_;
}
}
else
{
lean_dec(v___x_3813_);
lean_dec_ref(v_env_3811_);
lean_dec_ref(v___x_3806_);
lean_dec(v_val_3804_);
lean_dec(v_hint_3762_);
v_extraMsg_3777_ = v___x_3809_;
v___y_3778_ = v_a_3763_;
v___y_3779_ = v_a_3764_;
v___y_3780_ = v_a_3765_;
v___y_3781_ = v_a_3766_;
goto v___jp_3776_;
}
}
else
{
lean_object* v___x_3803_; 
lean_dec(v_hint_3762_);
v___x_3803_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__12, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__12_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__2_spec__4___closed__12);
v_extraMsg_3777_ = v___x_3803_;
v___y_3778_ = v_a_3763_;
v___y_3779_ = v_a_3764_;
v___y_3780_ = v_a_3765_;
v___y_3781_ = v_a_3766_;
goto v___jp_3776_;
}
}
}
else
{
lean_object* v___x_3964_; lean_object* v___x_3966_; 
lean_dec(v___x_3799_);
lean_dec(v_hint_3762_);
lean_dec(v_declName_3761_);
v___x_3964_ = lean_box(0);
if (v_isShared_3773_ == 0)
{
lean_ctor_set(v___x_3772_, 0, v___x_3964_);
v___x_3966_ = v___x_3772_;
goto v_reusejp_3965_;
}
else
{
lean_object* v_reuseFailAlloc_3967_; 
v_reuseFailAlloc_3967_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3967_, 0, v___x_3964_);
v___x_3966_ = v_reuseFailAlloc_3967_;
goto v_reusejp_3965_;
}
v_reusejp_3965_:
{
return v___x_3966_;
}
}
}
v___jp_3776_:
{
lean_object* v___x_3782_; lean_object* v___x_3783_; lean_object* v___x_3784_; lean_object* v___x_3785_; lean_object* v___x_3786_; lean_object* v___x_3787_; lean_object* v___x_3788_; lean_object* v___x_3789_; lean_object* v___x_3790_; 
v___x_3782_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_3783_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_3784_ = l_Lean_MessageData_ofConstName(v_declName_3761_, v___x_3775_);
v___x_3785_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3785_, 0, v___x_3783_);
lean_ctor_set(v___x_3785_, 1, v___x_3784_);
v___x_3786_ = lean_obj_once(&l_Lean_Linter_checkDeprecated___closed__1, &l_Lean_Linter_checkDeprecated___closed__1_once, _init_l_Lean_Linter_checkDeprecated___closed__1);
v___x_3787_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3787_, 0, v___x_3785_);
lean_ctor_set(v___x_3787_, 1, v___x_3786_);
v___x_3788_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3788_, 0, v___x_3787_);
lean_ctor_set(v___x_3788_, 1, v_extraMsg_3777_);
v___x_3789_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3789_, 0, v___x_3782_);
lean_ctor_set(v___x_3789_, 1, v___x_3788_);
v___x_3790_ = l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__43(v___x_3789_, v___y_3778_, v___y_3779_, v___y_3780_, v___y_3781_);
return v___x_3790_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_checkDeprecated___boxed(lean_object* v_declName_3969_, lean_object* v_hint_3970_, lean_object* v_a_3971_, lean_object* v_a_3972_, lean_object* v_a_3973_, lean_object* v_a_3974_, lean_object* v_a_3975_){
_start:
{
lean_object* v_res_3976_; 
v_res_3976_ = l_Lean_Linter_checkDeprecated(v_declName_3969_, v_hint_3970_, v_a_3971_, v_a_3972_, v_a_3973_, v_a_3974_);
lean_dec(v_a_3974_);
lean_dec_ref(v_a_3973_);
lean_dec(v_a_3972_);
lean_dec_ref(v_a_3971_);
return v_res_3976_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0_spec__0(lean_object* v_o_3977_, lean_object* v___y_3978_, lean_object* v___y_3979_, lean_object* v___y_3980_, lean_object* v___y_3981_){
_start:
{
lean_object* v___x_3983_; 
v___x_3983_ = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0_spec__0___redArg(v_o_3977_, v___y_3981_);
return v___x_3983_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0_spec__0___boxed(lean_object* v_o_3984_, lean_object* v___y_3985_, lean_object* v___y_3986_, lean_object* v___y_3987_, lean_object* v___y_3988_, lean_object* v___y_3989_){
_start:
{
lean_object* v_res_3990_; 
v_res_3990_ = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0_spec__0(v_o_3984_, v___y_3985_, v___y_3986_, v___y_3987_, v___y_3988_);
lean_dec(v___y_3988_);
lean_dec_ref(v___y_3987_);
lean_dec(v___y_3986_);
lean_dec_ref(v___y_3985_);
return v_res_3990_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Linter_checkDeprecated_spec__1(lean_object* v_inst_3991_, lean_object* v_R_3992_, lean_object* v_a_3993_, lean_object* v_b_3994_){
_start:
{
lean_object* v___x_3995_; 
v___x_3995_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Linter_checkDeprecated_spec__1___redArg(v_a_3993_, v_b_3994_);
return v___x_3995_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_checkDeprecatedAt(lean_object* v_ref_3996_, lean_object* v_declName_3997_, lean_object* v_hint_3998_, lean_object* v_a_3999_, lean_object* v_a_4000_, lean_object* v_a_4001_, lean_object* v_a_4002_){
_start:
{
lean_object* v_toCold_4004_; lean_object* v_currRecDepth_4005_; lean_object* v_ref_4006_; uint16_t v_optionFlags_4007_; uint8_t v_suppressElabErrors_4008_; uint8_t v_checkDeprecated_4009_; uint8_t v_isRecordingDeps_4010_; lean_object* v_ref_4011_; lean_object* v___x_4012_; lean_object* v___x_4013_; 
v_toCold_4004_ = lean_ctor_get(v_a_4001_, 0);
v_currRecDepth_4005_ = lean_ctor_get(v_a_4001_, 1);
v_ref_4006_ = lean_ctor_get(v_a_4001_, 2);
v_optionFlags_4007_ = lean_ctor_get_uint16(v_a_4001_, sizeof(void*)*3);
v_suppressElabErrors_4008_ = lean_ctor_get_uint8(v_a_4001_, sizeof(void*)*3 + 2);
v_checkDeprecated_4009_ = lean_ctor_get_uint8(v_a_4001_, sizeof(void*)*3 + 3);
v_isRecordingDeps_4010_ = lean_ctor_get_uint8(v_a_4001_, sizeof(void*)*3 + 4);
v_ref_4011_ = l_Lean_replaceRef(v_ref_3996_, v_ref_4006_);
lean_inc(v_currRecDepth_4005_);
lean_inc_ref(v_toCold_4004_);
v___x_4012_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_4012_, 0, v_toCold_4004_);
lean_ctor_set(v___x_4012_, 1, v_currRecDepth_4005_);
lean_ctor_set(v___x_4012_, 2, v_ref_4011_);
lean_ctor_set_uint16(v___x_4012_, sizeof(void*)*3, v_optionFlags_4007_);
lean_ctor_set_uint8(v___x_4012_, sizeof(void*)*3 + 2, v_suppressElabErrors_4008_);
lean_ctor_set_uint8(v___x_4012_, sizeof(void*)*3 + 3, v_checkDeprecated_4009_);
lean_ctor_set_uint8(v___x_4012_, sizeof(void*)*3 + 4, v_isRecordingDeps_4010_);
v___x_4013_ = l_Lean_Core_shouldCheckDeprecated___redArg(v_ref_3996_, v___x_4012_);
if (lean_ptr_tag(v___x_4013_) == 0)
{
lean_object* v_a_4014_; lean_object* v___x_4016_; uint8_t v_isShared_4017_; uint8_t v_isSharedCheck_4024_; 
v_a_4014_ = lean_ctor_get(v___x_4013_, 0);
v_isSharedCheck_4024_ = !lean_is_exclusive(v___x_4013_);
if (v_isSharedCheck_4024_ == 0)
{
v___x_4016_ = v___x_4013_;
v_isShared_4017_ = v_isSharedCheck_4024_;
goto v_resetjp_4015_;
}
else
{
lean_inc(v_a_4014_);
lean_dec(v___x_4013_);
v___x_4016_ = lean_box(0);
v_isShared_4017_ = v_isSharedCheck_4024_;
goto v_resetjp_4015_;
}
v_resetjp_4015_:
{
uint8_t v___x_4018_; 
v___x_4018_ = lean_unbox(v_a_4014_);
lean_dec(v_a_4014_);
if (v___x_4018_ == 0)
{
lean_object* v___x_4019_; lean_object* v___x_4021_; 
lean_dec_ref_known(v___x_4012_, 3);
lean_dec(v_hint_3998_);
lean_dec(v_declName_3997_);
v___x_4019_ = lean_box(0);
if (v_isShared_4017_ == 0)
{
lean_ctor_set(v___x_4016_, 0, v___x_4019_);
v___x_4021_ = v___x_4016_;
goto v_reusejp_4020_;
}
else
{
lean_object* v_reuseFailAlloc_4022_; 
v_reuseFailAlloc_4022_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4022_, 0, v___x_4019_);
v___x_4021_ = v_reuseFailAlloc_4022_;
goto v_reusejp_4020_;
}
v_reusejp_4020_:
{
return v___x_4021_;
}
}
else
{
lean_object* v___x_4023_; 
lean_del_object(v___x_4016_);
v___x_4023_ = l_Lean_Linter_checkDeprecated(v_declName_3997_, v_hint_3998_, v_a_3999_, v_a_4000_, v___x_4012_, v_a_4002_);
lean_dec_ref_known(v___x_4012_, 3);
return v___x_4023_;
}
}
}
else
{
lean_object* v_a_4025_; lean_object* v___x_4027_; uint8_t v_isShared_4028_; uint8_t v_isSharedCheck_4032_; 
lean_dec_ref_known(v___x_4012_, 3);
lean_dec(v_hint_3998_);
lean_dec(v_declName_3997_);
v_a_4025_ = lean_ctor_get(v___x_4013_, 0);
v_isSharedCheck_4032_ = !lean_is_exclusive(v___x_4013_);
if (v_isSharedCheck_4032_ == 0)
{
v___x_4027_ = v___x_4013_;
v_isShared_4028_ = v_isSharedCheck_4032_;
goto v_resetjp_4026_;
}
else
{
lean_inc(v_a_4025_);
lean_dec(v___x_4013_);
v___x_4027_ = lean_box(0);
v_isShared_4028_ = v_isSharedCheck_4032_;
goto v_resetjp_4026_;
}
v_resetjp_4026_:
{
lean_object* v___x_4030_; 
if (v_isShared_4028_ == 0)
{
v___x_4030_ = v___x_4027_;
goto v_reusejp_4029_;
}
else
{
lean_object* v_reuseFailAlloc_4031_; 
v_reuseFailAlloc_4031_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4031_, 0, v_a_4025_);
v___x_4030_ = v_reuseFailAlloc_4031_;
goto v_reusejp_4029_;
}
v_reusejp_4029_:
{
return v___x_4030_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_checkDeprecatedAt___boxed(lean_object* v_ref_4033_, lean_object* v_declName_4034_, lean_object* v_hint_4035_, lean_object* v_a_4036_, lean_object* v_a_4037_, lean_object* v_a_4038_, lean_object* v_a_4039_, lean_object* v_a_4040_){
_start:
{
lean_object* v_res_4041_; 
v_res_4041_ = l_Lean_Linter_checkDeprecatedAt(v_ref_4033_, v_declName_4034_, v_hint_4035_, v_a_4036_, v_a_4037_, v_a_4038_, v_a_4039_);
lean_dec(v_a_4039_);
lean_dec_ref(v_a_4038_);
lean_dec(v_a_4037_);
lean_dec_ref(v_a_4036_);
lean_dec(v_ref_4033_);
return v_res_4041_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Linter_mkListRemovalSuggestion_spec__0(size_t v_sz_4042_, size_t v_i_4043_, lean_object* v_bs_4044_){
_start:
{
uint8_t v___x_4045_; 
v___x_4045_ = lean_usize_dec_lt(v_i_4043_, v_sz_4042_);
if (v___x_4045_ == 0)
{
lean_object* v___x_4046_; 
v___x_4046_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4046_, 0, v_bs_4044_);
return v___x_4046_;
}
else
{
lean_object* v_v_4047_; lean_object* v___x_4048_; 
v_v_4047_ = lean_array_uget_borrowed(v_bs_4044_, v_i_4043_);
v___x_4048_ = l_Lean_Syntax_getRange_x3f(v_v_4047_, v___x_4045_);
if (!lean_is_scalar(v___x_4048_))
{
lean_object* v_val_4050_; lean_object* v___x_4051_; lean_object* v_bs_x27_4052_; size_t v___x_4053_; size_t v___x_4054_; lean_object* v___x_4055_; 
v_val_4050_ = lean_ctor_get(v___x_4048_, 0);
lean_inc(v_val_4050_);
lean_dec_ref_known(v___x_4048_, 1);
v___x_4051_ = lean_unsigned_to_nat(0u);
v_bs_x27_4052_ = lean_array_uset(v_bs_4044_, v_i_4043_, v___x_4051_);
v___x_4053_ = ((size_t)1ULL);
v___x_4054_ = lean_usize_add(v_i_4043_, v___x_4053_);
v___x_4055_ = lean_array_uset(v_bs_x27_4052_, v_i_4043_, v_val_4050_);
v_i_4043_ = v___x_4054_;
v_bs_4044_ = v___x_4055_;
goto _start;
}
else
{
lean_object* v___x_4049_; 
lean_dec_ref(v_bs_4044_);
v___x_4049_ = lean_box(0);
return v___x_4049_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Linter_mkListRemovalSuggestion_spec__0___boxed(lean_object* v_sz_4057_, lean_object* v_i_4058_, lean_object* v_bs_4059_){
_start:
{
size_t v_sz_boxed_4060_; size_t v_i_boxed_4061_; lean_object* v_res_4062_; 
v_sz_boxed_4060_ = lean_unbox_usize(v_sz_4057_);
lean_dec(v_sz_4057_);
v_i_boxed_4061_ = lean_unbox_usize(v_i_4058_);
lean_dec(v_i_4058_);
v_res_4062_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Linter_mkListRemovalSuggestion_spec__0(v_sz_boxed_4060_, v_i_boxed_4061_, v_bs_4059_);
return v_res_4062_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_mkListRemovalSuggestion___redArg(lean_object* v_whole_4068_, lean_object* v_elems_4069_, lean_object* v_i_4070_, lean_object* v_a_4071_){
_start:
{
lean_object* v_toCold_4076_; lean_object* v_fileMap_4077_; lean_object* v_source_4078_; uint8_t v___x_4079_; lean_object* v___x_4080_; 
v_toCold_4076_ = lean_ctor_get(v_a_4071_, 0);
v_fileMap_4077_ = lean_ctor_get(v_toCold_4076_, 1);
v_source_4078_ = lean_ctor_get(v_fileMap_4077_, 0);
v___x_4079_ = 1;
v___x_4080_ = l_Lean_Syntax_getSubstring_x3f(v_whole_4068_, v___x_4079_, v___x_4079_);
if (!lean_is_scalar(v___x_4080_))
{
lean_object* v_val_4081_; lean_object* v___x_4083_; uint8_t v_isShared_4084_; uint8_t v_isSharedCheck_4151_; 
v_val_4081_ = lean_ctor_get(v___x_4080_, 0);
v_isSharedCheck_4151_ = !lean_is_exclusive(v___x_4080_);
if (v_isSharedCheck_4151_ == 0)
{
v___x_4083_ = v___x_4080_;
v_isShared_4084_ = v_isSharedCheck_4151_;
goto v_resetjp_4082_;
}
else
{
lean_inc(v_val_4081_);
lean_dec(v___x_4080_);
v___x_4083_ = lean_box(0);
v_isShared_4084_ = v_isSharedCheck_4151_;
goto v_resetjp_4082_;
}
v_resetjp_4082_:
{
lean_object* v_str_4085_; uint8_t v___x_4086_; 
v_str_4085_ = lean_ctor_get(v_val_4081_, 0);
lean_inc_ref(v_str_4085_);
lean_dec(v_val_4081_);
v___x_4086_ = lean_string_dec_eq(v_str_4085_, v_source_4078_);
lean_dec_ref(v_str_4085_);
if (v___x_4086_ == 0)
{
lean_del_object(v___x_4083_);
lean_dec_ref(v_elems_4069_);
lean_dec(v_whole_4068_);
goto v___jp_4073_;
}
else
{
lean_object* v___x_4087_; 
v___x_4087_ = l_Lean_Syntax_getRange_x3f(v_whole_4068_, v___x_4079_);
if (lean_obj_tag(v___x_4087_) == 1)
{
lean_object* v_val_4088_; lean_object* v___x_4090_; uint8_t v_isShared_4091_; uint8_t v_isSharedCheck_4148_; 
v_val_4088_ = lean_ctor_get(v___x_4087_, 0);
v_isSharedCheck_4148_ = !lean_is_exclusive(v___x_4087_);
if (v_isSharedCheck_4148_ == 0)
{
v___x_4090_ = v___x_4087_;
v_isShared_4091_ = v_isSharedCheck_4148_;
goto v_resetjp_4089_;
}
else
{
lean_inc(v_val_4088_);
lean_dec(v___x_4087_);
v___x_4090_ = lean_box(0);
v_isShared_4091_ = v_isSharedCheck_4148_;
goto v_resetjp_4089_;
}
v_resetjp_4089_:
{
lean_object* v_fst_4093_; lean_object* v_snd_4094_; size_t v_sz_4112_; size_t v___x_4113_; lean_object* v___x_4114_; 
v_sz_4112_ = lean_array_size(v_elems_4069_);
v___x_4113_ = ((size_t)0ULL);
v___x_4114_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Linter_mkListRemovalSuggestion_spec__0(v_sz_4112_, v___x_4113_, v_elems_4069_);
if (lean_obj_tag(v___x_4114_) == 1)
{
lean_object* v_val_4115_; lean_object* v___x_4117_; uint8_t v_isShared_4118_; uint8_t v_isSharedCheck_4145_; 
v_val_4115_ = lean_ctor_get(v___x_4114_, 0);
v_isSharedCheck_4145_ = !lean_is_exclusive(v___x_4114_);
if (v_isSharedCheck_4145_ == 0)
{
v___x_4117_ = v___x_4114_;
v_isShared_4118_ = v_isSharedCheck_4145_;
goto v_resetjp_4116_;
}
else
{
lean_inc(v_val_4115_);
lean_dec(v___x_4114_);
v___x_4117_ = lean_box(0);
v_isShared_4118_ = v_isSharedCheck_4145_;
goto v_resetjp_4116_;
}
v_resetjp_4116_:
{
lean_object* v___x_4119_; uint8_t v___x_4120_; 
v___x_4119_ = lean_array_get_size(v_val_4115_);
v___x_4120_ = lean_nat_dec_lt(v_i_4070_, v___x_4119_);
if (v___x_4120_ == 0)
{
lean_object* v___x_4121_; lean_object* v___x_4122_; 
lean_del_object(v___x_4117_);
lean_dec(v_val_4115_);
lean_del_object(v___x_4090_);
lean_dec(v_val_4088_);
lean_del_object(v___x_4083_);
lean_dec(v_whole_4068_);
v___x_4121_ = lean_box(0);
v___x_4122_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4122_, 0, v___x_4121_);
return v___x_4122_;
}
else
{
lean_object* v___x_4123_; uint8_t v___x_4124_; 
v___x_4123_ = lean_unsigned_to_nat(1u);
v___x_4124_ = lean_nat_dec_eq(v___x_4119_, v___x_4123_);
if (v___x_4124_ == 0)
{
lean_object* v___x_4125_; lean_object* v___x_4126_; uint8_t v___x_4127_; 
lean_del_object(v___x_4117_);
v___x_4125_ = lean_array_fget_borrowed(v_val_4115_, v_i_4070_);
v___x_4126_ = lean_nat_add(v_i_4070_, v___x_4123_);
v___x_4127_ = lean_nat_dec_lt(v___x_4126_, v___x_4119_);
if (v___x_4127_ == 0)
{
lean_object* v___x_4128_; lean_object* v___x_4129_; lean_object* v___x_4130_; lean_object* v_stop_4131_; lean_object* v_stop_4132_; 
lean_inc(v___x_4125_);
lean_dec(v___x_4126_);
v___x_4128_ = l_Lean_Syntax_instInhabitedRange_default;
v___x_4129_ = lean_nat_sub(v_i_4070_, v___x_4123_);
v___x_4130_ = lean_array_get(v___x_4128_, v_val_4115_, v___x_4129_);
lean_dec(v___x_4129_);
lean_dec(v_val_4115_);
v_stop_4131_ = lean_ctor_get(v___x_4130_, 1);
lean_inc(v_stop_4131_);
lean_dec(v___x_4130_);
v_stop_4132_ = lean_ctor_get(v___x_4125_, 1);
lean_inc(v_stop_4132_);
lean_dec(v___x_4125_);
v_fst_4093_ = v_stop_4131_;
v_snd_4094_ = v_stop_4132_;
goto v___jp_4092_;
}
else
{
lean_object* v_start_4133_; lean_object* v___x_4134_; lean_object* v_start_4135_; 
v_start_4133_ = lean_ctor_get(v___x_4125_, 0);
lean_inc(v_start_4133_);
v___x_4134_ = lean_array_fget(v_val_4115_, v___x_4126_);
lean_dec(v___x_4126_);
lean_dec(v_val_4115_);
v_start_4135_ = lean_ctor_get(v___x_4134_, 0);
lean_inc(v_start_4135_);
lean_dec(v___x_4134_);
v_fst_4093_ = v_start_4133_;
v_snd_4094_ = v_start_4135_;
goto v___jp_4092_;
}
}
else
{
lean_object* v___x_4136_; lean_object* v___x_4137_; lean_object* v___x_4139_; 
lean_dec(v_val_4115_);
lean_del_object(v___x_4090_);
lean_dec(v_val_4088_);
lean_del_object(v___x_4083_);
v___x_4136_ = lean_box(0);
v___x_4137_ = ((lean_object*)(l_Lean_Linter_mkListRemovalSuggestion___redArg___closed__1));
if (v_isShared_4118_ == 0)
{
lean_ctor_set(v___x_4117_, 0, v_whole_4068_);
v___x_4139_ = v___x_4117_;
goto v_reusejp_4138_;
}
else
{
lean_object* v_reuseFailAlloc_4144_; 
v_reuseFailAlloc_4144_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4144_, 0, v_whole_4068_);
v___x_4139_ = v_reuseFailAlloc_4144_;
goto v_reusejp_4138_;
}
v_reusejp_4138_:
{
uint8_t v___x_4140_; lean_object* v___x_4141_; lean_object* v___x_4142_; lean_object* v___x_4143_; 
v___x_4140_ = 0;
v___x_4141_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_4141_, 0, v___x_4137_);
lean_ctor_set(v___x_4141_, 1, v___x_4139_);
lean_ctor_set(v___x_4141_, 2, v___x_4136_);
lean_ctor_set_uint8(v___x_4141_, sizeof(void*)*3, v___x_4140_);
v___x_4142_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4142_, 0, v___x_4141_);
v___x_4143_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4143_, 0, v___x_4142_);
return v___x_4143_;
}
}
}
}
}
else
{
lean_object* v___x_4146_; lean_object* v___x_4147_; 
lean_dec(v___x_4114_);
lean_del_object(v___x_4090_);
lean_dec(v_val_4088_);
lean_del_object(v___x_4083_);
lean_dec(v_whole_4068_);
v___x_4146_ = lean_box(0);
v___x_4147_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4147_, 0, v___x_4146_);
return v___x_4147_;
}
v___jp_4092_:
{
lean_object* v_start_4095_; lean_object* v_stop_4096_; lean_object* v___x_4097_; lean_object* v___x_4098_; lean_object* v___x_4099_; lean_object* v___x_4100_; lean_object* v___x_4101_; lean_object* v___x_4102_; lean_object* v___x_4104_; 
v_start_4095_ = lean_ctor_get(v_val_4088_, 0);
lean_inc(v_start_4095_);
v_stop_4096_ = lean_ctor_get(v_val_4088_, 1);
lean_inc(v_stop_4096_);
lean_dec(v_val_4088_);
v___x_4097_ = lean_string_utf8_extract(v_source_4078_, v_start_4095_, v_fst_4093_);
lean_dec(v_fst_4093_);
lean_dec(v_start_4095_);
v___x_4098_ = lean_string_utf8_extract(v_source_4078_, v_snd_4094_, v_stop_4096_);
lean_dec(v_stop_4096_);
lean_dec(v_snd_4094_);
v___x_4099_ = lean_string_append(v___x_4097_, v___x_4098_);
lean_dec_ref(v___x_4098_);
v___x_4100_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4100_, 0, v___x_4099_);
v___x_4101_ = lean_box(0);
v___x_4102_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_4102_, 0, v___x_4100_);
lean_ctor_set(v___x_4102_, 1, v___x_4101_);
lean_ctor_set(v___x_4102_, 2, v___x_4101_);
lean_ctor_set(v___x_4102_, 3, v___x_4101_);
lean_ctor_set(v___x_4102_, 4, v___x_4101_);
lean_ctor_set(v___x_4102_, 5, v___x_4101_);
if (v_isShared_4091_ == 0)
{
lean_ctor_set(v___x_4090_, 0, v_whole_4068_);
v___x_4104_ = v___x_4090_;
goto v_reusejp_4103_;
}
else
{
lean_object* v_reuseFailAlloc_4111_; 
v_reuseFailAlloc_4111_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4111_, 0, v_whole_4068_);
v___x_4104_ = v_reuseFailAlloc_4111_;
goto v_reusejp_4103_;
}
v_reusejp_4103_:
{
uint8_t v___x_4105_; lean_object* v___x_4106_; lean_object* v___x_4108_; 
v___x_4105_ = 0;
v___x_4106_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_4106_, 0, v___x_4102_);
lean_ctor_set(v___x_4106_, 1, v___x_4104_);
lean_ctor_set(v___x_4106_, 2, v___x_4101_);
lean_ctor_set_uint8(v___x_4106_, sizeof(void*)*3, v___x_4105_);
if (v_isShared_4084_ == 0)
{
lean_ctor_set(v___x_4083_, 0, v___x_4106_);
v___x_4108_ = v___x_4083_;
goto v_reusejp_4107_;
}
else
{
lean_object* v_reuseFailAlloc_4110_; 
v_reuseFailAlloc_4110_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4110_, 0, v___x_4106_);
v___x_4108_ = v_reuseFailAlloc_4110_;
goto v_reusejp_4107_;
}
v_reusejp_4107_:
{
lean_object* v___x_4109_; 
v___x_4109_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4109_, 0, v___x_4108_);
return v___x_4109_;
}
}
}
}
}
else
{
lean_object* v___x_4149_; lean_object* v___x_4150_; 
lean_dec(v___x_4087_);
lean_del_object(v___x_4083_);
lean_dec_ref(v_elems_4069_);
lean_dec(v_whole_4068_);
v___x_4149_ = lean_box(0);
v___x_4150_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4150_, 0, v___x_4149_);
return v___x_4150_;
}
}
}
}
else
{
lean_dec_ref(v_elems_4069_);
lean_dec(v_whole_4068_);
goto v___jp_4073_;
}
v___jp_4073_:
{
lean_object* v___x_4074_; lean_object* v___x_4075_; 
v___x_4074_ = lean_box(0);
v___x_4075_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4075_, 0, v___x_4074_);
return v___x_4075_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_mkListRemovalSuggestion___redArg___boxed(lean_object* v_whole_4152_, lean_object* v_elems_4153_, lean_object* v_i_4154_, lean_object* v_a_4155_, lean_object* v_a_4156_){
_start:
{
lean_object* v_res_4157_; 
v_res_4157_ = l_Lean_Linter_mkListRemovalSuggestion___redArg(v_whole_4152_, v_elems_4153_, v_i_4154_, v_a_4155_);
lean_dec_ref(v_a_4155_);
lean_dec(v_i_4154_);
return v_res_4157_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_mkListRemovalSuggestion(lean_object* v_whole_4158_, lean_object* v_elems_4159_, lean_object* v_i_4160_, lean_object* v_a_4161_, lean_object* v_a_4162_){
_start:
{
lean_object* v___x_4164_; 
v___x_4164_ = l_Lean_Linter_mkListRemovalSuggestion___redArg(v_whole_4158_, v_elems_4159_, v_i_4160_, v_a_4161_);
return v___x_4164_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_mkListRemovalSuggestion___boxed(lean_object* v_whole_4165_, lean_object* v_elems_4166_, lean_object* v_i_4167_, lean_object* v_a_4168_, lean_object* v_a_4169_, lean_object* v_a_4170_){
_start:
{
lean_object* v_res_4171_; 
v_res_4171_ = l_Lean_Linter_mkListRemovalSuggestion(v_whole_4165_, v_elems_4166_, v_i_4167_, v_a_4168_, v_a_4169_);
lean_dec(v_a_4169_);
lean_dec_ref(v_a_4168_);
lean_dec(v_i_4167_);
return v_res_4171_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_ownerType_x3f_spec__0(lean_object* v_declName_4172_, lean_object* v_as_4173_, size_t v_i_4174_, size_t v_stop_4175_){
_start:
{
uint8_t v___x_4176_; 
v___x_4176_ = lean_usize_dec_eq(v_i_4174_, v_stop_4175_);
if (v___x_4176_ == 0)
{
lean_object* v___x_4177_; lean_object* v_projFn_4178_; uint8_t v___x_4179_; 
v___x_4177_ = lean_array_uget_borrowed(v_as_4173_, v_i_4174_);
v_projFn_4178_ = lean_ctor_get(v___x_4177_, 1);
v___x_4179_ = lean_name_eq(v_projFn_4178_, v_declName_4172_);
if (v___x_4179_ == 0)
{
size_t v___x_4180_; size_t v___x_4181_; 
v___x_4180_ = ((size_t)1ULL);
v___x_4181_ = lean_usize_add(v_i_4174_, v___x_4180_);
v_i_4174_ = v___x_4181_;
goto _start;
}
else
{
return v___x_4179_;
}
}
else
{
uint8_t v___x_4183_; 
v___x_4183_ = 0;
return v___x_4183_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_ownerType_x3f_spec__0___boxed(lean_object* v_declName_4184_, lean_object* v_as_4185_, lean_object* v_i_4186_, lean_object* v_stop_4187_){
_start:
{
size_t v_i_boxed_4188_; size_t v_stop_boxed_4189_; uint8_t v_res_4190_; lean_object* v_r_4191_; 
v_i_boxed_4188_ = lean_unbox_usize(v_i_4186_);
lean_dec(v_i_4186_);
v_stop_boxed_4189_ = lean_unbox_usize(v_stop_4187_);
lean_dec(v_stop_4187_);
v_res_4190_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_ownerType_x3f_spec__0(v_declName_4184_, v_as_4185_, v_i_boxed_4188_, v_stop_boxed_4189_);
lean_dec_ref(v_as_4185_);
lean_dec(v_declName_4184_);
v_r_4191_ = lean_box(v_res_4190_);
return v_r_4191_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_ownerType_x3f(lean_object* v_env_4192_, lean_object* v_declName_4193_){
_start:
{
lean_object* v___y_4217_; lean_object* v___x_4234_; 
lean_inc(v_declName_4193_);
v___x_4234_ = l_Lean_Environment_getProjectionFnInfo_x3f(v_env_4192_, v_declName_4193_);
if (!lean_is_scalar(v___x_4234_))
{
lean_object* v_val_4235_; lean_object* v_ctorName_4236_; 
v_val_4235_ = lean_ctor_get(v___x_4234_, 0);
lean_inc(v_val_4235_);
lean_dec_ref_known(v___x_4234_, 1);
v_ctorName_4236_ = lean_ctor_get(v_val_4235_, 0);
lean_inc(v_ctorName_4236_);
lean_dec(v_val_4235_);
v___y_4217_ = v_ctorName_4236_;
goto v___jp_4216_;
}
else
{
lean_inc(v_declName_4193_);
v___y_4217_ = v_declName_4193_;
goto v___jp_4216_;
}
v___jp_4194_:
{
lean_object* v_structName_4195_; lean_object* v___x_4196_; 
v_structName_4195_ = l_Lean_Name_getPrefix(v_declName_4193_);
lean_inc(v_structName_4195_);
v___x_4196_ = l_Lean_getStructureInfo_x3f(v_env_4192_, v_structName_4195_);
if (!lean_is_scalar(v___x_4196_))
{
lean_object* v_val_4198_; lean_object* v___x_4200_; uint8_t v_isShared_4201_; uint8_t v_isSharedCheck_4215_; 
v_val_4198_ = lean_ctor_get(v___x_4196_, 0);
v_isSharedCheck_4215_ = !lean_is_exclusive(v___x_4196_);
if (v_isSharedCheck_4215_ == 0)
{
v___x_4200_ = v___x_4196_;
v_isShared_4201_ = v_isSharedCheck_4215_;
goto v_resetjp_4199_;
}
else
{
lean_inc(v_val_4198_);
lean_dec(v___x_4196_);
v___x_4200_ = lean_box(0);
v_isShared_4201_ = v_isSharedCheck_4215_;
goto v_resetjp_4199_;
}
v_resetjp_4199_:
{
lean_object* v_parentInfo_4202_; lean_object* v___x_4203_; lean_object* v___x_4204_; uint8_t v___x_4205_; 
v_parentInfo_4202_ = lean_ctor_get(v_val_4198_, 3);
lean_inc_ref(v_parentInfo_4202_);
lean_dec(v_val_4198_);
v___x_4203_ = lean_unsigned_to_nat(0u);
v___x_4204_ = lean_array_get_size(v_parentInfo_4202_);
v___x_4205_ = lean_nat_dec_lt(v___x_4203_, v___x_4204_);
if (v___x_4205_ == 0)
{
lean_object* v___x_4206_; 
lean_dec_ref(v_parentInfo_4202_);
lean_del_object(v___x_4200_);
lean_dec(v_structName_4195_);
lean_dec(v_declName_4193_);
v___x_4206_ = lean_box(0);
return v___x_4206_;
}
else
{
if (v___x_4205_ == 0)
{
lean_object* v___x_4207_; 
lean_dec_ref(v_parentInfo_4202_);
lean_del_object(v___x_4200_);
lean_dec(v_structName_4195_);
lean_dec(v_declName_4193_);
v___x_4207_ = lean_box(0);
return v___x_4207_;
}
else
{
size_t v___x_4208_; size_t v___x_4209_; uint8_t v___x_4210_; 
v___x_4208_ = ((size_t)0ULL);
v___x_4209_ = lean_usize_of_nat(v___x_4204_);
v___x_4210_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_ownerType_x3f_spec__0(v_declName_4193_, v_parentInfo_4202_, v___x_4208_, v___x_4209_);
lean_dec_ref(v_parentInfo_4202_);
lean_dec(v_declName_4193_);
if (v___x_4210_ == 0)
{
lean_object* v___x_4211_; 
lean_del_object(v___x_4200_);
lean_dec(v_structName_4195_);
v___x_4211_ = lean_box(0);
return v___x_4211_;
}
else
{
lean_object* v___x_4213_; 
if (v_isShared_4201_ == 0)
{
lean_ctor_set(v___x_4200_, 0, v_structName_4195_);
v___x_4213_ = v___x_4200_;
goto v_reusejp_4212_;
}
else
{
lean_object* v_reuseFailAlloc_4214_; 
v_reuseFailAlloc_4214_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4214_, 0, v_structName_4195_);
v___x_4213_ = v_reuseFailAlloc_4214_;
goto v_reusejp_4212_;
}
v_reusejp_4212_:
{
return v___x_4213_;
}
}
}
}
}
}
else
{
lean_object* v___x_4197_; 
lean_dec(v_structName_4195_);
lean_dec(v_declName_4193_);
v___x_4197_ = lean_box(0);
return v___x_4197_;
}
}
v___jp_4216_:
{
uint8_t v___x_4218_; lean_object* v___x_4219_; 
v___x_4218_ = 0;
v___x_4219_ = l_Lean_Environment_findAsync_x3f(v_env_4192_, v___y_4217_, v___x_4218_);
lean_dec(v___y_4217_);
if (lean_obj_tag(v___x_4219_) == 1)
{
lean_object* v_val_4220_; lean_object* v___x_4222_; uint8_t v_isShared_4223_; uint8_t v_isSharedCheck_4233_; 
v_val_4220_ = lean_ctor_get(v___x_4219_, 0);
v_isSharedCheck_4233_ = !lean_is_exclusive(v___x_4219_);
if (v_isSharedCheck_4233_ == 0)
{
v___x_4222_ = v___x_4219_;
v_isShared_4223_ = v_isSharedCheck_4233_;
goto v_resetjp_4221_;
}
else
{
lean_inc(v_val_4220_);
lean_dec(v___x_4219_);
v___x_4222_ = lean_box(0);
v_isShared_4223_ = v_isSharedCheck_4233_;
goto v_resetjp_4221_;
}
v_resetjp_4221_:
{
uint8_t v_kind_4224_; uint8_t v___x_4225_; uint8_t v___x_4226_; 
v_kind_4224_ = lean_ctor_get_uint8(v_val_4220_, sizeof(void*)*3);
v___x_4225_ = 6;
v___x_4226_ = l_Lean_instBEqConstantKind_beq(v_kind_4224_, v___x_4225_);
if (v___x_4226_ == 0)
{
lean_del_object(v___x_4222_);
lean_dec(v_val_4220_);
goto v___jp_4194_;
}
else
{
lean_object* v___x_4227_; 
v___x_4227_ = l_Lean_AsyncConstantInfo_toConstantInfo(v_val_4220_);
if (lean_ptr_tag(v___x_4227_) == 6)
{
lean_object* v_val_4228_; lean_object* v_induct_4229_; lean_object* v___x_4231_; 
lean_dec(v_declName_4193_);
v_val_4228_ = lean_ctor_get(v___x_4227_, 0);
lean_inc_ref(v_val_4228_);
lean_dec_ref_known(v___x_4227_, 1);
v_induct_4229_ = lean_ctor_get(v_val_4228_, 1);
lean_inc(v_induct_4229_);
lean_dec_ref(v_val_4228_);
if (v_isShared_4223_ == 0)
{
lean_ctor_set(v___x_4222_, 0, v_induct_4229_);
v___x_4231_ = v___x_4222_;
goto v_reusejp_4230_;
}
else
{
lean_object* v_reuseFailAlloc_4232_; 
v_reuseFailAlloc_4232_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4232_, 0, v_induct_4229_);
v___x_4231_ = v_reuseFailAlloc_4232_;
goto v_reusejp_4230_;
}
v_reusejp_4230_:
{
return v___x_4231_;
}
}
else
{
lean_dec_ref(v___x_4227_);
lean_del_object(v___x_4222_);
goto v___jp_4194_;
}
}
}
}
else
{
lean_dec(v___x_4219_);
goto v___jp_4194_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_ownerType_x3f___boxed(lean_object* v_env_4237_, lean_object* v_declName_4238_){
_start:
{
lean_object* v_res_4239_; 
v_res_4239_ = l___private_Lean_Linter_Deprecated_0__Lean_Linter_ownerType_x3f(v_env_4237_, v_declName_4238_);
lean_dec_ref(v_env_4237_);
return v_res_4239_;
}
}
LEAN_EXPORT uint8_t l_Lean_Linter_checkDeprecatedAutomationAttr___lam__0(lean_object* v_env_4240_, uint8_t v___x_4241_, lean_object* v_n_4242_){
_start:
{
uint8_t v___x_4243_; 
lean_inc(v_n_4242_);
v___x_4243_ = l_Lean_Linter_isDeprecated(v_env_4240_, v_n_4242_);
if (v___x_4243_ == 0)
{
lean_object* v___x_4244_; 
v___x_4244_ = l___private_Lean_Linter_Deprecated_0__Lean_Linter_ownerType_x3f(v_env_4240_, v_n_4242_);
if (!lean_is_scalar(v___x_4244_))
{
lean_object* v_val_4245_; uint8_t v___x_4246_; 
v_val_4245_ = lean_ctor_get(v___x_4244_, 0);
lean_inc(v_val_4245_);
lean_dec_ref_known(v___x_4244_, 1);
v___x_4246_ = l_Lean_Linter_isDeprecated(v_env_4240_, v_val_4245_);
return v___x_4246_;
}
else
{
return v___x_4243_;
}
}
else
{
lean_dec(v_n_4242_);
return v___x_4241_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_checkDeprecatedAutomationAttr___lam__0___boxed(lean_object* v_env_4247_, lean_object* v___x_4248_, lean_object* v_n_4249_){
_start:
{
uint8_t v___x_2934__boxed_4250_; uint8_t v_res_4251_; lean_object* v_r_4252_; 
v___x_2934__boxed_4250_ = lean_unbox(v___x_4248_);
v_res_4251_ = l_Lean_Linter_checkDeprecatedAutomationAttr___lam__0(v_env_4247_, v___x_2934__boxed_4250_, v_n_4249_);
lean_dec_ref(v_env_4247_);
v_r_4252_ = lean_box(v_res_4251_);
return v_r_4252_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecatedAutomationAttr___closed__1(void){
_start:
{
lean_object* v___x_4254_; lean_object* v___x_4255_; 
v___x_4254_ = ((lean_object*)(l_Lean_Linter_checkDeprecatedAutomationAttr___closed__0));
v___x_4255_ = l_Lean_stringToMessageData(v___x_4254_);
return v___x_4255_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecatedAutomationAttr___closed__3(void){
_start:
{
lean_object* v___x_4257_; lean_object* v___x_4258_; 
v___x_4257_ = ((lean_object*)(l_Lean_Linter_checkDeprecatedAutomationAttr___closed__2));
v___x_4258_ = l_Lean_stringToMessageData(v___x_4257_);
return v___x_4258_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecatedAutomationAttr___closed__5(void){
_start:
{
lean_object* v___x_4260_; lean_object* v___x_4261_; 
v___x_4260_ = ((lean_object*)(l_Lean_Linter_checkDeprecatedAutomationAttr___closed__4));
v___x_4261_ = l_Lean_stringToMessageData(v___x_4260_);
return v___x_4261_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecatedAutomationAttr___closed__7(void){
_start:
{
lean_object* v___x_4263_; lean_object* v___x_4264_; 
v___x_4263_ = ((lean_object*)(l_Lean_Linter_checkDeprecatedAutomationAttr___closed__6));
v___x_4264_ = l_Lean_stringToMessageData(v___x_4263_);
return v___x_4264_;
}
}
static lean_object* _init_l_Lean_Linter_checkDeprecatedAutomationAttr___closed__9(void){
_start:
{
lean_object* v___x_4266_; lean_object* v___x_4267_; 
v___x_4266_ = ((lean_object*)(l_Lean_Linter_checkDeprecatedAutomationAttr___closed__8));
v___x_4267_ = l_Lean_stringToMessageData(v___x_4266_);
return v___x_4267_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_checkDeprecatedAutomationAttr(lean_object* v_ref_4268_, lean_object* v_declName_4269_, lean_object* v_attrName_4270_, lean_object* v_removal_x3f_4271_, lean_object* v_a_4272_, lean_object* v_a_4273_, lean_object* v_a_4274_, lean_object* v_a_4275_){
_start:
{
lean_object* v_toCold_4277_; lean_object* v_currRecDepth_4278_; lean_object* v_ref_4279_; uint16_t v_optionFlags_4280_; uint8_t v_suppressElabErrors_4281_; uint8_t v_checkDeprecated_4282_; uint8_t v_isRecordingDeps_4283_; lean_object* v_ref_4284_; lean_object* v___x_4285_; lean_object* v___x_4286_; lean_object* v_a_4287_; lean_object* v___x_4289_; uint8_t v_isShared_4290_; uint8_t v_isSharedCheck_4387_; 
v_toCold_4277_ = lean_ctor_get(v_a_4274_, 0);
v_currRecDepth_4278_ = lean_ctor_get(v_a_4274_, 1);
v_ref_4279_ = lean_ctor_get(v_a_4274_, 2);
v_optionFlags_4280_ = lean_ctor_get_uint16(v_a_4274_, sizeof(void*)*3);
v_suppressElabErrors_4281_ = lean_ctor_get_uint8(v_a_4274_, sizeof(void*)*3 + 2);
v_checkDeprecated_4282_ = lean_ctor_get_uint8(v_a_4274_, sizeof(void*)*3 + 3);
v_isRecordingDeps_4283_ = lean_ctor_get_uint8(v_a_4274_, sizeof(void*)*3 + 4);
v_ref_4284_ = l_Lean_replaceRef(v_ref_4268_, v_ref_4279_);
lean_inc(v_currRecDepth_4278_);
lean_inc_ref(v_toCold_4277_);
v___x_4285_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_4285_, 0, v_toCold_4277_);
lean_ctor_set(v___x_4285_, 1, v_currRecDepth_4278_);
lean_ctor_set(v___x_4285_, 2, v_ref_4284_);
lean_ctor_set_uint16(v___x_4285_, sizeof(void*)*3, v_optionFlags_4280_);
lean_ctor_set_uint8(v___x_4285_, sizeof(void*)*3 + 2, v_suppressElabErrors_4281_);
lean_ctor_set_uint8(v___x_4285_, sizeof(void*)*3 + 3, v_checkDeprecated_4282_);
lean_ctor_set_uint8(v___x_4285_, sizeof(void*)*3 + 4, v_isRecordingDeps_4283_);
v___x_4286_ = l_Lean_Linter_getLinterOptions___at___00Lean_Linter_checkDeprecated_spec__0(v_a_4272_, v_a_4273_, v___x_4285_, v_a_4275_);
v_a_4287_ = lean_ctor_get(v___x_4286_, 0);
v_isSharedCheck_4387_ = !lean_is_exclusive(v___x_4286_);
if (v_isSharedCheck_4387_ == 0)
{
v___x_4289_ = v___x_4286_;
v_isShared_4290_ = v_isSharedCheck_4387_;
goto v_resetjp_4288_;
}
else
{
lean_inc(v_a_4287_);
lean_dec(v___x_4286_);
v___x_4289_ = lean_box(0);
v_isShared_4290_ = v_isSharedCheck_4387_;
goto v_resetjp_4288_;
}
v_resetjp_4288_:
{
lean_object* v___x_4291_; uint8_t v___x_4292_; 
v___x_4291_ = l_Lean_Linter_linter_deprecated;
v___x_4292_ = l_Lean_Linter_getLinterValue(v___x_4291_, v_a_4287_);
lean_dec(v_a_4287_);
if (v___x_4292_ == 0)
{
lean_object* v___x_4293_; lean_object* v___x_4295_; 
lean_dec_ref_known(v___x_4285_, 3);
lean_dec(v_removal_x3f_4271_);
lean_dec(v_attrName_4270_);
lean_dec(v_declName_4269_);
lean_dec(v_ref_4268_);
v___x_4293_ = lean_box(0);
if (v_isShared_4290_ == 0)
{
lean_ctor_set(v___x_4289_, 0, v___x_4293_);
v___x_4295_ = v___x_4289_;
goto v_reusejp_4294_;
}
else
{
lean_object* v_reuseFailAlloc_4296_; 
v_reuseFailAlloc_4296_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4296_, 0, v___x_4293_);
v___x_4295_ = v_reuseFailAlloc_4296_;
goto v_reusejp_4294_;
}
v_reusejp_4294_:
{
return v___x_4295_;
}
}
else
{
lean_object* v___x_4297_; lean_object* v___x_4298_; uint8_t v___x_4299_; lean_object* v_hint_4301_; lean_object* v___y_4302_; lean_object* v___y_4303_; lean_object* v___y_4304_; lean_object* v___y_4305_; uint8_t v_a_4326_; 
v___x_4297_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___x_4285_);
v___x_4298_ = l_Lean_Linter_linter_deprecated_automationAttr;
v___x_4299_ = l_Lean_Option_get___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__6(v___x_4297_, v___x_4298_);
lean_dec_ref(v___x_4297_);
if (v___x_4299_ == 0)
{
lean_object* v___x_4344_; lean_object* v___x_4346_; 
lean_dec_ref_known(v___x_4285_, 3);
lean_dec(v_removal_x3f_4271_);
lean_dec(v_attrName_4270_);
lean_dec(v_declName_4269_);
lean_dec(v_ref_4268_);
v___x_4344_ = lean_box(0);
if (v_isShared_4290_ == 0)
{
lean_ctor_set(v___x_4289_, 0, v___x_4344_);
v___x_4346_ = v___x_4289_;
goto v_reusejp_4345_;
}
else
{
lean_object* v_reuseFailAlloc_4347_; 
v_reuseFailAlloc_4347_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4347_, 0, v___x_4344_);
v___x_4346_ = v_reuseFailAlloc_4347_;
goto v_reusejp_4345_;
}
v_reusejp_4345_:
{
return v___x_4346_;
}
}
else
{
lean_object* v___x_4348_; 
v___x_4348_ = l_Lean_Syntax_getHeadInfo(v_ref_4268_);
if (lean_obj_tag(v___x_4348_) == 0)
{
lean_object* v___x_4349_; lean_object* v_env_4350_; uint8_t v___x_4351_; 
lean_dec_ref_known(v___x_4348_, 4);
v___x_4349_ = lean_st_ref_get(v_a_4275_);
v_env_4350_ = lean_ctor_get(v___x_4349_, 0);
lean_inc_ref(v_env_4350_);
lean_dec(v___x_4349_);
lean_inc(v_declName_4269_);
v___x_4351_ = l_Lean_Linter_isDeprecated(v_env_4350_, v_declName_4269_);
if (v___x_4351_ == 0)
{
lean_object* v___x_4352_; lean_object* v___x_4354_; 
lean_dec_ref(v_env_4350_);
lean_dec_ref_known(v___x_4285_, 3);
lean_dec(v_removal_x3f_4271_);
lean_dec(v_attrName_4270_);
lean_dec(v_declName_4269_);
lean_dec(v_ref_4268_);
v___x_4352_ = lean_box(0);
if (v_isShared_4290_ == 0)
{
lean_ctor_set(v___x_4289_, 0, v___x_4352_);
v___x_4354_ = v___x_4289_;
goto v_reusejp_4353_;
}
else
{
lean_object* v_reuseFailAlloc_4355_; 
v_reuseFailAlloc_4355_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4355_, 0, v___x_4352_);
v___x_4354_ = v_reuseFailAlloc_4355_;
goto v_reusejp_4353_;
}
v_reusejp_4353_:
{
return v___x_4354_;
}
}
else
{
lean_object* v___x_4356_; lean_object* v___f_4357_; lean_object* v___x_4358_; 
lean_del_object(v___x_4289_);
v___x_4356_ = lean_box(v___x_4299_);
v___f_4357_ = lean_alloc_closure((void*)(l_Lean_Linter_checkDeprecatedAutomationAttr___lam__0___boxed), 3, 2);
lean_closure_set(v___f_4357_, 0, v_env_4350_);
lean_closure_set(v___f_4357_, 1, v___x_4356_);
lean_inc(v_declName_4269_);
v___x_4358_ = l_Lean_isAutomationAttrGuardedBy(v_attrName_4270_, v___f_4357_, v_declName_4269_, v_ref_4268_, v___x_4285_, v_a_4275_);
if (lean_ptr_tag(v___x_4358_) == 0)
{
lean_object* v_a_4359_; lean_object* v___x_4361_; uint8_t v_isShared_4362_; uint8_t v_isSharedCheck_4369_; 
v_a_4359_ = lean_ctor_get(v___x_4358_, 0);
v_isSharedCheck_4369_ = !lean_is_exclusive(v___x_4358_);
if (v_isSharedCheck_4369_ == 0)
{
v___x_4361_ = v___x_4358_;
v_isShared_4362_ = v_isSharedCheck_4369_;
goto v_resetjp_4360_;
}
else
{
lean_inc(v_a_4359_);
lean_dec(v___x_4358_);
v___x_4361_ = lean_box(0);
v_isShared_4362_ = v_isSharedCheck_4369_;
goto v_resetjp_4360_;
}
v_resetjp_4360_:
{
uint8_t v___x_4363_; 
v___x_4363_ = lean_unbox(v_a_4359_);
if (v___x_4363_ == 0)
{
uint8_t v___x_4364_; 
lean_del_object(v___x_4361_);
v___x_4364_ = lean_unbox(v_a_4359_);
lean_dec(v_a_4359_);
v_a_4326_ = v___x_4364_;
goto v___jp_4325_;
}
else
{
lean_object* v___x_4365_; lean_object* v___x_4367_; 
lean_dec(v_a_4359_);
lean_dec_ref_known(v___x_4285_, 3);
lean_dec(v_removal_x3f_4271_);
lean_dec(v_attrName_4270_);
lean_dec(v_declName_4269_);
v___x_4365_ = lean_box(0);
if (v_isShared_4362_ == 0)
{
lean_ctor_set(v___x_4361_, 0, v___x_4365_);
v___x_4367_ = v___x_4361_;
goto v_reusejp_4366_;
}
else
{
lean_object* v_reuseFailAlloc_4368_; 
v_reuseFailAlloc_4368_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4368_, 0, v___x_4365_);
v___x_4367_ = v_reuseFailAlloc_4368_;
goto v_reusejp_4366_;
}
v_reusejp_4366_:
{
return v___x_4367_;
}
}
}
}
else
{
lean_object* v_a_4370_; lean_object* v___x_4372_; uint8_t v_isShared_4373_; uint8_t v_isSharedCheck_4382_; 
v_a_4370_ = lean_ctor_get(v___x_4358_, 0);
v_isSharedCheck_4382_ = !lean_is_exclusive(v___x_4358_);
if (v_isSharedCheck_4382_ == 0)
{
v___x_4372_ = v___x_4358_;
v_isShared_4373_ = v_isSharedCheck_4382_;
goto v_resetjp_4371_;
}
else
{
lean_inc(v_a_4370_);
lean_dec(v___x_4358_);
v___x_4372_ = lean_box(0);
v_isShared_4373_ = v_isSharedCheck_4382_;
goto v_resetjp_4371_;
}
v_resetjp_4371_:
{
uint8_t v___x_4374_; 
v___x_4374_ = l_Lean_Exception_isInterrupt(v_a_4370_);
if (v___x_4374_ == 0)
{
uint8_t v___x_4375_; 
lean_inc(v_a_4370_);
v___x_4375_ = l_Lean_Exception_isRuntime(v_a_4370_);
if (v___x_4375_ == 0)
{
lean_del_object(v___x_4372_);
lean_dec(v_a_4370_);
v_a_4326_ = v___x_4375_;
goto v___jp_4325_;
}
else
{
lean_object* v___x_4377_; 
lean_dec_ref_known(v___x_4285_, 3);
lean_dec(v_removal_x3f_4271_);
lean_dec(v_attrName_4270_);
lean_dec(v_declName_4269_);
if (v_isShared_4373_ == 0)
{
v___x_4377_ = v___x_4372_;
goto v_reusejp_4376_;
}
else
{
lean_object* v_reuseFailAlloc_4378_; 
v_reuseFailAlloc_4378_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4378_, 0, v_a_4370_);
v___x_4377_ = v_reuseFailAlloc_4378_;
goto v_reusejp_4376_;
}
v_reusejp_4376_:
{
return v___x_4377_;
}
}
}
else
{
lean_object* v___x_4380_; 
lean_dec_ref_known(v___x_4285_, 3);
lean_dec(v_removal_x3f_4271_);
lean_dec(v_attrName_4270_);
lean_dec(v_declName_4269_);
if (v_isShared_4373_ == 0)
{
v___x_4380_ = v___x_4372_;
goto v_reusejp_4379_;
}
else
{
lean_object* v_reuseFailAlloc_4381_; 
v_reuseFailAlloc_4381_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4381_, 0, v_a_4370_);
v___x_4380_ = v_reuseFailAlloc_4381_;
goto v_reusejp_4379_;
}
v_reusejp_4379_:
{
return v___x_4380_;
}
}
}
}
}
}
else
{
lean_object* v___x_4383_; lean_object* v___x_4385_; 
lean_dec(v___x_4348_);
lean_dec_ref_known(v___x_4285_, 3);
lean_dec(v_removal_x3f_4271_);
lean_dec(v_attrName_4270_);
lean_dec(v_declName_4269_);
lean_dec(v_ref_4268_);
v___x_4383_ = lean_box(0);
if (v_isShared_4290_ == 0)
{
lean_ctor_set(v___x_4289_, 0, v___x_4383_);
v___x_4385_ = v___x_4289_;
goto v_reusejp_4384_;
}
else
{
lean_object* v_reuseFailAlloc_4386_; 
v_reuseFailAlloc_4386_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4386_, 0, v___x_4383_);
v___x_4385_ = v_reuseFailAlloc_4386_;
goto v_reusejp_4384_;
}
v_reusejp_4384_:
{
return v___x_4385_;
}
}
}
v___jp_4300_:
{
lean_object* v_name_4306_; lean_object* v___x_4307_; lean_object* v___x_4308_; lean_object* v___x_4309_; lean_object* v___x_4310_; lean_object* v___x_4311_; lean_object* v___x_4312_; lean_object* v___x_4313_; lean_object* v___x_4314_; lean_object* v___x_4315_; lean_object* v___x_4316_; lean_object* v___x_4317_; lean_object* v___x_4318_; lean_object* v___x_4319_; lean_object* v___x_4320_; lean_object* v___x_4321_; lean_object* v___x_4322_; lean_object* v___x_4323_; lean_object* v___x_4324_; 
v_name_4306_ = lean_ctor_get(v___x_4298_, 0);
v___x_4307_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__44_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_4308_ = l_Lean_MessageData_ofConstName(v_declName_4269_, v___x_4299_);
v___x_4309_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4309_, 0, v___x_4307_);
lean_ctor_set(v___x_4309_, 1, v___x_4308_);
v___x_4310_ = lean_obj_once(&l_Lean_Linter_checkDeprecatedAutomationAttr___closed__1, &l_Lean_Linter_checkDeprecatedAutomationAttr___closed__1_once, _init_l_Lean_Linter_checkDeprecatedAutomationAttr___closed__1);
v___x_4311_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4311_, 0, v___x_4309_);
lean_ctor_set(v___x_4311_, 1, v___x_4310_);
v___x_4312_ = l_Lean_MessageData_ofName(v_attrName_4270_);
v___x_4313_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4313_, 0, v___x_4311_);
lean_ctor_set(v___x_4313_, 1, v___x_4312_);
v___x_4314_ = lean_obj_once(&l_Lean_Linter_checkDeprecatedAutomationAttr___closed__3, &l_Lean_Linter_checkDeprecatedAutomationAttr___closed__3_once, _init_l_Lean_Linter_checkDeprecatedAutomationAttr___closed__3);
v___x_4315_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4315_, 0, v___x_4313_);
lean_ctor_set(v___x_4315_, 1, v___x_4314_);
v___x_4316_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4316_, 0, v___x_4315_);
lean_ctor_set(v___x_4316_, 1, v_hint_4301_);
v___x_4317_ = lean_obj_once(&l_Lean_Linter_checkDeprecatedAutomationAttr___closed__5, &l_Lean_Linter_checkDeprecatedAutomationAttr___closed__5_once, _init_l_Lean_Linter_checkDeprecatedAutomationAttr___closed__5);
lean_inc(v_name_4306_);
v___x_4318_ = l_Lean_MessageData_ofName(v_name_4306_);
v___x_4319_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4319_, 0, v___x_4317_);
lean_ctor_set(v___x_4319_, 1, v___x_4318_);
v___x_4320_ = lean_obj_once(&l_Lean_Linter_checkDeprecatedAutomationAttr___closed__7, &l_Lean_Linter_checkDeprecatedAutomationAttr___closed__7_once, _init_l_Lean_Linter_checkDeprecatedAutomationAttr___closed__7);
v___x_4321_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4321_, 0, v___x_4319_);
lean_ctor_set(v___x_4321_, 1, v___x_4320_);
v___x_4322_ = l_Lean_MessageData_note(v___x_4321_);
v___x_4323_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4323_, 0, v___x_4316_);
lean_ctor_set(v___x_4323_, 1, v___x_4322_);
v___x_4324_ = l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00__private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___at___00Lean_resolveLocalNameCore___at___00Lean_resolveLocalName___at___00Lean_unresolveNameGlobalAvoidingLocals_x3f___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__7_spec__14_spec__20_spec__25_spec__32_spec__39_spec__43(v___x_4323_, v___y_4302_, v___y_4303_, v___y_4304_, v___y_4305_);
lean_dec_ref(v___y_4304_);
return v___x_4324_;
}
v___jp_4325_:
{
if (!lean_is_scalar(v_removal_x3f_4271_))
{
lean_object* v_val_4328_; lean_object* v___x_4329_; lean_object* v___x_4330_; lean_object* v___x_4331_; lean_object* v___x_4332_; lean_object* v___x_4333_; lean_object* v___x_4334_; 
v_val_4328_ = lean_ctor_get(v_removal_x3f_4271_, 0);
lean_inc(v_val_4328_);
lean_dec_ref_known(v_removal_x3f_4271_, 1);
v___x_4329_ = lean_obj_once(&l_Lean_Linter_checkDeprecatedAutomationAttr___closed__9, &l_Lean_Linter_checkDeprecatedAutomationAttr___closed__9_once, _init_l_Lean_Linter_checkDeprecatedAutomationAttr___closed__9);
v___x_4330_ = lean_unsigned_to_nat(1u);
v___x_4331_ = lean_mk_empty_array_with_capacity(v___x_4330_);
v___x_4332_ = lean_array_push(v___x_4331_, v_val_4328_);
v___x_4333_ = lean_box(0);
v___x_4334_ = l_Lean_MessageData_hint(v___x_4329_, v___x_4332_, v___x_4333_, v___x_4333_, v_a_4326_, v___x_4285_, v_a_4275_);
lean_dec_ref(v___x_4332_);
if (lean_ptr_tag(v___x_4334_) == 0)
{
lean_object* v_a_4335_; 
v_a_4335_ = lean_ctor_get(v___x_4334_, 0);
lean_inc(v_a_4335_);
lean_dec_ref_known(v___x_4334_, 1);
v_hint_4301_ = v_a_4335_;
v___y_4302_ = v_a_4272_;
v___y_4303_ = v_a_4273_;
v___y_4304_ = v___x_4285_;
v___y_4305_ = v_a_4275_;
goto v___jp_4300_;
}
else
{
lean_object* v_a_4336_; lean_object* v___x_4338_; uint8_t v_isShared_4339_; uint8_t v_isSharedCheck_4343_; 
lean_dec_ref_known(v___x_4285_, 3);
lean_dec(v_attrName_4270_);
lean_dec(v_declName_4269_);
v_a_4336_ = lean_ctor_get(v___x_4334_, 0);
v_isSharedCheck_4343_ = !lean_is_exclusive(v___x_4334_);
if (v_isSharedCheck_4343_ == 0)
{
v___x_4338_ = v___x_4334_;
v_isShared_4339_ = v_isSharedCheck_4343_;
goto v_resetjp_4337_;
}
else
{
lean_inc(v_a_4336_);
lean_dec(v___x_4334_);
v___x_4338_ = lean_box(0);
v_isShared_4339_ = v_isSharedCheck_4343_;
goto v_resetjp_4337_;
}
v_resetjp_4337_:
{
lean_object* v___x_4341_; 
if (v_isShared_4339_ == 0)
{
v___x_4341_ = v___x_4338_;
goto v_reusejp_4340_;
}
else
{
lean_object* v_reuseFailAlloc_4342_; 
v_reuseFailAlloc_4342_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4342_, 0, v_a_4336_);
v___x_4341_ = v_reuseFailAlloc_4342_;
goto v_reusejp_4340_;
}
v_reusejp_4340_:
{
return v___x_4341_;
}
}
}
}
else
{
lean_object* v___x_4327_; 
v___x_4327_ = l_Lean_MessageData_nil;
v_hint_4301_ = v___x_4327_;
v___y_4302_ = v_a_4272_;
v___y_4303_ = v_a_4273_;
v___y_4304_ = v___x_4285_;
v___y_4305_ = v_a_4275_;
goto v___jp_4300_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_checkDeprecatedAutomationAttr___boxed(lean_object* v_ref_4388_, lean_object* v_declName_4389_, lean_object* v_attrName_4390_, lean_object* v_removal_x3f_4391_, lean_object* v_a_4392_, lean_object* v_a_4393_, lean_object* v_a_4394_, lean_object* v_a_4395_, lean_object* v_a_4396_){
_start:
{
lean_object* v_res_4397_; 
v_res_4397_ = l_Lean_Linter_checkDeprecatedAutomationAttr(v_ref_4388_, v_declName_4389_, v_attrName_4390_, v_removal_x3f_4391_, v_a_4392_, v_a_4393_, v_a_4394_, v_a_4395_);
lean_dec(v_a_4395_);
lean_dec_ref(v_a_4394_);
lean_dec(v_a_4393_);
lean_dec_ref(v_a_4392_);
return v_res_4397_;
}
}
static uint64_t _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__1_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4404_; uint64_t v___x_4405_; 
v___x_4404_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__0_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_));
v___x_4405_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_4404_);
return v___x_4405_;
}
}
static lean_object* _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__2_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_(void){
_start:
{
uint64_t v___x_4406_; lean_object* v___x_4407_; lean_object* v___x_4408_; 
v___x_4406_ = lean_uint64_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__1_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__1_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__1_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_);
v___x_4407_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__0_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_));
v___x_4408_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_4408_, 0, v___x_4407_);
lean_ctor_set_uint64(v___x_4408_, sizeof(void*)*1, v___x_4406_);
return v___x_4408_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_(lean_object* v___x_4409_, lean_object* v_ref_4410_, lean_object* v_declName_4411_, lean_object* v___y_4412_, lean_object* v___y_4413_){
_start:
{
lean_object* v___x_4415_; uint8_t v___x_4416_; uint8_t v___x_4417_; lean_object* v___x_4418_; lean_object* v___x_4419_; lean_object* v___x_4420_; lean_object* v___x_4421_; lean_object* v___x_4422_; lean_object* v___x_4423_; lean_object* v___x_4424_; lean_object* v___x_4425_; lean_object* v___x_4426_; lean_object* v___x_4427_; lean_object* v___x_4428_; lean_object* v___x_4429_; lean_object* v___x_4430_; 
v___x_4415_ = lean_box(1);
v___x_4416_ = 0;
v___x_4417_ = 1;
v___x_4418_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__2_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__2_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0___closed__2_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_);
v___x_4419_ = lean_unsigned_to_nat(0u);
v___x_4420_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__spec__0_spec__0___closed__3);
v___x_4421_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__27_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__27_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__27_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_4422_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__28_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_));
v___x_4423_ = lean_box(0);
lean_inc(v___x_4409_);
v___x_4424_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_4424_, 0, v___x_4418_);
lean_ctor_set(v___x_4424_, 1, v___x_4409_);
lean_ctor_set(v___x_4424_, 2, v___x_4421_);
lean_ctor_set(v___x_4424_, 3, v___x_4422_);
lean_ctor_set(v___x_4424_, 4, v___x_4423_);
lean_ctor_set(v___x_4424_, 5, v___x_4419_);
lean_ctor_set(v___x_4424_, 6, v___x_4423_);
lean_ctor_set_uint8(v___x_4424_, sizeof(void*)*7, v___x_4416_);
lean_ctor_set_uint8(v___x_4424_, sizeof(void*)*7 + 1, v___x_4416_);
lean_ctor_set_uint8(v___x_4424_, sizeof(void*)*7 + 2, v___x_4416_);
lean_ctor_set_uint8(v___x_4424_, sizeof(void*)*7 + 3, v___x_4417_);
v___x_4425_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__29_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__29_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__29_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_4426_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__34_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__34_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__34_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_4427_ = lean_obj_once(&l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__35_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_, &l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__35_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2__once, _init_l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__3___closed__35_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_);
v___x_4428_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4428_, 0, v___x_4425_);
lean_ctor_set(v___x_4428_, 1, v___x_4426_);
lean_ctor_set(v___x_4428_, 2, v___x_4409_);
lean_ctor_set(v___x_4428_, 3, v___x_4420_);
lean_ctor_set(v___x_4428_, 4, v___x_4427_);
v___x_4429_ = lean_st_mk_ref(v___x_4428_);
v___x_4430_ = l_Lean_Linter_checkDeprecatedAt(v_ref_4410_, v_declName_4411_, v___x_4415_, v___x_4424_, v___x_4429_, v___y_4412_, v___y_4413_);
lean_dec_ref_known(v___x_4424_, 7);
if (lean_ptr_tag(v___x_4430_) == 0)
{
lean_object* v_a_4431_; lean_object* v___x_4433_; uint8_t v_isShared_4434_; uint8_t v_isSharedCheck_4439_; 
v_a_4431_ = lean_ctor_get(v___x_4430_, 0);
v_isSharedCheck_4439_ = !lean_is_exclusive(v___x_4430_);
if (v_isSharedCheck_4439_ == 0)
{
v___x_4433_ = v___x_4430_;
v_isShared_4434_ = v_isSharedCheck_4439_;
goto v_resetjp_4432_;
}
else
{
lean_inc(v_a_4431_);
lean_dec(v___x_4430_);
v___x_4433_ = lean_box(0);
v_isShared_4434_ = v_isSharedCheck_4439_;
goto v_resetjp_4432_;
}
v_resetjp_4432_:
{
lean_object* v___x_4435_; lean_object* v___x_4437_; 
v___x_4435_ = lean_st_ref_get(v___x_4429_);
lean_dec(v___x_4429_);
lean_dec(v___x_4435_);
if (v_isShared_4434_ == 0)
{
v___x_4437_ = v___x_4433_;
goto v_reusejp_4436_;
}
else
{
lean_object* v_reuseFailAlloc_4438_; 
v_reuseFailAlloc_4438_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4438_, 0, v_a_4431_);
v___x_4437_ = v_reuseFailAlloc_4438_;
goto v_reusejp_4436_;
}
v_reusejp_4436_:
{
return v___x_4437_;
}
}
}
else
{
lean_dec(v___x_4429_);
return v___x_4430_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2____boxed(lean_object* v___x_4440_, lean_object* v_ref_4441_, lean_object* v_declName_4442_, lean_object* v___y_4443_, lean_object* v___y_4444_, lean_object* v___y_4445_){
_start:
{
lean_object* v_res_4446_; 
v_res_4446_ = l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___lam__0_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_(v___x_4440_, v_ref_4441_, v_declName_4442_, v___y_4443_, v___y_4444_);
lean_dec(v___y_4444_);
lean_dec_ref(v___y_4443_);
lean_dec(v_ref_4441_);
return v_res_4446_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_4450_; lean_object* v___x_4451_; lean_object* v___x_4452_; lean_object* v___x_4453_; lean_object* v___x_4454_; 
v___f_4450_ = ((lean_object*)(l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_));
v___x_4451_ = l_Lean_Core_checkDeprecatedAtRef;
v___x_4452_ = lean_box(0);
v___x_4453_ = lean_st_ref_swap(v___x_4451_, v___f_4450_);
lean_dec(v___x_4453_);
v___x_4454_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4454_, 0, v___x_4452_);
return v___x_4454_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2____boxed(lean_object* v_a_4455_){
_start:
{
lean_object* v_res_4456_; 
v_res_4456_ = l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_();
return v_res_4456_;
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
res = l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_1975727962____hygCtx___hyg_4_();
if (lean_io_result_is_error(res)) return res;
l_Lean_Linter_linter_deprecated = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Linter_linter_deprecated);
lean_dec_ref(res);
res = l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_651724526____hygCtx___hyg_4_();
if (lean_io_result_is_error(res)) return res;
l_Lean_Linter_linter_deprecated_deprecatedTarget = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Linter_linter_deprecated_deprecatedTarget);
lean_dec_ref(res);
res = l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_448960154____hygCtx___hyg_4_();
if (lean_io_result_is_error(res)) return res;
l_Lean_Linter_linter_deprecated_automationAttr = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Linter_linter_deprecated_automationAttr);
lean_dec_ref(res);
res = l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3987940786____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
l_Lean_Linter_deprecatedAttr = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Linter_deprecatedAttr);
lean_dec_ref(res);
res = l___private_Lean_Linter_Deprecated_0__Lean_Linter_initFn_00___x40_Lean_Linter_Deprecated_3091180067____hygCtx___hyg_2_();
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
